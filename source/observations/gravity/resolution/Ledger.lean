import Cost
import Hierarchy
import Window
import Band
import Sky

/-! The account records a change of resolution. Signal powers are in
reference units. Calling their difference gravitational is NOT part
of the operational laws. -/
noncomputable section
namespace Ledger
open DimensionModels Hierarchy
def read (s t : ℝ) (i : Bool) := if i then t else s
def account (E s t : ℝ) : Account Bool where
  step i j := read s t i ≤ read s t j
  energy _ := E
  source i := E-read s t i
  observer := read s t
  memory := read s t
  detected i j := read s t i < read s t j
  tick i j := read s t i < read s t j

theorem laws {E s t : ℝ} (p : 0 < E) (u : 0 ≤ s) (v : s ≤ t) (m : t ≤ E) :
    Laws (account E s t) := by
  constructor
  · intro _ _ h
    exact ⟨le_of_lt h,rfl,ne_of_lt h⟩
  · exact fun _ => p
  · intro i
    have q : 0 ≤ read s t i ∧ read s t i ≤ E := by
      cases i
      · exact ⟨u,v.trans m⟩
      · exact ⟨u.trans v,m⟩
    exact ⟨sub_nonneg.mpr q.2,q.1,sub_add_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => h

variable {ι β : Type*} [Fintype ι] [Fintype β]

def visible (d : Hierarchy.Dist ι) (x y : ι → ℝ) :=
  avg d (fun i => Resolution.shear (x i) (y i))

/-- For any compatible refinement the gain in visible power is
the average of the hidden powers released by splitting cells. -/
theorem transfer {d : Hierarchy.Dist ι} {D : Hierarchy.Dist β} {K : ι → Hierarchy.Dist β}
    {x y : ι → ℝ} {u v : β → ℝ} (h : Refines d D K x y u v)
    {E : ℝ} (p : 0 < E) (cap : visible D u v ≤ E) :
    Laws (account E (visible d x y) (visible D u v)) ∧
    visible D u v - visible d x y = avg d (fun i => gap (K i) u v) ∧
    ((account E (visible d x y) (visible D u v)).tick false true ↔
      ∃ i j, 0 < d.w i ∧ 0 < (K i).w j ∧ (u j ≠ x i ∨ v j ≠ y i)) := by
  have eq := increment h
  have c := equality h
  unfold gap at eq c
  rw [(means h).1,(means h).2] at eq c
  have f : visible D u v - visible d x y = avg d (fun i => gap (K i) u v) := by
    unfold visible gap
    linarith only [eq]
  have z : visible d x y ≤ visible D u v :=
    sub_nonneg.mp (f.symm ▸ avg_nonneg d (fun i => gap_nonneg (K i) u v))
  refine ⟨laws p (avg_nonneg d (fun i => by unfold Resolution.shear; positivity)) z cap,f,?_⟩
  change visible d x y < visible D u v ↔ _
  rw [lt_iff_le_and_ne, and_iff_right z, ne_eq, eq_comm]
  unfold visible
  rw [sub_left_inj] at c
  rw [c]
  push Not
  constructor
  · rintro ⟨i,hi,j,hj,hij⟩
    exact ⟨i,j,hi,hj,by tauto⟩
  · rintro ⟨i,j,hi,hj,hij⟩
    exact ⟨i,hi,j,hj,by tauto⟩

def sample : Hierarchy.Dist Bool := ⟨fun _ => 1/2, by intros; norm_num, by norm_num [Fintype.sum_bool]⟩
def point : Hierarchy.Dist Unit := ⟨fun _ => 1, by intros; norm_num, by simp⟩
def plusMinus (i : Bool) : ℝ := if i then 2 else -2
def price (k : ℝ) : Cost.Price := fun x y => k * Resolution.shear x (y/2)

/-- Fixed population, both signs present, nonzero tick, same total
budget, isotropy and independence of the merger center. The response
scale is still free. No tensor or null direction occurs in Laws. -/
theorem free {k : ℝ} (hk : k ∈ Set.Ioc (0:ℝ) 1) :
    Refines point sample (fun _ => sample) (fun _ => 0) (fun _ => 0)
      plusMinus (fun _ => 0) ∧
    Cost.Rules (price k) ∧
    (let g := avg sample (fun i => price k (plusMinus i) 0) - price k 0 0
     Laws (account 2 0 g) ∧ (account 2 0 g).tick false true ∧ g = 2*k) := by
  refine ⟨?_, Cost.free hk.1.le,?_⟩
  · constructor <;> intros <;> norm_num [point,sample,avg,plusMinus,Fintype.sum_bool]
  · have f : avg sample (fun i => price k (plusMinus i) 0) - price k 0 0 = 2*k := by
      norm_num [sample,avg,price,plusMinus,Fintype.sum_bool,Resolution.shear]
      ring
    dsimp only
    rw [f]
    have p : 0 < 2*k := mul_pos (by norm_num) hk.1
    exact ⟨laws (by norm_num) le_rfl p.le (by linarith [hk.2]),p,rfl⟩

/-- A calibration at a single nonzero separation selects unit normalization. -/
theorem calibrated {G : Cost.Price} (h : Cost.Rules G) (scale : G 2 0 = 2) :
    ∀ x b, G x (2*b) = Resolution.shear x b := by
  obtain ⟨k,⟨_,eq⟩,_⟩ := Cost.classification.mp h
  have one := eq 2 0
  norm_num [Resolution.shear,scale] at one
  intro x b
  rw [eq,show k=1 by linarith,one_mul]

/-- Difference between end and start of two adjacent steps. -/
theorem cancel (a b c : ℤ) : a-b+(b-c)=a-c := by ring

end Ledger
