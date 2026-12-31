import Modelos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Resolution in the halving account of Sections 7 and 8. The length label
and the exact real memory are modeling choices. Any one run has a fixed
reference, total energy and detection threshold. -/
noncomputable section
namespace ResolutionAccount
open DimensionModels

abbrev Length := {x : ℝ // 0 < x}

def half (x : Length) : Length := ⟨x.val/2, half_pos x.property⟩

def run (n : ℕ) (x : Length) : Length :=
  ⟨x.val / 2^n, div_pos x.property (by positivity)⟩

theorem start (x : Length) : run 0 x = x := by
  apply Subtype.ext
  simp [run]

theorem next_step (n : ℕ) (x : Length) : run (n+1) x = half (run n x) := by
  apply Subtype.ext
  simp only [run,half,pow_succ]
  field_simp

theorem compose (n m : ℕ) (x : Length) : run (n+m) x = run m (run n x) := by
  apply Subtype.ext
  simp only [run,pow_add]
  field_simp

theorem below (x : Length) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, (run n x).val < η := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x.val / η) (one_lt_two : (1:ℝ) < 2)
  exact ⟨n,(div_lt_iff₀' (by positivity : 0 < (2:ℝ)^n)).mpr
    ((div_lt_iff₀ hη).mp hn)⟩

variable {E L : ℝ}

def reading (E L : ℝ) (x : Length) : ℝ := E*L/(L+x.val)
def gain (E L : ℝ) (x : Length) : ℝ := reading E L (half x) - reading E L x

theorem range_reading (he : 0 < E) (hl : 0 < L) (x : Length) :
    0 < reading E L x ∧ reading E L x < E := by
  have hx := x.property
  unfold reading
  refine ⟨by positivity, (div_lt_iff₀ (add_pos hl hx)).mpr ?_⟩
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hx) he

theorem separates (he : 0 < E) (hl : 0 < L) : Function.Injective (reading E L) := by
  intro x y h
  have hxy := (div_eq_div_iff (add_pos hl x.property).ne' (add_pos hl y.property).ne').mp h
  exact Subtype.ext (add_left_cancel (mul_left_cancel₀ (mul_pos he hl).ne' hxy.symm))

theorem exchange (hl : 0 < L) (E : ℝ) (x : Length) :
    gain E L x = E*L*x.val / ((L+x.val)*(2*L+x.val)) := by
  have hx := x.property
  simp only [gain,reading,half]
  field_simp
  ring

theorem downhill (he : 0 < E) (hl : 0 < L) (x : Length) : 0 < gain E L x := by
  have hx := x.property
  rw [exchange hl]
  positivity

def book (E L ε : ℝ) : Account Length where
  step x y := y = half x
  energy _ := E
  source x := E - reading E L x
  observer := reading E L
  memory := reading E L
  detected x y := y = half x ∧ ε ≤ gain E L x
  tick x y := y = half x ∧ ε ≤ gain E L x

theorem laws (he : 0 < E) (hl : 0 < L) (ε : ℝ) : Laws (book E L ε) := by
  constructor
  · intro x y h
    change y = half x ∧ ε ≤ gain E L x at h
    obtain ⟨rfl,_⟩ := h
    exact ⟨rfl,rfl,(sub_pos.mp (downhill he hl x)).ne⟩
  · exact fun _ => he
  · intro x
    obtain ⟨a,b⟩ := range_reading he hl x
    exact ⟨(sub_pos.mpr b).le,a.le,sub_add_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => h

theorem matched (E L ε : ℝ) (x : Length) :
    (book E L ε).source x - (book E L ε).source (half x) = gain E L x ∧
    (book E L ε).observer (half x) - (book E L ε).observer x = gain E L x := by
  simp [book,gain]

theorem detectable (he : 0 < E) (hl : 0 < L) (x : Length) (n : ℕ) :
    (book E L 0).tick (run n x) (run (n+1) x) :=
  ⟨next_step n x,(downhill he hl _).le⟩

/-- At fixed instrument and fixed energy, there are detected transitions
whose two length labels and their separation are all below any bound. -/
theorem arbitrary (he : 0 < E) (hl : 0 < L) (x : Length) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, let a := run n x
             let b := run (n+1) x
             (book E L 0).tick a b ∧ b.val < a.val ∧ a.val < η ∧
             0 < a.val-b.val ∧ a.val-b.val < η := by
  obtain ⟨n,hn⟩ := below x hη
  have hb : (run (n+1) x).val < (run n x).val := by
    rw [next_step]
    exact div_lt_self (run n x).property one_lt_two
  exact ⟨n,detectable he hl x n,hb,hn,sub_pos.mpr hb,
    (sub_lt_self _ (run (n+1) x).property).trans hn⟩

theorem accumulated (E L : ℝ) (n : ℕ) (x : Length) :
    ∑ i ∈ Finset.range n, gain E L (run i x) = reading E L (run n x) - reading E L x := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,next_step]
    unfold gain
    ring

theorem tail_bound (he : 0 < E) (hl : 0 < L) (x : Length) (n : ℕ) :
    (∑ i ∈ Finset.range n, gain E L (run i x)) < E*x.val/L := by
  rw [accumulated]
  have hx := x.property
  calc
    _ < E - reading E L x :=
      by linarith [(range_reading he hl (run n x)).2]
    _ = E*x.val/(L+x.val) := by unfold reading; field_simp; ring
    _ < E*x.val/L := div_lt_div_of_pos_left (mul_pos he hx) hl (lt_add_of_pos_right _ hx)

/-- Any positive threshold eventually hides every finite sum of future gains. -/
theorem tail_hidden (he : 0 < E) (hl : 0 < L) (x : Length) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ k : ℕ,
      (∑ i ∈ Finset.range k, gain E L (run i (run n x))) < ε := by
  obtain ⟨n,hn⟩ := below x (div_pos (mul_pos hε hl) he)
  exact ⟨n,fun k => (tail_bound he hl (run n x) k).trans
    ((div_lt_iff₀ hl).mpr ((lt_div_iff₀' he).mp hn))⟩

/-- The first transfer has no length dependence if each apparatus chooses
its own initial length as its reference. This changes the apparatus. -/
theorem reference_gain (E : ℝ) (x : Length) : gain E x.val x = E/6 := by
  rw [exchange x.property]
  have hx := x.property
  field_simp
  ring

theorem retuned {E ε : ℝ} (he : 0 < E) (hε : ε ≤ E/6) (x : Length) :
    Laws (book E x.val ε) ∧ (book E x.val ε).tick x (half x) := by
  exact ⟨laws he x.property _,rfl,by rw [reference_gain]; exact hε⟩

theorem eventually_silent (he : 0 < E) (hl : 0 < L) (x : Length) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ k : ℕ, ¬ (book E L ε).detected (run (n+k) x) (run (n+k+1) x) := by
  obtain ⟨n,hn⟩ := tail_hidden he hl x hε
  refine ⟨n,fun k h => ?_⟩
  have hh : ε ≤ gain E L (run (n+k) x) := h.2
  rw [compose] at hh
  have bound : gain E L (run k (run n x)) ≤
      ∑ i ∈ Finset.range (k+1), gain E L (run i (run n x)) := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => (downhill he hl _).le)
  exact (not_lt.mpr (hh.trans bound)) (hn (k+1))

def scale (a : Length) (x : Length) : Length := ⟨a.val*x.val,mul_pos a.property x.property⟩

theorem identical_record (E L : ℝ) (a x : Length) (n : ℕ) :
    reading E (a.val*L) (run n (scale a x)) = reading E L (run n x) := by
  have ha := a.property
  simp only [reading,run,scale]
  rw [show a.val*L + a.val*x.val/2^n = a.val*(L+x.val/2^n) by ring,
      show E * (a.val * L) = a.val * (E * L) by ring]
  exact mul_div_mul_left _ _ ha.ne'

end ResolutionAccount
