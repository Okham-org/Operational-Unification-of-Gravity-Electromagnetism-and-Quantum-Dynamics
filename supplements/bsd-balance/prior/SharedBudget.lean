import Modelos
import Mathlib.Tactic

/-! A single conserved budget with two preparation labels. Coordinates x
and y specify portions of the same delivered energy in the same units.
The interpolation defines a mathematical account. No physical mixing
device is assumed to exist. -/
noncomputable section
namespace SharedBudget
open DimensionModels

structure Load (E : ℝ) where
  x : ℝ
  y : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  cap : x+y ≤ E

variable {E : ℝ}

def cost (u : Load E) := u.x + u.y
def mass (m p k : ℝ) (u : Load E) := m + p*u.x + k*u.y

def book (E m A p k : ℝ) : Account (Load E) where
  step _ _ := True
  energy _ := E
  observer u := cost u
  source u := E - cost u
  memory u := mass m p k u / A
  detected u v := mass m p k u / A ≠ mass m p k v / A
  tick u v := u.x ≤ v.x ∧ u.y ≤ v.y ∧ cost u < cost v

def zero (h : 0 < E) : Load E := ⟨0,0,le_rfl,le_rfl,by linarith⟩
def field (h : 0 < E) : Load E := ⟨E,0,h.le,le_rfl,by linarith⟩
def shell (h : 0 < E) : Load E := ⟨0,E,le_rfl,h.le,by linarith⟩

theorem laws {m A p k : ℝ} (h : 0 < E) (ha : 0 < A) (hp : 0 < p) (hk : 0 < k) :
    Laws (book E m A p k) := by
  constructor
  · exact fun _ _ d => ⟨trivial,rfl,d⟩
  · exact fun _ => h
  · exact fun u => ⟨sub_nonneg.mpr u.cap, add_nonneg u.hx u.hy,sub_add_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · rintro u v ⟨hx,hy,lt⟩
    apply ne_of_lt
    apply div_lt_div_of_pos_right _ ha
    unfold cost at lt
    unfold mass
    rcases hx.eq_or_lt with same|x
    · have y : u.y < v.y := by linarith
      rw [same]
      linarith [mul_lt_mul_of_pos_left y hk]
    · linarith [mul_lt_mul_of_pos_left x hp, mul_le_mul_of_nonneg_left hy hk.le]

theorem reversible (m A p k : ℝ) (u v w : Load E) :
    let a := book E m A p k
    a.step u v ∧ a.step v u ∧ a.step u w ∧
    (a.source v - a.source u) + (a.observer v - a.observer u) = 0 ∧
    (a.memory v - a.memory u) + (a.memory w - a.memory v) = a.memory w - a.memory u := by
  simp only [book]
  exact ⟨trivial,trivial,trivial,by ring,by ring⟩

theorem active (m A p k : ℝ) (h : 0 < E) :
    let a := book E m A p k
    a.tick (zero h) (field h) ∧ a.tick (zero h) (shell h) ∧
    a.observer (field h) = E ∧ a.observer (shell h) = E ∧
    a.memory (field h) = (m+p*E)/A ∧ a.memory (shell h) = (m+k*E)/A := by
  simp [book,cost,zero,field,shell,mass,h,h.le]

theorem split_residual (u v : Load E) (eq : cost u = cost v) (m A p k : ℝ) :
    (book E m A p k).memory u - (book E m A p k).memory v =
    (p-k)*(u.x-v.x)/A := by
  unfold cost at eq
  have ry : u.y = v.x + v.y - u.x := by linarith
  simp only [book,mass,ry]
  ring

/-- A nonzero swap tests the two slopes without reference to a baseline. -/
theorem one_swap {A : ℝ} (ha : 0 < A) (m p k : ℝ) (u v : Load E)
    (eq : cost u = cost v) (ne : u.x ≠ v.x) :
    (book E m A p k).memory u = (book E m A p k).memory v ↔ p = k := by
  rw [← sub_eq_zero, split_residual u v eq, div_eq_zero_iff, mul_eq_zero]
  simp [sub_eq_zero,ne,ha.ne']

/-- Forgetting the channel label is legitimate exactly in the equal case. -/
theorem factor {A : ℝ} (h : 0 < E) (ha : 0 < A) (m p k : ℝ) :
    (∃ f : ℝ → ℝ, ∀ u : Load E, (book E m A p k).memory u = f (cost u)) ↔ p = k := by
  constructor
  · rintro ⟨f,hf⟩
    have e : cost (field h) = cost (shell h) := by simp [cost,field,shell]
    exact (one_swap ha m p k _ _ e h.ne').mp (by rw [hf,hf,e])
  · rintro rfl
    exact ⟨fun z => (m+p*z)/A,by intro u; simp only [book,mass,cost]; ring⟩

end SharedBudget
