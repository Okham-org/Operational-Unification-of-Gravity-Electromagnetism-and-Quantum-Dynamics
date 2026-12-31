import Mechanics
import Modelos
import Mathlib.Analysis.Calculus.Deriv.Pow
import Principios.Records
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential

/-! Signed path costs, readout of physical decisions and positive balances.
    These are three different objects. No equality of action and energy. -/
noncomputable section
namespace Relational
open ActionCore DimensionModels

variable {X H R D : Type*}

def finish (x : X) : List X → X
  | [] => x
  | y :: ys => finish y ys

def sumCost (L : X → X → ℝ) (x : X) : List X → ℝ
  | [] => 0
  | y :: ys => L x y + sumCost L y ys

def legal (a : Account X) (x : X) : List X → Prop
  | [] => True
  | y :: ys => a.step x y ∧ legal a y ys

theorem anchor {a : Account X} (ha : Laws a) (x : X) (p : List X) (h : legal a x p) :
    a.energy x = a.energy (finish x p) := by
  induction p generalizing x with
  | nil => rfl
  | cons y ys ih => exact (ha.conservation x y h.1).trans (ih y h.2)

theorem composition (L : X → X → ℝ) (x : X) (p q : List X) :
    sumCost L x (p ++ q) = sumCost L x p + sumCost L (finish x p) q := by
  induction p generalizing x with
  | nil => simp [sumCost,finish]
  | cons y ys ih => simp only [List.cons_append,sumCost,finish,ih,add_assoc]

def shifted (L : X → X → ℝ) (f : X → ℝ) (x y : X) := L x y + (f y - f x)

theorem boundary (L : X → X → ℝ) (f : X → ℝ) (x : X) (p : List X) :
    sumCost (shifted L f) x p = sumCost L x p + (f (finish x p) - f x) := by
  induction p generalizing x with
  | nil => simp [sumCost,finish]
  | cons y ys ih => simp only [sumCost,finish,ih,shifted]; ring

theorem loop (L : X → X → ℝ) (f : X → ℝ) (x : X) (p : List X) (h : finish x p = x) :
    sumCost (shifted L f) x p = sumCost L x p := by simp [boundary,h]

theorem offsets (s : D → ℝ → ℝ) (c : D → ℝ) :
    Stationary (fun d e => s d e + c d) ↔ Stationary s := by
  constructor
  · intro h d
    have H := (h d).sub_const (c d)
    simp only [add_sub_cancel_right] at H
    exact H
  · exact fun h d => (h d).add_const (c d)

theorem fixed_ends (L : X → X → ℝ) (f : X → ℝ) (x y : X) (p : D → ℝ → List X)
    (h : ∀ d e, finish x (p d e) = y) :
    Stationary (fun d e => sumCost (shifted L f) x (p d e)) ↔
      Stationary (fun d e => sumCost L x (p d e)) := by
  simp only [boundary,h]
  exact offsets _ (fun _ => f y - f x)

theorem internal_node (L : ℝ → ℝ → ℝ) (x y z p q : ℝ)
    (hr : HasDerivAt (fun e => L x (y+e)) p 0)
    (hl : HasDerivAt (fun e => L (y+e) z) q 0) :
    HasDerivAt (fun e => sumCost L x [y+e,z]) 0 0 ↔ p + q = 0 := by
  simp only [sumCost,add_zero]
  have h := hr.add hl
  exact ⟨fun h0 => h.unique h0, fun he => he ▸ h⟩

/-- Decide stationarity from a record exactly when it is constant on every fibre.
    A physical law may have many equivalent residuals. -/
theorem readout (record : H → R) (S : H → D → ℝ → ℝ) (r : H → D → ℝ)
    (hd : ∀ x d, HasDerivAt (S x d) (r x d) 0) :
    (∃ read : R → Prop, ∀ h, read (record h) = Stationary (S h)) ↔
      ∀ x y, record x = record y → ((∀ d, r x d = 0) ↔ ∀ d, r y d = 0) := by
  rw [Principios.totalReadout_iff]
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ => by
    rw [eq_iff_iff,stationary_iff (hd x),stationary_iff (hd y)]

/-- Same value for every direction at the base point, opposite verdicts. -/
theorem value_insufficient :
    ¬ ∃ read : ℝ → Prop, ∀ b : ℝ, read (b * 0) = Stationary (fun (_ : Unit) e => b*e) := by
  rintro ⟨read,h⟩
  have H (b : ℝ) : read 0 ↔ b = 0 := by
    have hd : ∀ _ : Unit, HasDerivAt (fun e => b*e) b 0 :=
      fun _ => by simpa using (hasDerivAt_id' (0:ℝ)).const_mul b
    simpa [stationary_iff hd] using (h b).to_iff
  exact one_ne_zero ((H 1).mp ((H 0).mpr rfl))

/-- The same operational account permits both the displaced free path
    and the displaced oscillator path. Only the former is stationary. -/
def rest : Mechanics.Curve where
  x := fun _ => 1
  v := fun _ => 0
  dx := fun t => hasDerivAt_const t _
  cv := continuous_const

theorem different_dynamics :
    Laws (exchange ℝ) ∧ (exchange ℝ).tick 0 1 ∧ (exchange ℝ).step 1 1 ∧
    Stationary (Mechanics.path (Mechanics.oscillator 1 0) rest) ∧
    ¬ Stationary (Mechanics.path (Mechanics.oscillator 1 1) rest) := by
  refine ⟨exchange_laws ℝ, ⟨Or.inr (by simp), by simp⟩, Or.inl rfl, ?_⟩
  have H := Mechanics.newton rest 1
  have law (k : ℝ) := H k (fun _ => 0) continuous_const (fun t => hasDerivAt_const t _)
  simp only [law]
  simp [rest]

def energy (m k : ℝ) (x : ℝ × ℝ) := 1 + k*x.1^2/2 + m*x.2^2/2

def account (m k : ℝ) : Account (ℝ × ℝ) where
  energy := energy m k
  source := fun x => 1 + k*x.1^2/2
  observer := fun x => m*x.2^2/2
  memory := Prod.fst
  step := fun x y => energy m k x = energy m k y
  detected := fun x y => energy m k x = energy m k y ∧ x.1 ≠ y.1
  tick := fun x y => energy m k x = energy m k y ∧ x.1 < y.1

theorem account_laws (m k : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k) : Laws (account m k) := by
  constructor
  · exact fun _ _ h => ⟨h.1,h.1,h.2⟩
  · intro x
    unfold account energy
    dsimp
    positivity
  · intro x
    refine ⟨?_,?_,rfl⟩ <;> simp only [account] <;> positivity
  · exact fun _ _ h => h
  · exact fun _ _ h => ⟨h.1,h.2.ne⟩

theorem motion_allowed (q : Mechanics.Curve) (m k : ℝ) (acc : ℝ → ℝ)
    (ca : Continuous acc) (ha : ∀ t, HasDerivAt q.v (acc t) t)
    (hs : Stationary (Mechanics.path (Mechanics.oscillator m k) q)) (a b : ℝ) :
    (account m k).step (q.x a,q.v a) (q.x b,q.v b) := by
  let f := fun t => energy m k (q.x t,q.v t)
  have he := (Mechanics.newton q m k acc ca ha).mp hs
  have hd : ∀ t, HasDerivAt f 0 t := by
    intro t
    have h := ((((q.dx t).pow 2).const_mul k).div_const 2).const_add 1
    convert h.add ((((ha t).pow 2).const_mul m).div_const 2) using 1
    · rfl
    · norm_num
      linear_combination -(q.v t) * (he t)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) a b

/-- Two-level phase readout. The time difference and the flux are supplied. -/
def phase (S h : ℝ) := Complex.exp (Complex.I * (S / h : ℝ))
def arm (E T q flux : ℝ) := -E*T + q*flux

theorem phase_split (E T q flux h : ℝ) :
    phase (arm E T q flux) h = phase (-E*T) h * phase (q*flux) h := by
  simp only [phase, arm, add_div, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem two_levels (E T q flux h ω : ℝ) (hh : h ≠ 0) :
    (phase (arm E T q flux) h + phase (arm (E+h*ω) T q flux) h)/2 =
    phase (-E*T) h * phase (q*flux) h * ((1+Complex.exp (Complex.I * ((-ω*T : ℝ) : ℂ)))/2) := by
  have h1 : (-(E+h*ω)*T)/h = (-E*T)/h + (-ω*T) := by field_simp; ring
  rw [phase_split, phase_split]
  simp only [phase,h1,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

end Relational
