import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Initial two-axis response for opposite radial field velocities.
    All derivatives use the normalization x(0)=1, b(0)=0, b'(0)=1.
    The input mode velocities and their derivatives come from the specified
    local field equation. The wave number must be nonzero if the magnetic
    direction implements the clock. -/
noncomputable section
namespace ElectricPair

def beta (x b : ℝ → ℝ) (t : ℝ) := b t / x t
def tangent (p q : ℝ → ℝ) (t : ℝ) :=
  (p 0 * q t - q 0 * p t) / (p 0 * p t + q 0 * q t)
def slope (h k g : ℝ) := (k^2 - h*g)/(1+h^2)

theorem beta_unit {x b : ℝ → ℝ} {h : ℝ} (hx : x 0 = 1) (hb : b 0 = 0)
    (dx : HasDerivAt x h 0) (db : HasDerivAt b 1 0) :
    beta x b 0 = 0 ∧ HasDerivAt (beta x b) 1 0 := by
  refine ⟨by simp [beta,hb], ?_⟩
  have temp := db.div dx (by simp [hx])
  apply temp.congr_deriv
  simp [hx,hb]

theorem electric {p q : ℝ → ℝ} {h k g : ℝ}
    (hp : p 0 = h) (hq : q 0 = 1)
    (dp : HasDerivAt p (-(k^2)) 0) (dq : HasDerivAt q (-g) 0) :
    tangent p q 0 = 0 ∧ HasDerivAt (tangent p q) (slope h k g) 0 := by
  have d : 0 < 1+h^2 := by positivity
  have hn : p 0*p 0 + q 0*q 0 ≠ 0 := by rw [hp,hq]; nlinarith
  refine ⟨by simp [tangent,hq], ?_⟩
  have H := ((dq.const_mul (p 0)).sub (dp.const_mul (q 0))).div
    ((dp.const_mul (p 0)).add (dq.const_mul (q 0))) hn
  apply H.congr_deriv
  simp only [hp,hq,Pi.add_apply,Pi.sub_apply]
  rw [show h*h+1*1=1+h^2 by ring]
  unfold slope
  field_simp
  ring

-- If a differentiable electric readout is expressed as a function of beta,
-- its derivative at zero equals the slope computed in conformal time.
theorem in_clock {x b p q reading : ℝ → ℝ} {h k g E : ℝ}
    (hx : x 0 = 1) (hb : b 0 = 0)
    (dx : HasDerivAt x h 0) (db : HasDerivAt b 1 0)
    (hp : p 0 = h) (hq : q 0 = 1)
    (dp : HasDerivAt p (-(k^2)) 0) (dq : HasDerivAt q (-g) 0)
    (observed : tangent p q =ᶠ[nhds 0] reading ∘ beta x b)
    (dr : HasDerivAt reading E 0) :
    E = slope h k g := by
  obtain ⟨b0,db0⟩ := beta_unit hx hb dx db
  have hread : HasDerivAt reading E (beta x b 0) := by rwa [b0]
  have hEL := (hread.comp 0 db0).congr_of_eventuallyEq observed
  simpa using hEL.unique (electric hp hq dp dq).2

def waveSq (h ePlus eMinus : ℝ) := (1+h^2)*(ePlus+eMinus)/2
def coupling (h ePlus eMinus : ℝ) := (1+h^2)*(eMinus-ePlus)/(2*h)

theorem recover_wave (h k g : ℝ) :
    waveSq h (slope h k g) (slope (-h) k g) = k^2 := by
  unfold waveSq slope
  rw [neg_sq]
  field_simp
  ring

theorem recover_coupling {h : ℝ} (hh : h ≠ 0) (k g : ℝ) :
    coupling h (slope h k g) (slope (-h) k g) = g := by
  unfold coupling slope
  rw [neg_sq]
  field_simp
  ring

theorem consistency {h k g Eplus Eminus : ℝ} (hh : h ≠ 0)
    (hp : Eplus = slope h k g) (hm : Eminus = slope (-h) k g) :
    waveSq h Eplus Eminus = k^2 ∧ coupling h Eplus Eminus = g := by
  rw [hp,hm]
  exact ⟨recover_wave h k g, recover_coupling hh k g⟩

theorem no_signed_wave (h k g : ℝ) : slope h (-k) g = slope h k g := by
  simp [slope]

theorem no_coupling_at_zero (k g : ℝ) : slope 0 k g = k^2 := by
  simp [slope]

theorem example_slopes :
    slope 1 3 7 = 1 ∧ slope (-1) 3 7 = 8 ∧
    waveSq 1 1 8 = 9 ∧ coupling 1 1 8 = 7 := by
  norm_num [slope,waveSq,coupling]

end ElectricPair
