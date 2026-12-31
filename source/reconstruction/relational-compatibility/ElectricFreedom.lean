import GaussAnnulus
import CouplingScales
import Modelos

/-!
Each recorded state is a static endpoint of a quasi-static discharge.
No law of dissipation or duration between endpoints is asserted. The
closed account includes the energy delivered to an ideal receiver.
-/
noncomputable section
namespace ElectricFreedom
open RadialAction GaussAnnulus DimensionModels

abbrev Fraction := Set.Icc (0:ℝ) 1
def full : Fraction := ⟨1,by norm_num⟩
def empty : Fraction := ⟨0,by norm_num⟩

variable (s : Shell) (q : ℝ)
def heat (x : Fraction) := stored s q 1 - stored s q x
def discharge : Account Fraction where
  step x y := y ≤ x
  energy _ := stored s q 1
  source x := stored s q x
  observer x := heat s q x
  memory x := heat s q x
  detected x y := y < x
  tick x y := y < x

theorem positive (hq : 0 < q) : 0 < alpha s q := by
  have hz := s.kinetic
  unfold alpha
  positivity

theorem stored_strict (hq : 0 < q) {x y : Fraction} (h : x < y) :
    stored s q x < stored s q y := by
  have d : (x:ℝ)^2 < (y:ℝ)^2 := by
    have hxy : (x:ℝ) < y := h
    nlinarith [x.property.1]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right d (positive s q hq)) (geometry s)) two_pos

theorem closed (hq : 0 < q) : Laws (discharge s q) := by
  constructor
  · intro x y h
    refine ⟨le_of_lt (show y < x from h), rfl, ?_⟩
    change heat s q x ≠ heat s q y
    exact (sub_lt_sub_left (stored_strict s q hq (show y < x from h)) _).ne
  · intro _
    have a := positive s q hq
    have b := geometry s
    change 0 < stored s q 1
    unfold stored
    positivity
  · intro x
    have mx : stored s q x ≤ stored s q 1 := by
      rcases lt_or_eq_of_le x.property.2 with lt|eq
      · exact stored_strict s q hq (x := x) (y := full) lt |>.le
      · rw [eq]
    have a := positive s q hq
    have b := geometry s
    refine ⟨?_, sub_nonneg.mpr mx, add_sub_cancel _ _⟩
    change 0 ≤ stored s q x
    unfold stored
    positivity
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => h

theorem actual_transfer :
    (discharge s q).tick full empty ∧
    (discharge s q).observer full = 0 ∧
    (discharge s q).observer empty = stored s q 1 := by
  change (0:ℝ) < 1 ∧ heat s q full = 0 ∧ heat s q empty = _
  simp [heat,full,empty,stored]

/-- Expressed entirely in the measured geometry and released energy,
in units with c and the action quantum equal to one. -/
def reading := 2 * (discharge s q).observer empty / shape s

theorem recover : reading s q = alpha s q := by
  rw [reading,(actual_transfer s q).2.2,stored]
  have h := geometry s
  field_simp

theorem split (left right : Shell)
    (a : left.a = s.a) (b : right.b = s.b) (mid : left.b = right.a)
    (z : left.Z = s.Z) (w : right.Z = s.Z) (n : ℝ) :
    stored left q n + stored right q n = stored s q n ∧
    voltage left (radial left q n) + voltage right (radial right q n) =
      voltage s (radial s q n) := by
  rw [read,read,read]
  unfold stored shape alpha
  rw [a,b,mid,z,w]
  constructor <;> ring

def compatible :=
  Laws (discharge s q) ∧ (discharge s q).tick full empty ∧
  Compatible s (action s q) q q ∧
  ∀ x : Fraction, stationary s (action s q) x (radial s q x) ∧
    (discharge s q).source x = pair s (radial s q x) (radial s q x) / 2 ∧
    HasDerivAt (stored s q) (q * voltage s (radial s q x)) (x:ℝ)

theorem realize (hq : 0 < q) : compatible s q :=
  ⟨closed s q hq, (actual_transfer s q).1, works s q, fun x =>
    ⟨solution s q x, (energy s q x).1.symm, charge_work s q x⟩⟩

/-- All positive values occur even at fixed radii and fixed Maxwell
normalization. A particular physical charge is a further input. -/
theorem arbitrary (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ compatible s c ∧ reading s c = a := by
  have hZ := s.kinetic
  have h : 0 < 4*Real.pi*s.Z := by positivity
  have k := mul_pos ha h
  refine ⟨_, Real.sqrt_pos.mpr k, realize s _ (Real.sqrt_pos.mpr k), ?_⟩
  rw [recover,alpha,Real.sq_sqrt k.le,mul_div_cancel_right₀ _ h.ne']

theorem not_selected :
    ¬ ∃ a : ℝ, ∀ c : ℝ, 0 < c → compatible s c → reading s c = a := by
  rintro ⟨a,h⟩
  obtain ⟨u,hu,cu,eu⟩ := arbitrary s 1 one_pos
  obtain ⟨v,hv,cv,ev⟩ := arbitrary s 2 two_pos
  linarith [h u hu cu,h v hv cv]

theorem units {p r : CouplingScales.Parameters} (h : CouplingScales.ratios p = CouplingScales.ratios r)
    {t : Shell} (u : s.Z = p.Z) (v : t.Z = r.Z) :
    reading s p.q = reading t r.q := by
  have eq := congrArg Prod.fst h
  change p.q^2/p.Z = r.q^2/r.Z at eq
  rw [recover,recover,alpha,alpha,u,v]
  have z := p.hZ
  have z' := r.hZ
  have hp := Real.pi_pos
  field_simp at eq ⊢
  linarith

end ElectricFreedom
