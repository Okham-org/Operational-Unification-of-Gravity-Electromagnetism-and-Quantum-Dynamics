import TransportRates
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Equilibrium photon thermometry with local clocks. Take h/k_B = 1 for
ordinary frequency. The Planck occupation and common Stefan-Boltzmann
density coefficient are additional physical hypotheses. No distance,
metric, particle mass or gravitational field enters the network argument.
-/
noncomputable section
namespace RadiativeBalance
open TransportRates

def occupation (ν T : ℝ) := (Real.exp (ν/T) - 1)⁻¹

/-- A nonzero probe mode is paired over the same number of cycles.
Its phase-space occupation is unchanged. This is a strong equilibrium
and transparency test. The mode intensities need not be equal. -/
def Link (A B r : ℝ) : Prop :=
  ∃ d f g : ℝ, 0 < d ∧ 0 < f ∧ 0 < g ∧ f*d = g*(r*d) ∧
    occupation f A = occupation g B

theorem planck (f g A B : ℝ) :
    occupation f A = occupation g B ↔ f/A = g/B := by
  simp only [occupation, inv_inj, sub_left_inj, Real.exp_eq_exp]

theorem link_iff {A B r : ℝ} (ha : 0 < A) (hb : 0 < B) :
    Link A B r ↔ r = A/B := by
  constructor
  · rintro ⟨d,f,g,hd,_,hg,c,eq⟩
    rw [← mul_assoc] at c
    have e := (div_eq_div_iff ha.ne' hb.ne').mp ((planck f g A B).mp eq)
    rw [mul_right_cancel₀ hd.ne' c, mul_assoc] at e
    exact (eq_div_iff hb.ne').mpr (mul_left_cancel₀ hg.ne' e)
  · rintro rfl
    refine ⟨1,A,B,one_pos,ha,hb,?_,(planck _ _ _ _).mpr ?_⟩
    · rw [mul_one,mul_one,mul_div_cancel₀ _ hb.ne']
    · rw [div_self ha.ne',div_self hb.ne']

/-- The measured ratio passes the same test for every positive mode.
One exact mode on a known Planck family suffices for the algebra. -/
theorem every_mode {A B r : ℝ} (ha : 0 < A) (hb : 0 < B) (h : Link A B r)
    {d f g : ℝ} (hd : 0 < d) (cycles : f*d = g*(r*d)) :
    occupation f A = occupation g B := by
  rw [← mul_assoc] at cycles
  rw [planck, mul_right_cancel₀ hd.ne' cycles, (link_iff ha hb).mp h]
  field_simp

def ratio (ρ σ : ℝ) := Real.sqrt (Real.sqrt (ρ/σ))

theorem density {A B a : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < a) :
    ratio (a*A^4) (a*B^4) = A/B := by
  rw [ratio, mul_div_mul_left _ _ hc.ne', ← div_pow,
    show (A/B)^4 = ((A/B)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (div_pos ha hb).le]

theorem predict {A B r a : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < a) :
    Link A B r ↔ r = ratio (a*A^4) (a*B^4) := by
  rw [link_iff ha hb, density ha hb hc]

variable {I : Type*} {E : I → I → ℝ → Prop} {T ρ N : I → ℝ} {a : ℝ}

structure Bath (E : I → I → ℝ → Prop) (T ρ : I → ℝ) (a : ℝ) : Prop where
  pos : ∀ i, 0 < T i
  common : 0 < a
  thermal : ∀ i, ρ i = a * (T i)^4
  matchMode : ∀ i j r, E i j r → Link (T i) (T j) r

theorem read (h : Bath E T ρ a) (b i : I) : ratio (ρ b) (ρ i) = T b / T i := by
  rw [h.thermal b, h.thermal i, density (h.pos b) (h.pos i) h.common]

/-- Every measured link is explained by the profile predicted from the
independently specified densities. No explicit cycle hypothesis is needed. -/
theorem fits (h : Bath E T ρ a) (b : I) : Fits E (fun i => ratio (ρ b) (ρ i)) := by
  refine ⟨fun i => by dsimp only; rw [read h]; exact div_pos (h.pos b) (h.pos i),?_⟩
  intro i j r e
  dsimp only
  rw [read h, read h, (link_iff (h.pos i) (h.pos j)).mp (h.matchMode i j r e)]
  field_simp [(h.pos b).ne', (h.pos i).ne', (h.pos j).ne']

theorem closes (h : Bath E T ρ a) (b : I) : Closed (Reversible E) :=
  closed_of_fit (reversible_fits.mpr (fits h b))

theorem held_out (h : Bath E T ρ a) {i j : I} {p : ℝ}
    (path : Walk (Reversible E) i j p) :
    p = ratio (ρ i) (ρ j) := by
  rw [telescope (reversible_fits.mpr (fits h i)) path,
      read h i i, div_self (h.pos i).ne', div_one]

/-- In a connected network every other fitted rate satisfies the
Tolman-Ehrenfest relation. The product is defined up to clock units. -/
theorem tolman (h : Bath E T ρ a) (conn : Connected (Reversible E))
    (fit : Fits E N) (i j : I) : T i * N i = T j * N j := by
  obtain ⟨p,path⟩ := conn i j
  have eq := (held_out h path).symm.trans (telescope (reversible_fits.mpr fit) path)
  rw [read h, div_eq_div_iff (h.pos j).ne' (fit.1 i).ne'] at eq
  exact eq.trans (mul_comm _ _)

/-- The anchor fixes the common multiplier. -/
theorem normalized (h : Bath E T ρ a) (conn : Connected (Reversible E)) (b : I) :
    ∀ N, (Fits E N ∧ N b = 1) ↔ N = fun i => ratio (ρ b) (ρ i) := by
  intro M
  constructor
  · rintro ⟨fit,hb⟩
    funext j
    rw [read h]
    have eq := tolman h conn fit b j
    rw [hb,mul_one,mul_comm (T j)] at eq
    exact (eq_div_iff (h.pos j).ne').mpr eq.symm
  · rintro rfl
    exact ⟨fits h b, by dsimp only; rw [read h, div_self (h.pos b).ne']⟩

/-- With redshifted positive modes but unrestricted changes in occupation,
unchanged endpoint thermal data tolerate any positive interval ratio. -/
theorem unpaired {A B r : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 0 < r)
    (diff : r ≠ A/B) :
    ∃ d f g : ℝ, 0 < d ∧ 0 < f ∧ 0 < g ∧ f*d = g*(r*d) ∧
      occupation f A ≠ occupation g B := by
  exact ⟨1,r,1,one_pos,hr,one_pos,by ring,
    fun eq => diff ((link_iff ha hb).mp ⟨1,r,1,one_pos,hr,one_pos,by ring,eq⟩)⟩

end RadiativeBalance
