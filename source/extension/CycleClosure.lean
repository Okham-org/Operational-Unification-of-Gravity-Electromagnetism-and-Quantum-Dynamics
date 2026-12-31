import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Pairwise and joint consistency on two independent marked cycles.
All phase tolerances below are chord distances on the unit circle.
-/
noncomputable section
namespace CycleClosure

abbrev Cycles := ℤ × ℤ
def e₁ : Cycles := (1,0)
def e₂ : Cycles := (0,1)

section Exact
variable {G : Type*} [CommGroup G]

def character (χ : Cycles → G) : Prop :=
  χ 0 = 1 ∧ ∀ x y, χ (x+y) = χ x * χ y

def phases (a b : G) (x : Cycles) := a ^ x.1 * b ^ x.2

theorem realizes (a b : G) : character (phases a b) ∧ phases a b e₁ = a ∧
    phases a b e₂ = b ∧ phases a b (e₁+e₂) = a*b := by
  refine ⟨⟨by simp [phases],?_⟩,by simp [phases,e₁],by simp [phases,e₂],
      by simp [phases,e₁,e₂]⟩
  intro x y
  simp only [phases,Prod.fst_add,Prod.snd_add,zpow_add]
  exact mul_mul_mul_comm _ _ _ _

def together (a b c : G) : Prop :=
  ∃ χ : Cycles → G, character χ ∧ χ e₁ = a ∧ χ e₂ = b ∧ χ (e₁+e₂) = c

def by_pairs (a b c : G) : Prop :=
  (∃ χ : Cycles → G, character χ ∧ χ e₁ = a ∧ χ e₂ = b) ∧
  (∃ χ : Cycles → G, character χ ∧ χ e₁ = a ∧ χ (e₁+e₂) = c) ∧
  (∃ χ : Cycles → G, character χ ∧ χ e₂ = b ∧ χ (e₁+e₂) = c)

theorem all_pairs (a b c : G) : by_pairs a b c := by
  obtain ⟨h,ha,hb,_⟩ := realizes a b
  obtain ⟨j,ja,_,jc⟩ := realizes a (c/a)
  obtain ⟨k,_,kb,kc⟩ := realizes (c/b) b
  exact ⟨⟨_,h,ha,hb⟩,⟨_,j,ja,jc.trans (mul_div_cancel a c)⟩,
    ⟨_,k,kb,kc.trans (div_mul_cancel c b)⟩⟩

theorem together_iff (a b c : G) : together a b c ↔ c = a*b := by
  constructor
  · rintro ⟨χ,h,rfl,rfl,rfl⟩
    exact h.2 _ _
  · rintro rfl
    exact ⟨_,realizes a b⟩
end Exact

theorem minimal_conflict :
    by_pairs (1 : Circle) 1 (-1) ∧ ¬ together (1 : Circle) 1 (-1) := by
  refine ⟨all_pairs _ _ _,?_⟩
  rw [together_iff]
  intro h
  have hc := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at hc

def chord (x y : Circle) : ℝ := ‖(x : ℂ)-(y : ℂ)‖

def fits (a b c : Circle) (u v w : ℝ) : Prop :=
  ∃ χ : Cycles → Circle, character χ ∧ chord a (χ e₁) ≤ u ∧
    chord b (χ e₂) ≤ v ∧ chord c (χ (e₁+e₂)) ≤ w

theorem triangle (x y z : Circle) : chord x z ≤ chord x y + chord y z := by
  unfold chord
  simpa using norm_add_le ((x : ℂ)-y) ((y : ℂ)-z)

theorem product_error (x y a b : Circle) :
    chord (x*y) (a*b) ≤ chord a x + chord b y := by
  have h := triangle (x*y) (a*y) (a*b)
  unfold chord at *
  simp only [Circle.coe_mul,← sub_mul,← mul_sub,norm_mul,Circle.norm_coe,mul_one,
    one_mul] at h
  rwa [norm_sub_rev (x : ℂ), norm_sub_rev (y : ℂ)] at h

theorem closure_bound {a b c : Circle} {u v w : ℝ} (h : fits a b c u v w) :
    chord c (a*b) ≤ u+v+w := by
  obtain ⟨χ,hχ,ha,hb,hc⟩ := h
  rw [hχ.2] at hc
  calc
    _ ≤ _ := triangle c (χ e₁ * χ e₂) (a*b)
    _ ≤ w + (u+v) := add_le_add hc ((product_error _ _ _ _).trans (add_le_add ha hb))
    _ = _ := add_comm _ _

theorem rejects {a b c : Circle} {u v w : ℝ} (h : u+v+w < chord c (a*b)) :
    ¬ fits a b c u v w := fun f => not_le.mpr h (closure_bound f)

open scoped ComplexConjugate

theorem unit_coords (x : Circle) : (x : ℂ).re^2 + (x : ℂ).im^2 = 1 := by
  have h := Complex.sq_norm (x : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply, one_pow] at h
  simpa only [sq] using h.symm

-- A sharp sum of squared errors for the adversarial reading (1,1,-1).
theorem square_identity (x y : Circle) :
    chord 1 x ^ 2 + chord 1 y ^ 2 + chord (-1) (x*y) ^ 2 =
      3 + ‖(1 : ℂ) - x - conj (y : ℂ)‖^2 := by
  have hp := unit_coords (x*y)
  simp only [Circle.coe_mul,Complex.mul_re,Complex.mul_im] at hp
  simp only [chord,Circle.coe_one,Circle.coe_neg,Circle.coe_mul,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  linarith

theorem squared_bound {u v w : ℝ} (h : fits 1 1 (-1) u v w) :
    3 ≤ u^2 + v^2 + w^2 := by
  obtain ⟨χ,hχ,ha,hb,hc⟩ := h
  rw [hχ.2] at hc
  have hsq {a b : Circle} {r : ℝ} (he : chord a b ≤ r) : chord a b^2 ≤ r^2 :=
    pow_le_pow_left₀ (norm_nonneg _) he 2
  have lo : 3 ≤ chord 1 (χ e₁)^2 + chord 1 (χ e₂)^2 + chord (-1) (χ e₁ * χ e₂)^2 := by
    rw [square_identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact lo.trans (add_le_add (add_le_add (hsq ha) (hsq hb)) (hsq hc))

def sixty : Circle :=
  ⟨⟨1/2,Real.sqrt 3/2⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp
    linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]⟩

theorem sixty_errors : chord 1 sixty = 1 ∧ chord (-1) (sixty*sixty) = 1 := by
  have h₁ : chord 1 sixty = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    simp only [sixty,Circle.coe_one,Complex.sq_norm,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine ⟨h₁,?_⟩
  have h₂ : (1:ℂ)-sixty-conj (sixty:ℂ) = 0 := by
    apply Complex.ext <;> simp [sixty]; ring
  have he := square_identity sixty sixty
  rw [h₁,h₂,norm_zero] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  unfold chord at he
  linarith

theorem uniform_iff (ε : ℝ) : fits 1 1 (-1) ε ε ε ↔ 1 ≤ ε := by
  constructor
  · intro h
    have hs := squared_bound h
    obtain ⟨χ,_,ha,_⟩ := h
    have he : 0 ≤ ε := (norm_nonneg _).trans ha
    nlinarith
  · intro h
    obtain ⟨hc,hx,hy,hz⟩ := realizes sixty sixty
    refine ⟨_,hc,?_,?_,?_⟩
    · rwa [hx,sixty_errors.1]
    · rwa [hy,sixty_errors.1]
    · rwa [hz,sixty_errors.2]
end CycleClosure
