import ActionCore
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
Variation of an abelian Maxwell action on a real cochain complex.
Potentials and variations belong to the same vector space. B includes the
constitutive law, metric signs and integration weights. We assume symmetry
but neither positivity nor invertibility. Only exact fields F = d A occur.
-/

noncomputable section
namespace RelMaxwell

variable {A F G X K : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup K] [Module ℝ K]

variable (d : A →ₗ[ℝ] F) (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (J : A →ₗ[ℝ] ℝ) (a : A)

/-- A scalar action on potentials, before stationarity is imposed. -/
def action : ℝ := B (d a) (d a) / 2 - J a

def path (v : A) (t : ℝ) : ℝ := action d B J (a + t • v)

theorem expansion (hB : ∀ f g, B f g = B g f) (v : A) (t : ℝ) :
    path d B J a v t = action d B J a +
      t * (B (d a) (d v) - J v) + t * t * (B (d v) (d v) / 2) := by
  simp only [path, action, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hB (d v) (d a)]
  ring

theorem first_variation (hB : ∀ f g, B f g = B g f) (v : A) :
    HasDerivAt (path d B J a v) (B (d a) (d v) - J v) 0 := by
  rw [funext (expansion d B J a hB v)]
  have ht := hasDerivAt_id' (0 : ℝ)
  simpa using! (((hasDerivAt_const (0 : ℝ) (action d B J a)).add
    (ht.mul_const (B (d a) (d v) - J v))).add
    ((ht.mul ht).mul_const (B (d v) (d v) / 2)))

/-- Weak sourced Maxwell equation. No assumptions on the dimension of A or F. -/
theorem maxwell_iff (hB : ∀ f g, B f g = B g f) :
    ActionCore.Stationary (path d B J a) ↔ ∀ v, B (d a) (d v) = J v := by
  rw [ActionCore.stationary_iff (first_variation d B J a hB)]
  simp only [sub_eq_zero]

/-- The two field equations, in cochains and dual cochains. -/
theorem field_equations_iff (hB : ∀ f g, B f g = B g f)
    (d₂ : F →ₗ[ℝ] X) (h₂ : ∀ u, d₂ (d u) = 0) :
    ActionCore.Stationary (path d B J a) ↔
      d₂ (d a) = 0 ∧ (B (d a)).comp d = J := by
  rw [maxwell_iff d B J a hB, and_iff_right (h₂ a)]
  exact ⟨fun h => LinearMap.ext h, fun h v => DFunLike.congr_fun h v⟩

/-- A strong representative follows if a separating pairing and the
integration-by-parts identity hold on the chosen domain with its boundary conditions. -/
theorem strong_iff (hB : ∀ f g, B f g = B g f)
    (P : K →ₗ[ℝ] A →ₗ[ℝ] ℝ) (hsep : Function.Injective P)
    (δ : F →ₗ[ℝ] K) (hadj : ∀ f v, P (δ f) v = B f (d v)) (j : K) :
    ActionCore.Stationary (path d B (P j) a) ↔ δ (d a) = j := by
  rw [maxwell_iff d B (P j) a hB]
  constructor
  · intro h
    apply hsep
    apply LinearMap.ext
    intro v
    exact (hadj (d a) v).trans (h v)
  · intro h v
    rw [← hadj (d a) v, h]

variable (d₀ : G →ₗ[ℝ] A)

theorem gauge_field (h₀ : ∀ u, d (d₀ u) = 0) (u : G) : d (a + d₀ u) = d a := by
  rw [map_add, h₀, add_zero]

theorem gauge_action_iff (h₀ : ∀ u, d (d₀ u) = 0) :
    (∀ u, action d B J (a + d₀ u) = action d B J a) ↔ ∀ u, J (d₀ u) = 0 := by
  simp only [action, gauge_field d a d₀ h₀, map_add J, sub_right_inj, add_eq_left]

/-- Stationarity implies current conservation by testing on exact variations. -/
theorem conservation (hB : ∀ f g, B f g = B g f)
    (h₀ : ∀ u, d (d₀ u) = 0) (hs : ActionCore.Stationary (path d B J a)) :
    ∀ u, J (d₀ u) = 0 := by
  intro u
  rw [← (maxwell_iff d B J a hB).mp hs (d₀ u), h₀, map_zero]

theorem gauge_stationary_iff (hB : ∀ f g, B f g = B g f)
    (h₀ : ∀ u, d (d₀ u) = 0) (u : G) :
    ActionCore.Stationary (path d B J (a + d₀ u)) ↔ ActionCore.Stationary (path d B J a) := by
  rw [maxwell_iff d B J _ hB, maxwell_iff d B J a hB, gauge_field d a d₀ h₀]


section Finite
variable {E T : Type*} [Fintype E] [Fintype T]

/-- Diagonal metric on the face variables. Signs are unrestricted. -/
def weighted (w : T → ℝ) : (T → ℝ) →ₗ[ℝ] (T → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∑ i, w i * f i * g i)
    (by intros; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; ring)

theorem weighted_symm (w : T → ℝ) (f g : T → ℝ) :
    weighted w f g = weighted w g f := by
  change (∑ i, w i * f i * g i) = ∑ i, w i * g i * f i
  apply Finset.sum_congr rfl
  intros
  ring

/-- Pair a current vector with a variation of the potential. -/
def current (j : E → ℝ) : (E → ℝ) →ₗ[ℝ] ℝ := weighted (fun _ => 1) j

theorem current_apply (j v : E → ℝ) : current j v = ∑ e, j e * v e := by
  change (∑ e, 1 * j e * v e) = _
  simp

/-- Incidence matrix with rows indexed by oriented faces. -/
def incidence (D : T → E → ℝ) : (E → ℝ) →ₗ[ℝ] (T → ℝ) :=
  LinearMap.pi (fun i => current (D i))

omit [Fintype T] in
theorem incidence_apply (D : T → E → ℝ) (v : E → ℝ) (i : T) :
    incidence D v i = ∑ e, D i e * v e := current_apply (D i) v

/-- Edgewise Maxwell equation Dᵀ W D a = j. This proof includes the converse. -/
theorem finite_maxwell_iff (D : T → E → ℝ) (w : T → ℝ) (j a : E → ℝ) :
    ActionCore.Stationary (path (incidence D) (weighted w) (current j) a) ↔
      ∀ e, (∑ i, D i e * w i * (∑ k, D i k * a k)) = j e := by
  classical
  rw [maxwell_iff _ _ _ _ (weighted_symm w)]
  have transpose (v : E → ℝ) :
      weighted w (incidence D a) (incidence D v) =
        ∑ e, (∑ i, D i e * w i * (∑ k, D i k * a k)) * v e := by
    change (∑ i, w i * incidence D a i * incidence D v i) = _
    simp only [incidence_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  constructor
  · intro h e
    have he := h (Pi.single e 1)
    rw [transpose, current_apply] at he
    simpa [Pi.single_apply, mul_ite] using he
  · intro h v
    rw [transpose, current_apply]
    simp only [h]

end Finite

section Coordinates

/-!
Coordinate form for finitely many directions. U can be a function space.
Dᵢ are assumed to commute for the complex identities and to be skew-adjoint
for integration by parts. These analytic hypotheses are explicit. This
section does not construct a function space or prove boundary regularity.
-/

variable {I U : Type*} [AddCommGroup U] [Module ℝ U]
variable (D : I → U →ₗ[ℝ] U)

def gradient : U →ₗ[ℝ] (I → U) := LinearMap.pi D

def curl : (I → U) →ₗ[ℝ] (I → I → U) :=
  LinearMap.pi fun i => LinearMap.pi fun k =>
    (D i).comp (LinearMap.proj k) - (D k).comp (LinearMap.proj i)

theorem curl_apply (u : I → U) (i k : I) :
    curl D u i k = D i (u k) - D k (u i) := rfl

theorem curl_skew (u : I → U) (i k : I) : curl D u k i = -curl D u i k := by
  rw [curl_apply, curl_apply, neg_sub]

/-- Homogeneous equation for the gauge transformation. -/
theorem curl_gradient (hc : ∀ i k f, D i (D k f) = D k (D i f)) (u : U) :
    curl D (gradient D u) = 0 := by
  funext i k
  exact sub_eq_zero.mpr (hc i k u)

/-- First pair of Maxwell equations in coordinates. -/
theorem bianchi (hc : ∀ i k f, D i (D k f) = D k (D i f)) (u : I → U) (i k l : I) :
    D i (curl D u k l) + D k (curl D u l i) + D l (curl D u i k) = 0 := by
  simp only [curl_apply, map_sub]
  rw [hc i k (u l), hc i l (u k), hc k l (u i)]
  abel

variable [Fintype I] (P : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (s : I → ℝ)

def component (i k : I) : (I → I → U) →ₗ[ℝ] U :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : I => U) k).comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : I => I → U) i)

/-- The factor compensates for counting both orders of each index pair.
The field term in the action is −(1/4) ∑ᵢₖ sᵢ sₖ ⟨Fᵢₖ,Fᵢₖ⟩. -/
def metric : (I → I → U) →ₗ[ℝ] (I → I → U) →ₗ[ℝ] ℝ :=
  ∑ i, ∑ k, (-(s i * s k) / 2) • P.compl₁₂ (component i k) (component i k)

theorem metric_apply (f g : I → I → U) : metric P s f g =
    ∑ i, ∑ k, (-(s i * s k) / 2) * P (f i k) (g i k) := by
  simp only [metric, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.compl₁₂_apply, component, LinearMap.comp_apply, LinearMap.proj_apply]

theorem metric_symm (hp : ∀ x y, P x y = P y x) (f g : I → I → U) :
    metric P s f g = metric P s g f := by
  rw [metric_apply, metric_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [hp]

def couple (j : I → U) : (I → U) →ₗ[ℝ] ℝ :=
  ∑ k, (P (j k)).comp (LinearMap.proj k)

theorem couple_apply (j v : I → U) : couple P j v = ∑ k, P (j k) (v k) := by
  simp only [couple, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- The sum ∂ᵢ Fⁱᵏ for a constant diagonal inverse metric. -/
def divergence (f : I → I → U) (k : I) : U :=
  ∑ i, (s i * s k) • D i (f i k)

theorem integration_by_parts (hip : ∀ i x y, P x (D i y) = -P (D i x) y)
    (u v : I → U) : metric P s (curl D u) (curl D v) =
      couple P (divergence D s (curl D u)) v := by
  rw [metric_apply, couple_apply]
  simp only [show ∀ i k, curl D v i k = D i (v k) - D k (v i) from curl_apply D v,
    map_sub, mul_sub, Finset.sum_sub_distrib, divergence, map_sum,
    LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [curl_skew D u i k, map_neg, LinearMap.neg_apply, hip]
  ring


theorem coupled_eq_iff (hp : Function.Injective P) (j r : I → U) :
    (∀ v, couple P r v = couple P j v) ↔ r = j := by
  classical
  constructor
  · intro h
    funext k
    apply hp
    apply LinearMap.ext
    intro x
    have hh := h (Pi.single k x)
    simpa [couple_apply, Pi.single_apply, apply_ite] using hh
  · intro h v
    rw [h]

/-- Both Maxwell equations. Only the scalar integration-by-parts identity is
assumed. Neither the divergence formula nor any field equation is an input. -/
theorem coordinate_maxwell_iff (hc : ∀ i k f, D i (D k f) = D k (D i f))
    (hp : ∀ x y, P x y = P y x) (hsep : Function.Injective P)
    (hip : ∀ i x y, P x (D i y) = -P (D i x) y) (j u : I → U) :
    ActionCore.Stationary (path (curl D) (metric P s) (couple P j) u) ↔
      (∀ i k l, D i (curl D u k l) + D k (curl D u l i) + D l (curl D u i k) = 0) ∧
        (∀ k, (∑ i, (s i * s k) • D i (curl D u i k)) = j k) := by
  rw [maxwell_iff _ _ _ _ (metric_symm P s hp), and_iff_right (bianchi D hc u)]
  simp only [integration_by_parts D P s hip]
  rw [coupled_eq_iff P hsep]
  exact ⟨fun h k => congrFun h k, fun h => funext h⟩

/-- Continuity of the source ∑ₖ ∂ₖ jᵏ = 0 follows from stationarity. -/
theorem continuity (hc : ∀ i k f, D i (D k f) = D k (D i f))
    (hp : ∀ x y, P x y = P y x) (hsep : Function.Injective P)
    (hip : ∀ i x y, P x (D i y) = -P (D i x) y) (j u : I → U)
    (hs : ActionCore.Stationary (path (curl D) (metric P s) (couple P j) u)) :
    ∑ k, D k (j k) = 0 := by
  apply hsep
  apply LinearMap.ext
  intro x
  have h := conservation (curl D) (metric P s) (couple P j) u (gradient D)
    (metric_symm P s hp) (curl_gradient D hc) hs x
  simp only [couple_apply, gradient, LinearMap.pi_apply, hip, Finset.sum_neg_distrib,
    neg_eq_zero] at h
  simp only [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply]
  exact h

end Coordinates

section Mode
/-!
Real two-component Fourier coefficients, four directions and signature
(−,+,+,+). The derivative matrices are supplied explicitly. This is a
finite mode calculation, without analytic claims about Fourier synthesis.
-/

def planePair : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.1 + x.2 * y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem planePair_symm (x y : ℝ × ℝ) : planePair x y = planePair y x := by
  simp only [planePair, LinearMap.mk₂_apply]
  ring

theorem planePair_sep : Function.Injective planePair := by
  intro x y h
  apply Prod.ext
  · simpa [planePair] using DFunLike.congr_fun h (1, 0)
  · simpa [planePair] using DFunLike.congr_fun h (0, 1)

def rotation : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (-x.2, x.1)
  map_add' := by intros; simp [add_comm]
  map_smul' := by intros; simp

def signature (i : Fin 4) : ℝ := if i = 0 then -1 else 1

variable (ω k : ℝ)

def modeD (i : Fin 4) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (if i = 0 then ω else if i = 1 then -k else 0) • rotation

theorem mode_commute (i l : Fin 4) (x : ℝ × ℝ) :
    modeD ω k i (modeD ω k l x) = modeD ω k l (modeD ω k i x) := by
  simp only [modeD, LinearMap.smul_apply, map_smul]
  exact smul_comm _ _ _

theorem mode_parts (i : Fin 4) (x y : ℝ × ℝ) :
    planePair x (modeD ω k i y) = -planePair (modeD ω k i x) y := by
  simp only [modeD, LinearMap.smul_apply]
  generalize (if i = 0 then ω else if i = 1 then -k else 0) = c
  simp [planePair, rotation]
  ring

def transverse (c : ℝ) (i : Fin 4) : ℝ × ℝ := if i = 2 then (c, 0) else 0

def modePath (j u : Fin 4 → ℝ × ℝ) :=
  path (curl (modeD ω k)) (metric planePair signature) (couple planePair j) u

/-- Transverse unit amplitude, with source amplitude b. -/
theorem transverse_iff (b : ℝ) :
    ActionCore.Stationary (modePath ω k (transverse b) (transverse 1)) ↔ ω^2 - k^2 = b := by
  unfold modePath
  rw [coordinate_maxwell_iff _ _ _ (mode_commute ω k) planePair_symm planePair_sep
      (mode_parts ω k), and_iff_right (bianchi _ (mode_commute ω k) _)]
  constructor
  · intro h
    have hh := congrArg Prod.fst (h 2)
    simp [Fin.sum_univ_four, modeD, signature, curl_apply, rotation, transverse] at hh
    rw [← hh]
    ring
  · rintro rfl i
    fin_cases i <;> apply Prod.ext <;>
      simp [Fin.sum_univ_four, modeD, signature, curl_apply, rotation, transverse]
    ring


/-- Vacuum dispersion in units where the speed of light is one. -/
theorem vacuum_iff :
    ActionCore.Stationary (modePath ω k 0 (transverse 1)) ↔ ω^2 = k^2 := by
  have hz : transverse 0 = 0 := by funext i; simp [transverse]
  rw [← hz, transverse_iff, sub_eq_zero]

/-- At ω = 2 and k = 1 the field is nonzero and the required source
amplitude is 3. The same potential is not stationary in vacuum. -/
theorem nonzero_solution :
    ActionCore.Stationary (modePath 2 1 (transverse 3) (transverse 1)) ∧
      curl (modeD 2 1) (transverse 1) 0 2 ≠ 0 ∧
      ¬ActionCore.Stationary (modePath 2 1 0 (transverse 1)) := by
  rw [transverse_iff, vacuum_iff]
  norm_num [curl_apply, modeD, rotation, transverse, Prod.ext_iff]

/-- A pure temporal source oscillating at nonzero frequency is inadmissible
in this mode because its divergence cannot vanish. -/
theorem inadmissible (hω : ω ≠ 0) (u : Fin 4 → ℝ × ℝ) :
    ¬ActionCore.Stationary
      (modePath ω k (fun i => if i = 0 then (1, 0) else 0) u) := by
  intro hs
  have h := continuity (modeD ω k) planePair signature (mode_commute ω k)
    planePair_symm planePair_sep (mode_parts ω k) _ u hs
  apply hω
  simpa [Fin.sum_univ_four, modeD, rotation] using congrArg Prod.snd h

end Mode

end RelMaxwell
