import SectorSelection
import MagneticPair

/-!
Shared lapse, linear restrictions and real polygon periods.
Each component may have its own normed space. Only the scalar lapse
and the state on which the restrictions are evaluated are shared.
-/
noncomputable section
namespace FormComposition
open LapseInverse MeasureTheory Relational

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

section Common
variable (P : ∀ i, X →L[ℝ] E i)
    (A B J : ∀ i, ℝ → E i → ℝ) (a b : ∀ i, E i →L[ℝ] ℝ)

def combine (N : ℝ) (v : X) := ∑ i, A i N (P i v)

def pull : X →L[ℝ] ℝ := ∑ i, (a i).comp (P i)

theorem eval_pull (v : X) : pull P a v = ∑ i, a i (P i v) := by
  unfold pull
  generalize (Finset.univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [← ih]
    rfl

theorem restrict_twice (q : Y →L[ℝ] X) :
    (pull P a).comp q = pull (fun i => (P i).comp q) a := by
  ext y
  simp only [ContinuousLinearMap.comp_apply, eval_pull]

theorem common_covariance (ca : ∀ i, LapseInverse.Covariant (A i)) :
    LapseInverse.Covariant (combine P A) := by
  intro c N hc hn v
  unfold combine
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ca i c N hc hn]

theorem common_response (ra : ∀ i, Response (A i) (J i)) :
    Response (combine P A) (combine P J) := by
  intro N hn v
  unfold combine
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (A := fun i n => A i n (P i v))
    (fun i _ => ra i N hn (P i v))

theorem common_derivative (da : ∀ i, HasFDerivAt (A i 1) (a i) 0) :
    HasFDerivAt (combine P A 1) (pull P a) 0 := by
  exact HasFDerivAt.fun_sum (A := fun i x => A i 1 (P i x)) (fun i _ =>
    HasFDerivAt.comp (0 : X) (by rw [map_zero]; exact da i) (P i).hasFDerivAt)

/-- Only the total response is required to agree. Different component
responses may exchange contributions when restricted to the common state. -/
theorem common_ambiguity (R : ℝ → X → ℝ)
    (ca : ∀ i, LapseInverse.Covariant (A i)) (cb : ∀ i, LapseInverse.Covariant (B i))
    (ra : Response (combine P A) R) (rb : Response (combine P B) R)
    (da : ∀ i, HasFDerivAt (A i 1) (a i) 0) (db : ∀ i, HasFDerivAt (B i 1) (b i) 0)
    (N : ℝ) (hn : 0 < N) (v : X) :
    combine P A N v - combine P B N v = pull P (fun i => a i - b i) v := by
  rw [ambiguity _ _ R (pull P a) (pull P b)
    (common_covariance P A ca) (common_covariance P B cb) ra rb
    (common_derivative P A a da) (common_derivative P B b db) N hn v]
  change pull P a v - pull P b v = _
  rw [eval_pull, eval_pull, eval_pull, ← Finset.sum_sub_distrib]
  rfl

theorem invisible (ca : ∀ i, LapseInverse.Covariant (A i)) (ra : ∀ i, Response (A i) (J i)) :
    LapseInverse.Covariant (fun n v => combine P A n v + pull P a v) ∧
    Response (fun n v => combine P A n v + pull P a v) (combine P J) :=
  add_form _ _ _ (common_covariance P A ca) (common_response P A J ra)

theorem cancellation :
    (∀ v, ∑ i, a i (P i v) = 0) ↔ pull P a = 0 := by
  simp only [← eval_pull]
  exact ⟨fun h => ContinuousLinearMap.ext h, fun h v => by rw [h]; rfl⟩

/-- Independent control rules out hidden cancellation. -/
theorem separate (independent : ∀ i w, ∃ v, P i v = w ∧ ∀ j, j ≠ i → P j v = 0)
    (h : pull P a = 0) : ∀ i, a i = 0 := by
  intro i
  ext w
  obtain ⟨v, e, others⟩ := independent i w
  have hh := (cancellation P a).mpr h v
  rw [Fintype.sum_eq_single i (fun j hj => by rw [others j hj, map_zero]), e] at hh
  exact hh

end Common

/-- Integrate along the actual affine chord, not a left-endpoint sample. -/
def edge (F : X → X → ℝ) (x y : X) :=
  ∫ t in (0 : ℝ)..1, F (x + t • (y - x)) (y - x)

section Polygon
variable (P : ∀ i, X →L[ℝ] E i) (b : ∀ i, E i → E i →L[ℝ] ℝ)

def joint (x v : X) := pull P (fun i => b i (P i x)) v

theorem edge_sum (hb : ∀ i, Continuous (b i)) (x y : X) :
    edge (joint P b) x y =
      ∑ i, edge (fun z u => b i z u) (P i x) (P i y) := by
  unfold edge joint
  simp only [eval_pull]
  have move (i : ι) (t : ℝ) : P i (x + t • (y - x)) = P i x + t • (P i y - P i x) := by
    rw [map_add, map_smul, map_sub]
  simp only [move, show ∀ i, P i (y - x) = P i y - P i x from fun i => map_sub (P i) y x]
  apply intervalIntegral.integral_finsetSum
  intro i _
  exact ((hb i |>.comp (continuous_const.add
    (continuous_id.smul continuous_const))).clm_apply continuous_const).intervalIntegrable _ _

theorem polygon_sum (hb : ∀ i, Continuous (b i)) (x : X) (p : List X) :
    sumCost (edge (joint P b)) x p =
      ∑ i, sumCost (edge (fun z u => b i z u)) (P i x) (p.map (P i)) := by
  induction p generalizing x with
  | nil => simp [sumCost]
  | cons y ys ih =>
    simp only [List.map_cons, sumCost, edge_sum P b hb, ih, Finset.sum_add_distrib]

end Polygon

/-- On a space with all directed edges available and real additive readings,
zero periods characterize endpoint differences. -/
theorem periods_iff {S : Type*} (o : S) (L : S → S → ℝ) :
    (∀ x p, finish x p = x → sumCost L x p = 0) ↔
      ∃ φ : S → ℝ, ∀ x y, L x y = φ y - φ x := by
  constructor
  · intro h
    refine ⟨L o, fun x y => ?_⟩
    have h₃ := h o [x, y, o] rfl
    have h₂ := h o [y, o] rfl
    simp only [sumCost, add_zero] at h₃ h₂
    linarith
  · rintro ⟨φ, h⟩ x p hp
    have telescoping : ∀ a q, sumCost L a q = φ (finish a q) - φ a := by
      intro a q
      induction q generalizing a with
      | nil => simp [sumCost, finish]
      | cons y ys ih => simp only [sumCost, finish, ih, h]; ring
    rw [telescoping, hp, sub_self]

theorem projected_periods (P : ∀ i, X →L[ℝ] E i) (b : ∀ i, E i → E i →L[ℝ] ℝ)
    (hb : ∀ i, Continuous (b i)) :
    (∀ x p, finish x p = x →
      ∑ i, sumCost (edge (fun z u => b i z u)) (P i x) (p.map (P i)) = 0) ↔
      ∃ φ : X → ℝ, ∀ x y, edge (joint P b) x y = φ y - φ x := by
  simp only [← polygon_sum P b hb]
  exact periods_iff 0 _

/-! One shared plane for two existing families. The second spinor coordinate
and its velocity can be any real numbers. This restriction is a choice. -/

abbrev Plane := ℝ × ℝ

def spin (x : Plane) (r : ℝ) :=
  Qubit.ket ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) (r : ℂ)

theorem spin_kinetic (x v : Plane) (r u : ℝ) :
    HilbertMatter.kinetic (spin x r) (spin v u) = x.2*v.1 - x.1*v.2 := by
  simp [HilbertMatter.kinetic, Qubit.inner_pair, spin, Qubit.ket_zero, Qubit.ket_one]
  ring

def omega (B h : ℝ) (x v : Plane) := B*x.1*v.2 + h*(x.2*v.1 - x.1*v.2)

def paired (B h U N : ℝ) (x v : Plane) (r u : ℝ) :=
  MagneticPair.L B x.1 N v +
  SectorSelection.quantumFamily (spin x r) U h N (spin v u)

theorem paired_difference (B h U N : ℝ) (x v : Plane) (r u : ℝ) :
    paired B h U N x v r u - paired 0 0 U N x v r u = omega B h x v := by
  unfold paired SectorSelection.quantumFamily MagneticPair.L omega
  rw [spin_kinetic]
  ring

theorem affine_integral (d c : ℝ) :
    (∫ t in (0 : ℝ)..1, d + t*c) = d + c/2 := by
  have hc : Continuous (fun t : ℝ => t*c) := by fun_prop
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

theorem chord (B h : ℝ) (x y : Plane) :
    edge (omega B h) x y = h*(y.1*y.2 - x.1*x.2) + (B-2*h)*(x.1+y.1)*(y.2-x.2)/2 := by
  unfold edge
  calc
    _ = ∫ t in (0 : ℝ)..1,
      omega B h x (y-x) + t*(B*(y.1-x.1)*(y.2-x.2)) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp [omega]
        ring
    _ = _ := by rw [affine_integral]; simp [omega]; ring

def square (s : ℝ) : List Plane := [(s,0), (s,s), (0,s), (0,0)]

theorem square_period (B h s : ℝ) :
    sumCost (edge (omega B h)) (0,0) (square s) = (B-2*h)*s^2 := by
  simp [sumCost, square, chord]
  ring

theorem boundary_iff (B h : ℝ) :
    (∃ φ : Plane → ℝ, ∀ x y, edge (omega B h) x y = φ y - φ x) ↔ B = 2*h := by
  constructor
  · intro H
    have result := (periods_iff (0,0) (edge (omega B h))).mpr H (0,0) (square 1) rfl
    rw [square_period, one_pow, mul_one] at result
    exact sub_eq_zero.mp result
  · intro e
    refine ⟨fun x => h*(x.1*x.2), fun x y => ?_⟩
    rw [chord, e]
    ring

def velocityForm (B h : ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  (h*x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  ((B-h)*x.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem velocity_eval (B h : ℝ) (x v : Plane) :
    velocityForm B h x v = omega B h x v := by
  simp [velocityForm, omega]
  ring

def planeT (v : Plane) := (v.1^2 + v.2^2)/2

/-- All scales and couplings here have the same lapse response. -/
theorem paired_response (B h U : ℝ) (x : Plane) (r u : ℝ) :
    LapseInverse.Covariant (fun N v => paired B h U N x v r u) ∧
    Response (fun N v => paired B h U N x v r u) (reading planeT (1+U)) := by
  have e : (fun N v => paired B h U N x v r u) =
      (fun N v => evenPart planeT (1+U) N v + velocityForm B h x v) := by
    funext N v
    unfold paired evenPart planeT MagneticPair.L SectorSelection.quantumFamily
    rw [spin_kinetic, velocity_eval, div_mul_eq_div_div]
    unfold omega
    ring
  rw [e]
  apply add_form
  · apply canonical_covariant
    intro c v
    simp [planeT]
    ring
  · exact canonical_response _ _

/-- Independent phase calibration separates the two coefficients.
The phase probe uses the normalized sector, outside the imposed shared
plane restriction in general. -/
def phaseProbe (w : Qubit.E) (U h : ℝ) :=
  SectorSelection.quantumFamily w U h 1 (Complex.I • w) -
  SectorSelection.quantumFamily w U h 1 0

theorem identify (w : Qubit.E) (hw : ‖w‖ = 1) (U B h B' h' s : ℝ) (hs : s ≠ 0) :
    (sumCost (edge (omega B h)) (0,0) (square s) =
      sumCost (edge (omega B' h')) (0,0) (square s) ∧
      phaseProbe w U h = phaseProbe w U h') ↔ B = B' ∧ h = h' := by
  unfold phaseProbe
  rw [square_period, square_period, SectorSelection.phase_read w hw,
    SectorSelection.phase_read w hw, mul_left_inj' (pow_ne_zero 2 hs), neg_inj]
  constructor
  · rintro ⟨eq, rfl⟩
    exact ⟨sub_left_inj.mp eq, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- A single nondegenerate square detects every real period difference
within this family. It does not by itself identify the two coefficients. -/
theorem all_periods (B h B' h' : ℝ) :
    (∀ x p, finish x p = x →
     sumCost (edge (omega B h)) x p = sumCost (edge (omega B' h')) x p) ↔
    B-2*h = B'-2*h' := by
  constructor
  · intro H
    simpa only [square_period, one_pow, mul_one] using H (0,0) (square 1) rfl
  · intro e x p hp
    let φ := fun z : Plane => (h-h')*(z.1*z.2)
    have diff : edge (omega B h) = shifted (edge (omega B' h')) φ := by
      funext a b
      unfold shifted φ
      rw [chord, chord, e]
      ring
    rw [diff]
    exact loop _ _ _ _ hp

end FormComposition
