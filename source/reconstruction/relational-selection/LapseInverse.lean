import Relational
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Inverse problem at one fixed configuration. The lapse is positive.
Clock covariance, access to the off-shell response and differentiability
at zero velocity are extra hypotheses, separate from DimensionModels.Laws.
-/
noncomputable section
namespace LapseInverse
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint scaling of lapse and coordinate velocities, at fixed configuration. -/
def Covariant (A : ℝ → E → ℝ) : Prop :=
  ∀ c N : ℝ, 0 < c → 0 < N → ∀ v, A (c*N) (c • v) = c*A N v

def Response (A J : ℝ → E → ℝ) : Prop :=
  ∀ (N : ℝ), 0 < N → ∀ v, HasDerivAt (fun n => A n v) (-J N v) N

/-- Homogeneity alone permits a cone. Regularity at rest removes the cusp. -/
theorem linear_of_regular (f : E → ℝ) (b : E →L[ℝ] ℝ)
    (df : HasFDerivAt f b 0)
    (scale : ∀ t : ℝ, 0 < t → ∀ v, f (t • v) = t * f v) (v : E) :
    f v = b v := by
  have h0 := scale 2 (by norm_num) 0
  rw [smul_zero] at h0
  have zero : f 0 = 0 := by linarith
  have ray : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hd : HasDerivAt (fun t : ℝ => f (t • v)) (b v) 0 :=
    df.comp_hasDerivAt_of_eq 0 ray (by simp)
  have he : HasDerivWithinAt (fun t : ℝ => f (t • v)) (f v) (Ici 0) 0 := by
    have d : HasDerivAt (fun t : ℝ => t * f v) (f v) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).mul_const (f v)
    refine d.hasDerivWithinAt.congr ?_ (by simp [zero])
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with h|h
    · simp [← h,zero]
    exact scale t h v
  exact (he.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))

/-- The complete ambiguity for ANY shared lapse response.
    The covector can still depend on the configuration. -/
theorem ambiguity (A B J : ℝ → E → ℝ) (a b : E →L[ℝ] ℝ)
    (ca : Covariant A) (cb : Covariant B)
    (ra : Response A J) (rb : Response B J)
    (da : HasFDerivAt (A 1) a 0) (db : HasFDerivAt (B 1) b 0)
    (N : ℝ) (hn : 0 < N) (v : E) :
    A N v - B N v = (a-b) v := by
  have const : ∀ n : ℝ, 0 < n → ∀ w, A n w - B n w = A 1 w - B 1 w := by
    intro n h w
    have d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s => A s w - B s w) 0 t := by
      intro t ht
      simpa using (ra t ht w).fun_sub (rb t ht w)
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (𝕜 := ℝ) 0).isPreconnected
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (d t ht).deriv) h (show (0:ℝ) < 1 from one_pos)
  rw [const N hn]
  refine linear_of_regular (fun w => A 1 w - B 1 w) (a-b) (da.sub db) ?_ v
  intro t ht w
  rw [← const (t*1) (mul_pos ht one_pos), ca t 1 ht one_pos, cb t 1 ht one_pos, mul_sub]

/-- Every part of the ambiguity really survives both tests. -/
theorem add_form (A J : ℝ → E → ℝ) (b : E →L[ℝ] ℝ)
    (ca : Covariant A) (ra : Response A J) :
    Covariant (fun n v => A n v + b v) ∧ Response (fun n v => A n v + b v) J := by
  constructor
  · intro c n hc hn v
    dsimp only
    rw [ca c n hc hn, map_smul, smul_eq_mul, mul_add]
  · exact fun n hn v => (ra n hn v).add_const (b v)

def evenPart (T : E → ℝ) (V N : ℝ) (v : E) := T v / N - N*V
def reading (T : E → ℝ) (V N : ℝ) (v : E) := T v / N^2 + V

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem canonical_response (T : E → ℝ) (V : ℝ) :
    Response (evenPart T V) (reading T V) := by
  intro n hn v
  have d := ((hasDerivAt_const n (T v)).fun_div (hasDerivAt_id' n) hn.ne').fun_sub
    ((hasDerivAt_id' n).mul_const V)
  convert d using 1
  · rfl
  unfold reading
  ring

theorem canonical_covariant (T : E → ℝ) (V : ℝ)
    (sq : ∀ (c : ℝ) v, T (c • v) = c^2 * T v) :
    Covariant (evenPart T V) := by
  intro c n hc hn v
  unfold evenPart
  rw [sq]
  field_simp

/-- Reconstruction without assuming a polynomial ansatz for the action. -/
theorem reconstruct (A : ℝ → E → ℝ) (T : E → ℝ) (V : ℝ) (b : E →L[ℝ] ℝ)
    (sq : ∀ (c : ℝ) v, T (c • v) = c^2 * T v)
    (rest : HasFDerivAt T (0 : E →L[ℝ] ℝ) 0)
    (clock : Covariant A) (energy : Response A (reading T V))
    (db : HasFDerivAt (A 1) b 0) (N : ℝ) (hn : 0 < N) (v : E) :
    A N v = T v / N - N*V + b v := by
  have d : HasFDerivAt (evenPart T V 1) (0 : E →L[ℝ] ℝ) 0 := by
    change HasFDerivAt (fun v => T v / 1 - 1*V) (0 : E →L[ℝ] ℝ) 0
    simp only [div_one, one_mul]
    exact rest.sub_const V
  have h := ambiguity A _ _ b 0 clock (canonical_covariant T V sq)
    energy (canonical_response T V) db d N hn v
  rw [sub_zero,evenPart] at h
  linarith

/-- Only one lapse setting, but all velocities, need be measured. -/
theorem one_setting (A : ℝ → E → ℝ) (T : E → ℝ) (V : ℝ)
    (sq : ∀ (c : ℝ) v, T (c • v) = c^2 * T v)
    (clock : Covariant A)
    (data : ∀ v, HasDerivAt (fun n => A n v) (-(T v + V)) 1) :
    Response A (reading T V) := by
  intro n hn v
  let w := n⁻¹ • v
  have one : n / n = 1 := div_self hn.ne'
  have h : HasDerivAt (fun s => n * A (s/n) w) (-reading T V n v) n := by
    have d := ((data w).comp_of_eq n ((hasDerivAt_id' n).div_const n) one.symm).const_mul n
    convert d using 1
    · rfl
    unfold reading w
    rw [sq]
    field_simp
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hn] with s hs
  rw [← clock n (s/n) hn (div_pos hs hn) w, mul_div_cancel₀ _ hn.ne']
  simp [w,smul_smul,hn.ne']

/-- A reversible velocity sector with a regular rest state has no odd ambiguity. -/
theorem reversible (A : ℝ → E → ℝ) (T : E → ℝ) (V : ℝ)
    (sq : ∀ (c : ℝ) v, T (c • v) = c^2 * T v)
    (dt : DifferentiableAt ℝ T 0)
    (clock : Covariant A)
    (data : ∀ v, HasDerivAt (fun n => A n v) (-(T v + V)) 1)
    (da : DifferentiableAt ℝ (A 1) 0) (rev : ∀ v, A 1 (-v) = A 1 v)
    (N : ℝ) (hn : 0 < N) (v : E) :
    A N v = T v / N - N*V := by
  let C := evenPart T V
  have dc : DifferentiableAt ℝ (C 1) 0 := by
    change DifferentiableAt ℝ (fun w => T w / 1 - 1*V) 0
    simp only [div_one, one_mul]
    exact dt.sub_const V
  have amb := ambiguity A C _ _ _ clock (canonical_covariant T V sq)
    (one_setting A T V sq clock data) (canonical_response T V) da.hasFDerivAt dc.hasFDerivAt
  have tv : T (-v) = T v := by simpa using sq (-1) v
  have p := amb 1 one_pos v
  have m := amb 1 one_pos (-v)
  rw [map_neg,rev] at m
  have y := amb N hn v
  unfold C evenPart at p m y
  rw [tv] at m
  linarith

end LapseInverse
