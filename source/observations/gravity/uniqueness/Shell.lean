import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
For a radial scalar U, take as a physical INPUT the uniform shell mean in
three Euclidean spatial dimensions. For a shell of radius h observed at r,
0 < h < r-R, the distance t has weight t/(2*r*h) on [r-h,r+h].
Set a=r-h and b=r+h. Equality with the centred point response U r becomes
exact midpoint quadrature for F(t)=t*U(t). We start at this reduced integral
law. Neither the weight nor scalar superposition follows from bookkeeping.

No source-free differential equation, similarity law or derivative of U
is used. The result concerns the chosen scalar, not the whole metric.
-/

noncomputable section
namespace Shell
open Set Filter Topology MeasureTheory

def Midpoint (R : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, R < a → a < b →
    IntervalIntegrable F volume a b ∧
    (∫ t in a..b, F t) = (b-a)*F ((a+b)/2)

def Exterior (R : ℝ) (U : ℝ → ℝ) : Prop := Midpoint R (fun t => t * U t)

variable {R : ℝ} {F U : ℝ → ℝ}

/-- One splitting into two adjacent intervals forces collinearity. -/
theorem split (m : Midpoint R F) (x z d : ℝ) (hx : R < x-d) (hz : x < z) (hd : 0 < d) :
    d * F x = d * F z + (x-z) * (F (z+d) - F z) := by
  obtain ⟨il, el⟩ := m (x-d) (x+d) hx (by linarith)
  obtain ⟨ir, er⟩ := m (x+d) (2*z+d-x) (by linarith) (by linarith)
  have both := intervalIntegral.integral_add_adjacent_intervals il ir
  rw [el, er, (m (x-d) (2*z+d-x) hx (by linarith)).2,
    show (x-d+(x+d))/2 = x by ring,
    show (x+d+(2*z+d-x))/2 = z+d by ring,
    show (x-d+(2*z+d-x))/2 = z by ring] at both
  linear_combination both / 2

/-- Two fixed sample radii suffice. No continuity is assumed. -/
theorem affine (m : Midpoint R F) :
    ∃ A B : ℝ, ∀ x : ℝ, R < x → F x = A*x + B := by
  let A := F (R+2) - F (R+1)
  refine ⟨A, F (R+1) - A*(R+1), ?_⟩
  intro x hx
  let z := x + 3
  let d := min (x-R) 1 / 2
  have hd : 0 < d := by
    exact half_pos (lt_min (by linarith) (by norm_num))
  have d1 : d ≤ (x-R)/2 := by unfold d; gcongr; exact min_le_left _ _
  have d2 : d ≤ 1/2 := by unfold d; gcongr; exact min_le_right _ _
  have u := split m x z d (by linarith) (by unfold z; linarith) hd
  have v := split m (R+1) z d (by linarith) (by unfold z; linarith) hd
  have w := split m (R+2) z d (by linarith) (by unfold z; linarith) hd
  apply mul_left_cancel₀ hd.ne'
  unfold A
  linear_combination u + (x-R-2)*v - (x-R-1)*w

theorem affine_midpoint {A B : ℝ} (h : ∀ x : ℝ, R < x → F x = A*x + B) :
    Midpoint R F := by
  intro a b ha hab
  have eq : EqOn F (fun x => A*x+B) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact fun x hx => h x (ha.trans_le hx.1)
  have ic : IntervalIntegrable (fun x : ℝ => A*x) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => A*x)).intervalIntegrable _ _
  have ib : IntervalIntegrable (fun _ : ℝ => B) volume a b := intervalIntegrable_const
  constructor
  · rw [intervalIntegrable_congr_uIoo (eq.mono uIoo_subset_uIcc_self)]
    exact ic.add ib
  · rw [intervalIntegral.integral_congr eq, h _ (by linarith),
      intervalIntegral.integral_add ic ib, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Classification on the open exterior ray, allowing an interior cut-off. -/
theorem classification (hR : 0 ≤ R) :
    Exterior R U ↔ ∃ A B : ℝ, ∀ r : ℝ, R < r → U r = A + B/r := by
  constructor
  · intro h
    obtain ⟨A,B,e⟩ := affine h
    refine ⟨A,B,fun r hr => ?_⟩
    have rr := (hR.trans_lt hr).ne'
    have v : r * U r = A*r + B := e r hr
    field_simp
    linarith
  · rintro ⟨A,B,e⟩
    apply affine_midpoint (A := A) (B := B)
    intro r hr
    have rr := (hR.trans_lt hr).ne'
    rw [e r hr]
    field_simp

/-- Normalization at infinity fixes only the additive constant. -/
theorem normalized (hR : 0 ≤ R) (h : Exterior R U) (L : ℝ)
    (limit : Tendsto U atTop (𝓝 L)) :
    ∃ B : ℝ, ∀ r : ℝ, R < r → U r = L + B/r := by
  obtain ⟨A,B,e⟩ := (classification hR).mp h
  have p : Tendsto (fun r : ℝ => B/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have q : Tendsto (fun r : ℝ => A + B/r) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).add p
  have eq : U =ᶠ[atTop] fun r => A + B/r := (eventually_gt_atTop R).mono e
  have la := tendsto_nhds_unique_of_eventuallyEq limit q eq
  exact ⟨B, by rw [la]; exact e⟩

/-- If both the rate and its square obey the same exact shell rule, the
rate is constant. Thus an empirical shell test can distinguish them. -/
theorem square_rigidity (hR : 0 ≤ R) (h : Exterior R U)
    (hs : Exterior R (fun x => (U x)^2)) :
    ∃ A : ℝ, ∀ x : ℝ, R < x → U x = A := by
  obtain ⟨A,B,f⟩ := (classification hR).mp h
  obtain ⟨C,D,g⟩ := (classification hR).mp hs
  have poly : ∀ x : ℝ, R < x →
      (A^2-C)*x^2 + (2*A*B-D)*x + B^2 = 0 := by
    intro x hx
    have e : (A+B/x)^2 = C+D/x := by rw [← f x hx]; exact g x hx
    have xp := (hR.trans_lt hx).ne'
    field_simp at e
    linear_combination e
  have p := poly (R+1) (by linarith)
  have q := poly (R+2) (by linarith)
  have s := poly (R+3) (by linarith)
  have k : A^2-C = 0 := by linear_combination (p-2*q+s)/2
  have j : 2*A*B-D = 0 := by linear_combination q-p-(2*R+3)*k
  rw [k,j] at p
  have b : B = 0 := by nlinarith
  exact ⟨A, fun x hx => by rw [f x hx,b]; simp⟩

/-- An entire family of positive exterior profiles is compatible with the
shell rule, unit limit and a strictly attractive sign. -/
theorem family {k : ℝ} (hk : 0 < k) (hR : 2*k ≤ R) :
    Exterior R (fun r => 1 - 2*k/r) ∧
    Tendsto (fun r : ℝ => 1 - 2*k/r) atTop (𝓝 1) ∧
    ∀ r : ℝ, R < r → 0 < 1 - 2*k/r ∧ 1 - 2*k/r < 1 := by
  refine ⟨(classification (by linarith : 0 ≤ R)).mpr
    ⟨1,-(2*k),fun r _ => by rw [neg_div, sub_eq_add_neg]⟩, ?_, ?_⟩
  · have t : Tendsto (fun r : ℝ => 2*k/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub t
  · intro r hr
    have p : 0 < r := by linarith
    have l : 2*k/r < 1 := (div_lt_iff₀ p).mpr (by linarith)
    exact ⟨sub_pos.mpr l, sub_lt_self _ (by positivity)⟩

/-- Equality of gradients permits a constant offset per shell. For the
quadratic potential the offset is h², independent of observer radius r. -/
theorem quadratic_average (r h : ℝ) :
    (∫ t in r-h..r+h, t * (t^2)) = 2*r*h*(r^2+h^2) := by
  simp_rw [show ∀ t : ℝ, t * t^2 = t^3 from fun t => by ring]
  rw [integral_pow]
  norm_num
  ring

/-- At fixed h a gradient measurement misses the constant offset. -/
theorem gradient_ambiguity (r h : ℝ) :
    HasDerivAt (fun x : ℝ => x^2+h^2) (2*r) r ∧
    HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
  have p : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    simpa [Pi.pow_def] using (hasDerivAt_id' r).pow 2
  exact ⟨p.add_const _,p⟩

/-- For simultaneous readings a,b,c at r,2r,3r the shell scalar has zero
contrast. A common multiplicative normalization cancels. -/
def contrast (a b c : ℝ) : ℝ := a - 4*b + 3*c

theorem three_radii (hR : 0 ≤ R) (h : Exterior R U)
    {r : ℝ} (hr : R < r) (s : ℝ) :
    contrast (s*U r) (s*U (2*r)) (s*U (3*r)) = 0 := by
  obtain ⟨A,B,e⟩ := (classification hR).mp h
  have rp := hR.trans_lt hr
  unfold contrast
  rw [e r hr, e (2*r) (by linarith), e (3*r) (by linarith)]
  field_simp
  ring

/-- A rate and its square cannot both pass an exact test unless the
endpoint readings agree. The discrepancy is second order in the contrast. -/
theorem contrast_identity (a b c : ℝ) :
    4*contrast (a^2) (b^2) (c^2) - (a+4*b+3*c)*contrast a b c =
      3*(a-c)^2 := by
  unfold contrast
  ring

/-- Two proposed tolerances can be simultaneously met only below this bound. -/
theorem contrast_bound {a b c e q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u : |contrast a b c| ≤ e) (v : |contrast (a^2) (b^2) (c^2)| ≤ q) :
    3*(a-c)^2 ≤ 4*q + (a+4*b+3*c)*e := by
  have p := mul_le_mul_of_nonneg_left (abs_le.mp u).1 (by positivity : 0 ≤ a+4*b+3*c)
  linarith only [p, (abs_le.mp v).2, contrast_identity a b c]

/-- Propagate an absolute error d per reading to the contrast. -/
theorem reading_error {a b c x y z d : ℝ}
    (ea : |a-x| ≤ d) (eb : |b-y| ≤ d) (ec : |c-z| ≤ d) (law : contrast x y z = 0) :
    |contrast a b c| ≤ 8*d := by
  rw [abs_le] at ea eb ec ⊢
  unfold contrast at *
  constructor <;> linarith

theorem square_error {a x d M : ℝ}
    (ha : |a| ≤ M) (err : |a-x| ≤ d) : |a^2-x^2| ≤ d*(2*M+d) := by
  rw [sq_sub_sq, abs_mul, mul_comm |a + x|]
  apply mul_le_mul err _ (abs_nonneg _) ((abs_nonneg _).trans err)
  rw [abs_le] at ha err ⊢
  constructor <;> linarith

/-- The two hypotheses may fit different true triples, both within d
of the same measured triple. If the bound fails, both fits cannot exist.
M is any upper bound on the nonnegative measured rates. Radii are exact. -/
theorem noisy_discrimination {a b c x y z u v w M d : ℝ}
    (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) (hc : c ∈ Icc 0 M)
    (ea : |a-x| ≤ d) (eb : |b-y| ≤ d) (ec : |c-z| ≤ d) (law : contrast x y z = 0)
    (pa : |a-u| ≤ d) (pb : |b-v| ≤ d) (pc : |c-w| ≤ d)
    (squared : contrast (u^2) (v^2) (w^2) = 0) :
    3*(a-c)^2 ≤ 128*M*d + 32*d^2 := by
  have first := reading_error ea eb ec law
  have second := reading_error
    (square_error (by rw [abs_of_nonneg ha.1]; exact ha.2 : |a| ≤ M) pa)
    (square_error (by rw [abs_of_nonneg hb.1]; exact hb.2 : |b| ≤ M) pb)
    (square_error (by rw [abs_of_nonneg hc.1]; exact hc.2 : |c| ≤ M) pc) squared
  have upper : a+4*b+3*c ≤ 8*M := by linarith [ha.2,hb.2,hc.2]
  have hd : 0 ≤ d := (abs_nonneg _).trans ea
  linarith only [contrast_bound ha.1 hb.1 hc.1 first second,
    mul_le_mul_of_nonneg_right upper hd]

#print axioms split
#print axioms affine
#print axioms affine_midpoint
#print axioms classification
#print axioms normalized
#print axioms square_rigidity
#print axioms family
#print axioms quadratic_average
#print axioms gradient_ambiguity
#print axioms three_radii
#print axioms contrast_identity
#print axioms contrast_bound
#print axioms reading_error
#print axioms square_error
#print axioms noisy_discrimination
end Shell
