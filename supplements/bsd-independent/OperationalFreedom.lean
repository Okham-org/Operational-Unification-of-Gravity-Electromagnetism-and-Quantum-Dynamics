import Modelos
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Observable information under finite sampling. The comparison class consists of
even real polynomial germs and positive quadratic forms, not arithmetic
L-functions or canonical heights. The fixed operational account admits a real
registered transfer, and both channels agree with its two endpoint readings.
-/

noncomputable section
namespace OperationalFreedom
open DimensionModels Filter Matrix
open scoped Topology Classical

/-- A fixed account, including all its fields and a nontrivial registered transfer. -/
def system := exchange ℝ

theorem registered : Laws system ∧ system.tick 0 1 ∧ system.detected 0 1 ∧
    system.observer 0 = 0 ∧ system.observer 1 = 1 ∧ system.source 0 = 2 ∧
    system.source 1 = 1 := by
  refine ⟨exchange_laws ℝ, ?_⟩
  norm_num [system, exchange, budget, allowed]

/-- Real Lagrange basis at the squared sample coordinates. -/
def weight (S : Finset ℝ) (u z : ℝ) :=
  ∏ v ∈ S.erase u, ((z - v) / (u - v))

theorem cardinal (S : Finset ℝ) {v : ℝ} (hv : v ∈ S) (u : ℝ) :
    weight S u v = if u = v then 1 else 0 := by
  unfold weight
  split_ifs with h
  · subst u
    exact Finset.prod_eq_one (fun w hw =>
      div_self (sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm))
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,hv⟩) (by simp)

def adjust (S : Finset ℝ) (m : ℕ) (k z : ℝ) :=
  k + z * ∑ u ∈ S, ((u / u^(m+1) - k) / u) * weight S u z

theorem interpolates (S : Finset ℝ) (m : ℕ) (k : ℝ) {z : ℝ}
    (hz : z ∈ S) (hn : z ≠ 0) : adjust S m k z = z / z^(m+1) := by
  unfold adjust
  simp_rw [cardinal S hz]
  simp [mul_ite, hz]
  field_simp
  ring

/-- The order and leading coefficient are free even if every member of S
must return the same squared observer reading. The exponent is 2(m+1). -/
def germ (S : Finset ℝ) (m : ℕ) (k h : ℝ) :=
  (h^2)^(m+1) * adjust ((insert 1 S).image (fun x => x^2)) m k (h^2)

theorem analytic (S : Finset ℝ) (m : ℕ) (k x : ℝ) : AnalyticAt ℝ (germ S m k) x := by
  unfold germ adjust weight
  fun_prop

theorem even (S : Finset ℝ) (m : ℕ) (k h : ℝ) :
    germ S m k (-h) = germ S m k h := by simp [germ]

theorem samples (S : Finset ℝ) (m : ℕ) (k : ℝ) {h : ℝ}
    (hh : h ∈ insert 0 (insert 1 S)) : germ S m k h = (system.observer h)^2 := by
  have sq : (system.observer h)^2 = h^2 := by simp [system, exchange, Real.norm_eq_abs]
  rw [sq]
  by_cases h0 : h = 0
  · simp [germ, h0]
  have hi : h ∈ insert 1 S := (Finset.mem_insert.mp hh).resolve_left h0
  have hv := Finset.mem_image_of_mem (fun x : ℝ => x^2) hi
  unfold germ
  rw [interpolates _ _ _ hv (pow_ne_zero _ h0), mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ h0))]

theorem leading (S : Finset ℝ) (m : ℕ) (k : ℝ) :
    Tendsto (fun h => germ S m k h / h^(2*(m+1))) (𝓝[≠] (0 : ℝ)) (𝓝 k) := by
  let T := (insert 1 S).image (fun x => x^2)
  have hc : Continuous (fun h : ℝ => adjust T m k (h^2)) := by
    unfold adjust weight
    fun_prop
  have ht : Tendsto (fun h : ℝ => adjust T m k (h^2)) (𝓝[≠] (0 : ℝ)) (𝓝 k) := by
    simpa [adjust] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  unfold germ
  rw [pow_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hn))]

/-- The two axes have fixed unit readings, but the mixed term can vary. -/
def height (b x y : ℝ) := x^2 + 2*b*x*y + y^2

theorem positive_form {b : ℝ} (hb : b^2 < 1) (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < height b x y := by
  by_cases hy : y = 0
  · simpa [height,hy] using sq_pos_of_ne_zero (h.resolve_right (not_not.mpr hy))
  have p := mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hy)
  unfold height
  nlinarith [sq_nonneg (x + b*y)]

theorem axes (b x : ℝ) :
    height b x 0 = (system.observer x)^2 ∧ height b 0 x = (system.observer x)^2 := by
  simp [height, system, exchange, Real.norm_eq_abs]

theorem mixed (b : ℝ) :
    height b 1 1 - height b 1 0 - height b 0 1 =
    height b 1 1 - height b 0 1 - height b 1 0 ∧
    height b 1 1 - height b 1 0 - height b 0 1 = 2*b := by
  exact ⟨sub_right_comm _ _ _, by unfold height; ring⟩

def volume (b : ℝ) := (!![(1 : ℝ),b;b,1] : Matrix (Fin 2) (Fin 2) ℝ).det

theorem determinant (b : ℝ) : volume b = 1 - b^2 := by
  simp [volume, Matrix.det_fin_two, sq]

/-- A nonzero leading limit is an exact order condition for the polynomial germs. -/
def Leading (f : ℝ → ℝ) (d : ℕ) (k : ℝ) : Prop :=
  k ≠ 0 ∧ Tendsto (fun h => f h / h^d) (𝓝[≠] (0 : ℝ)) (𝓝 k)

def readings (S : Finset ℝ) (f : ℝ → ℝ) : (↥(insert 0 (insert 1 S))) → ℝ :=
  fun x => f x

theorem same_readings (S : Finset ℝ) (m n : ℕ) (k l : ℝ) :
    readings S (germ S m k) = readings S (germ S n l) := by
  funext x
  exact (samples S m k x.property).trans (samples S n l x.property).symm

/-- Fix *the entire* positive quadratic form. The account and every real
sample are the same in these two extensions, even at the same order two.
Only one leading coefficient agrees with the determinant. -/
theorem ambiguity (S : Finset ℝ) {b : ℝ} (hb : b^2 < 1) :
    Laws system ∧ system.tick 0 1 ∧
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < height b x y) ∧
    ∃ f g : ℝ → ℝ, Function.Even f ∧ Function.Even g ∧
      (∀ x, AnalyticAt ℝ f x) ∧ (∀ x, AnalyticAt ℝ g x) ∧
      readings S f = readings S g ∧
      Leading f 2 (volume b) ∧ Leading g 2 (2 * volume b) ∧
      2 * volume b ≠ volume b := by
  have p : 0 < volume b := by rw [determinant]; exact sub_pos.mpr hb
  exact ⟨registered.1, registered.2.1, positive_form hb,
    germ S 0 (volume b), germ S 0 (2 * volume b), even S _ _, even S _ _,
    analytic S _ _, analytic S _ _, same_readings S _ _ _ _, ⟨p.ne', leading S 0 _⟩,
    ⟨(mul_pos (by norm_num) p).ne', leading S 0 _⟩, by linarith⟩

/-- Even order two and even order four cannot be distinguished on the record. -/
theorem order_ambiguity (S : Finset ℝ) :
    ∃ f g : ℝ → ℝ, Function.Even f ∧ Function.Even g ∧
      (∀ x, AnalyticAt ℝ f x) ∧ (∀ x, AnalyticAt ℝ g x) ∧
      readings S f = readings S g ∧ Leading f 2 1 ∧ Leading g 4 1 := by
  exact ⟨germ S 0 1, germ S 1 1, even S _ _, even S _ _,
    analytic S _ _, analytic S _ _, same_readings S _ _ _ _,
    ⟨one_ne_zero, leading S 0 1⟩, ⟨one_ne_zero, leading S 1 1⟩⟩

/-- Conversely even the entire analytic germ plus *all* axial readings
are compatible with two positive forms of different determinants. -/
theorem volume_ambiguity :
    (∀ b ∈ ({(0 : ℝ), 1/2} : Set ℝ), ∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < height b x y) ∧
    (∀ x, height 0 x 0 = height (1/2) x 0 ∧ height 0 0 x = height (1/2) 0 x) ∧
    volume 0 = 1 ∧ volume (1/2) = 3/4 := by
  refine ⟨?_, fun x => ⟨(axes 0 x).1.trans (axes _ x).1.symm,
    (axes 0 x).2.trans (axes _ x).2.symm⟩, ?_⟩
  · intro b hb
    apply positive_form
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl <;> norm_num
  · norm_num [determinant]

end OperationalFreedom
