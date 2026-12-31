import SixLaws
import DriveMap
import WeightTest

noncomputable section
namespace SixBridge
open SixPaths SixLaws DriveMap RelationalOptics

def table (T : Six) : Table
  | .a => fun j => if j then T.t12 else T.t13
  | .b => fun j => if j then T.t23 else T.t21
  | .c => fun j => if j then T.t31 else T.t32

theorem records_of_constraints {E : Triple} (hE : ∀ i, 0 < E i)
    {T : Six} (h : T.constraints) : ∃ ledger, Records E (table T) ledger := by
  apply (exact_region hE _).mpr
  obtain ⟨i,j,k,_⟩ := h
  intro l
  cases l
  · exact ⟨i.left,i.right,i.total⟩
  · exact ⟨j.right,j.left, by simpa [total,table,add_comm] using j.total⟩
  · exact ⟨k.left,k.right,k.total⟩

/-- All six conditional predictions belong to a single operational model. -/
theorem composed {E : Triple} (hE : ∀ i, 0 < E i)
    {a b k e f d c A B U V F G L m r s h : ℝ}
    (h₁ : Budget e d) (h₂ : Budget f c) (hab : Budget a b)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    let T := prepare a b k e f d c A B U V F G L m r s h
    T.constraints ∧ ∃ ledger, Records E (table T) ledger := by
  have hn (a b : ℝ) (hb : 0 ≤ b) (x : ℝ) : 0 ≤ det a b x :=
    mul_nonneg hb (sq_nonneg _)
  have hc : (prepare a b k e f d c A B U V F G L m r s h).constraints :=
    allLaunches h₁ h₂ hab hk hk' (hn A U hu _) (hn A U hu _) (hn A U hu _)
      (hn B V hv _) (hn B V hv _) (hn B V hv _)
  exact ⟨hc, records_of_constraints hE hc⟩

def attenuate (x y z : ℝ) (T : Six) : Six :=
  ⟨x*T.t12,x*T.t21,z*T.t23,z*T.t32,y*T.t31,y*T.t13⟩

/-- Hold all pumps and detunings fixed, attenuate the three reciprocal
probe links. This asserts a freedom in the reduced model, not an
independent change at the two wavelengths of a fixed fabricated chip. -/
theorem factor (a b k e f d c A B U V F G L m r s h x y z : ℝ) :
    prepare (x*a) (y*b) (z*k) e f d c A B U V F G L m r s h =
    attenuate x y z (prepare a b k e f d c A B U V F G L m r s h) := by
  simp only [prepare,forward,attenuate,mul_assoc]

theorem same_ratios (T : Six) {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    let R := attenuate x y z T
    R.t12/R.t21 = T.t12/T.t21 ∧ R.t23/R.t32 = T.t23/T.t32 ∧ R.t31/R.t13 = T.t31/T.t13 := by
  exact ⟨mul_div_mul_left _ _ hx,mul_div_mul_left _ _ hz,mul_div_mul_left _ _ hy⟩

theorem admissible {x y z a b k : ℝ} (hab : Budget a b)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Budget (x*a) (y*b) ∧ 0 ≤ z*k ∧ z*k ≤ 1 :=
  ⟨⟨mul_nonneg hx hab.left,mul_nonneg hy hab.right,
    (add_le_add (mul_le_of_le_one_left hab.left hx') (mul_le_of_le_one_left hab.right hy')).trans
      hab.total⟩,mul_nonneg hz hk,(mul_le_of_le_one_left hk hz').trans hk'⟩

/-- A joint restriction, including heating of the weaker preparation.
No measured contrast is an input. -/
theorem absolute_bound {a b k e f d c A B U V F G L m r s h : ℝ}
    (hf : 0 ≤ f) (hf' : f < 1) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hG : 0 < G) (hm : 0 < m) (hm' : m ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ m) :
    let T := prepare a b k e f d c A B U V F G L m r s h
    243*T.t31^3 ≤ 64*T.t13 := by
  obtain ⟨hy,wy⟩ := heat_spec hB (mul_pos hm hG).le
  obtain ⟨hx,wx⟩ := heat_spec hB hG.le
  have hyx : drive B (heat B (m*G)) = m*drive B (heat B G) := by rw [wy,wx]
  have hw := WeightTest.split_floor hB hV hm (by linarith) hx hy hyx
  exact ForwardLimits.no_scale hf hf' (mul_nonneg hV (sq_nonneg _)) hm hm' hw hb hb'

/-- More than individual row sums is required. This is a constructed
logical witness and does not model any numerical device data. -/
theorem stronger_than_rows :
    let W := (⟨2/5,2/5,2/5,2/5,2/5,2/5⟩ : Six)
    Passive (table W) ∧ ¬W.constraints := by
  constructor
  · intro j; cases j <;> norm_num [table,total]
  · intro hc
    have h := hc.2.2.2.2.2
    norm_num at h
end SixBridge
