import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Conditional symmetries and a field / spin / Ricci contrast.
The input equations follow the conventions of draft 0.14, 17.15–21.
The commutator uses the associative product, not the group commutator.
-/
noncomputable section
namespace AnchorSymmetry

section RingMotion
variable {A : Type*} [Ring A]

def comm (x y : A) : A := x*y-y*x

theorem jacobi (a b c : A) :
    comm a (comm b c) + comm b (comm c a) + comm c (comm a b) = 0 := by
  unfold comm
  noncomm_ring

theorem leibniz (H a b : A) :
    comm H (comm a b) = comm (comm H a) b + comm a (comm H b) := by
  unfold comm
  noncomm_ring

-- A common inner evolution annihilates the bracket of any two invariants.
theorem closed (H a b : A) (ha : comm H a = 0) (hb : comm H b = 0) :
    comm H (comm a b) = 0 := by
  rw [leibniz H a b, ha, hb]
  simp [comm]

-- Two evolutions with the same action on every probe differ by a central term.
theorem central_iff (H K : A) :
    (∀ a, comm H a = comm K a) ↔ ∀ a, (H-K)*a = a*(H-K) := by
  constructor
  · intro h a
    have e := h a
    unfold comm at e
    rw [sub_mul,mul_sub]
    calc
      H*a-K*a = (H*a-a*H)-(K*a-a*K)+(a*H-a*K) := by abel
      _ = a*H-a*K := by rw [e,sub_self,zero_add]
  · intro h a
    have e := h a
    rw [sub_mul,mul_sub] at e
    unfold comm
    calc
      H*a-a*H = (H*a-K*a)-(a*H-a*K)+(K*a-a*K) := by abel
      _ = K*a-a*K := by rw [e,sub_self,zero_add]

theorem scalar_freedom (H : A) : ∀ a, comm (H+1) a = comm H a := by
  intro a
  unfold comm
  noncomm_ring

-- A reference H needs to agree with local generators only on generators Q_i
-- of the observable algebra. Jacobi propagates agreement to all bracket words.
inductive Words {ι : Type*} (Q : ι → A) : A → Prop where
  | probe (i : ι) : Words Q (Q i)
  | bracket {a b : A} : Words Q a → Words Q b → Words Q (comm a b)

theorem propagate {ι : Type*} (Q : ι → A) (H K : A)
    (test : ∀ i, comm H (Q i) = comm K (Q i)) (w : A) (hw : Words Q w) :
    comm H w = comm K w := by
  induction hw with
  | probe i => exact test i
  | bracket _ _ ha hb => rw [leibniz,leibniz K,ha,hb]

-- Each probe can come with its own local law. To infer conservation of
-- every nested bracket, agreement with one anchor on the matching probe suffices.
theorem anchor_closure {ι : Type*} (Q K : ι → A) (H : A)
    (test : ∀ i, comm H (Q i) = comm (K i) (Q i)) :
    (∀ i, comm (K i) (Q i) = 0) ↔ ∀ w, Words Q w → comm H w = 0 := by
  constructor
  · intro h w hw
    induction hw with
    | probe i => exact (test i).trans (h i)
    | bracket _ _ ha hb => exact closed H _ _ ha hb
  · intro h i
    rw [← test i]
    exact h _ (.probe i)

-- Every exact comparison remains insensitive to at least one absolute offset.
theorem distinct_shift [Nontrivial A] (H : A) :
    H+1 ≠ H ∧ ∀ a, comm (H+1) a = comm H a := by
  exact ⟨by simp,scalar_freedom H⟩

end RingMotion

-- Same rotation of the two transverse vectors, with arbitrary orientation-preserving angle.
def energy (k M g x y p q u v z : ℝ) :=
  (p^2 + q^2 + k*(x^2 + y^2))/2 + M*z + g*(x*u + y*v)

theorem rotation (c s k M g x y p q u v z : ℝ) (unit : c^2+s^2=1) :
    energy k M g (c*x-s*y) (s*x+c*y) (c*p-s*q) (s*p+c*q)
       (c*u-s*v) (s*u+c*v) z = energy k M g x y p q u v z := by
  unfold energy
  linear_combination ((p^2+q^2+k*(x^2+y^2))/2+g*(x*u+y*v)) * unit

-- Derive the Noether coefficient before assuming any equations of motion.
-- The variables a+ib and c+id are the spinor amplitudes and A,B,C,D
-- their conformal derivatives. h and j are θ and θ' at the event.
def lag (k M g x y p q a b c d A B C D : ℝ) :=
  (1/2:ℝ)*(p*p+q*q-k*(x*x+y*y)) + (b*A-a*B+d*C-c*D)
    - M*(a*a+b*b-c*c-d*d) - g*(x*(2*(a*c+b*d))+y*(2*(a*d-b*c)))

def shift (x dx ε : ℝ) := x + ε*dx

theorem shift_deriv (x dx : ℝ) : HasDerivAt (shift x dx) dx 0 := by
  exact (((hasDerivAt_id' (0:ℝ)).mul_const dx).const_add x).congr_deriv (by ring)

def disturbed (k M g x y p q a b c d A B C D h j ε : ℝ) :=
  lag k M g
    (shift x (-h*y) ε) (shift y (h*x) ε)
    (shift p (-h*q-j*y) ε) (shift q (h*p+j*x) ε)
    (shift a (h*b/2) ε) (shift b (-h*a/2) ε)
    (shift c (-h*d/2) ε) (shift d (h*c/2) ε)
    (shift A ((h*B+j*b)/2) ε) (shift B ((-h*A-j*a)/2) ε)
    (shift C ((-h*D-j*d)/2) ε) (shift D ((h*C+j*c)/2) ε)

-- The undifferentiated angle cancels. Its derivative multiplies the charge.
theorem first_variation (k M g x y p q a b c d A B C D h j : ℝ) :
    HasDerivAt (disturbed k M g x y p q a b c d A B C D h j)
      (j * (x*q-y*p + (1/2:ℝ)*(a*a+b*b-c*c-d*d))) 0 := by
  have hx := shift_deriv x (-h*y)
  have hy := shift_deriv y (h*x)
  have hp := shift_deriv p (-h*q-j*y)
  have hq := shift_deriv q (h*p+j*x)
  have ha := shift_deriv a (h*b/2)
  have hb := shift_deriv b (-h*a/2)
  have hc := shift_deriv c (-h*d/2)
  have hd := shift_deriv d (h*c/2)
  have dA := shift_deriv A ((h*B+j*b)/2)
  have dB := shift_deriv B ((-h*A-j*a)/2)
  have dC := shift_deriv C ((-h*D-j*d)/2)
  have dD := shift_deriv D ((h*C+j*c)/2)
  have field := (((hp.mul hp).add (hq.mul hq)).sub
    (((hx.mul hx).add (hy.mul hy)).const_mul k)).const_mul (1/2:ℝ)
  have spin := (((hb.mul dA).sub (ha.mul dB)).add (hd.mul dC)).sub (hc.mul dD)
  have mass := ((((ha.mul ha).add (hb.mul hb)).sub (hc.mul hc)).sub (hd.mul hd)).const_mul M
  have u := ((ha.mul hc).add (hb.mul hd)).const_mul 2
  have v := ((ha.mul hd).sub (hb.mul hc)).const_mul 2
  have int := ((hx.mul u).add (hy.mul v)).const_mul g
  apply (((field.add spin).sub mass).sub int).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,shift,zero_mul,add_zero]
  ring

-- A single angular Noether charge for the oscillator and Bloch spin in this convention.
structure Record where
  x : ℝ → ℝ
  y : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  z : ℝ → ℝ

def torque (f : Record) (t : ℝ) := f.x t * f.v t - f.y t * f.u t
def orbital (f : Record) (t : ℝ) := f.x t * f.q t - f.y t * f.p t
def charge (f : Record) (w t : ℝ) := orbital f t + (w/2)*f.z t

-- The two restoring coefficients and the two couplings are separate here.
structure Laws (f : Record) (a b gF gS t : ℝ) : Prop where
  dx : HasDerivAt f.x (f.p t) t
  dy : HasDerivAt f.y (f.q t) t
  dp : HasDerivAt f.p (-a*f.x t - gF*f.u t) t
  dq : HasDerivAt f.q (-b*f.y t - gF*f.v t) t
  dz : HasDerivAt f.z (2*gS*torque f t) t

variable {f : Record} {a b k gF gS g t : ℝ}

theorem exchange (h : Laws f a b gF gS t) :
    HasDerivAt (orbital f) ((a-b)*f.x t*f.y t - gF*torque f t) t := by
  apply ((h.dx.mul h.dq).sub (h.dy.mul h.dp)).congr_deriv
  unfold torque
  ring

theorem charge_rate (h : Laws f a b gF gS t) (w : ℝ) :
    HasDerivAt (charge f w) ((a-b)*f.x t*f.y t + (w*gS-gF)*torque f t) t := by
  apply ((exchange h).add (h.dz.const_mul (w/2))).congr_deriv
  ring

theorem active_iff (h : Laws f k k gF gS t) (e : torque f t ≠ 0) (w : ℝ) :
    HasDerivAt (charge f w) 0 t ↔ w*gS=gF := by
  have hd := charge_rate h w
  rw [sub_self,zero_mul,zero_mul,zero_add] at hd
  constructor
  · intro hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hd.unique hz)).resolve_right e)
  · intro eq
    rw [eq,sub_self,zero_mul] at hd
    exact hd

theorem isolated_zero (h : Laws f k k gF gS t) (e : torque f t = 0) (w : ℝ) :
    HasDerivAt (charge f w) 0 t := by
  simpa [e] using charge_rate h w

-- A single zero residual can hide both anisotropy and unequal couplings.
-- Two independent readings force both equalities in this extended model.
theorem two_probes {f₁ f₂ : Record} {s : ℝ} (w : ℝ)
    (h₁ : Laws f₁ a b gF gS s) (h₂ : Laws f₂ a b gF gS t)
    (indep : f₁.x s*f₁.y s*torque f₂ t - f₂.x t*f₂.y t*torque f₁ s ≠ 0) :
    (HasDerivAt (charge f₁ w) 0 s ∧ HasDerivAt (charge f₂ w) 0 t) ↔
      a=b ∧ w*gS=gF := by
  constructor
  · rintro ⟨e₁,e₂⟩
    have r₁ := (charge_rate h₁ w).unique e₁
    have r₂ := (charge_rate h₂ w).unique e₂
    constructor
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ indep
      linear_combination torque f₂ t * r₁ - torque f₁ s * r₂
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ indep
      linear_combination (f₁.x s * f₁.y s) * r₂ - (f₂.x t * f₂.y t) * r₁
  · rintro ⟨e₁,e₂⟩
    exact ⟨by simpa [e₁,e₂] using charge_rate h₁ w, by simpa [e₁,e₂] using charge_rate h₂ w⟩

-- The two coefficients cancel for one active reading. This is a local
-- residual, not an assertion of a complete solution of all field equations.
theorem one_probe_blind :
    ∃ a b gF gS : ℝ, a > 0 ∧ b > 0 ∧ gF > 0 ∧ gS > 0 ∧
      a ≠ b ∧ gF ≠ gS ∧ (a-b)*1*1+(gS-gF)*1=0 :=
  ⟨2,1,2,1,by norm_num⟩

-- Common k and g may vary with time. The charge remains constant on any open interval.
theorem conserved {I : Set ℝ} (hi : IsOpen I) (hc : IsPreconnected I)
    (h : ∀ t ∈ I, ∃ k g, Laws f k k g g t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    charge f 1 t = charge f 1 s := by
  have d : ∀ t ∈ I, HasDerivAt (charge f 1) 0 t := by
    intro w hw
    obtain ⟨k,g,e⟩ := h w hw
    simpa using charge_rate e 1
  exact hi.is_const_of_deriv_eq_zero hc
    (fun w hw => (d w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (d w hw).deriv) ht hs

-- r^3 times the spacetime Ricci scalar, in the twelve-sector trace convention.
def scaled (r R : ℝ → ℝ) (s : ℝ) := (r s)^3 * R s

theorem contrast {I : Set ℝ} (hi : IsOpen I) (hc : IsPreconnected I)
    (h : ∀ t ∈ I, ∃ k g, Laws f k k g g t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (r R : ℝ → ℝ) (κ m : ℝ)
    (tr : ∀ w ∈ I, scaled r R w = 12 * κ * m * f.z w) :
    scaled r R t - scaled r R s = -24 * κ * m * (orbital f t - orbital f s) := by
  have H := conserved hi hc h hs ht
  unfold charge at H
  rw [tr t ht,tr s hs]
  linear_combination 24*κ*m*H

-- Separate compatible intervals may have different offsets in L + z/2.
-- The two arrays are contrasts within intervals, not absolute levels across runs.
theorem anchor_iff {ι : Type*} (o : ι) (D U : ι → ℝ) (active : D o ≠ 0) :
    (∃ c : ℝ, ∀ i, U i = -24*c*D i) ↔ ∀ i, U i * D o = U o * D i := by
  constructor
  · rintro ⟨c,h⟩ i
    rw [h i,h o]
    ring
  · intro h
    refine ⟨-U o/(24*D o), fun i => ?_⟩
    field_simp
    linear_combination h i

theorem determine (d u c : ℝ) (hd : d ≠ 0) (h : u = -24*c*d) :
    c = -u/(24*d) := by
  rw [h]
  field_simp

theorem zero_data (c : ℝ) : (0:ℝ) = -24*c*0 := by ring

-- Absolute error on the scaled Ricci contrast only. The orbital contrast
-- is calibrated exactly here. Every nonzero contrast gives a closed interval.
def centre (d u : ℝ) : ℝ := -u / (24*d)
def radius (d e : ℝ) : ℝ := e / |24*d|

theorem band (d u e c : ℝ) (hd : d ≠ 0) :
    |u - (-24*c*d)| ≤ e ↔ |c - centre d u| ≤ radius d e := by
  have hn : 24*d ≠ 0 := mul_ne_zero (by norm_num) hd
  unfold radius
  rw [le_div_iff₀ (abs_pos.mpr hn),← abs_mul]
  have h : (c - centre d u) * (24*d) = u - (-24*c*d) := by
    unfold centre
    field_simp
    ring
  rw [h]

-- Closed bounded intervals on the real line. Works for infinite index types.
theorem common_band {ι : Type*} (o : ι) (m e : ι → ℝ) :
    (∃ c : ℝ, ∀ i, |c-m i| ≤ e i) ↔ ∀ i j, |m i - m j| ≤ e i + e j := by
  constructor
  · rintro ⟨c,h⟩ i j
    have hi := abs_le.mp (h i)
    have hj := abs_le.mp (h j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    let lows := Set.range (fun i => m i - e i)
    have bound (j : ι) : ∀ x ∈ lows, x ≤ m j + e j := by
      rintro x ⟨i,rfl⟩
      linarith [(abs_le.mp (h i j)).2]
    have b : BddAbove lows := ⟨m o + e o,bound o⟩
    have n : lows.Nonempty := ⟨_,o,rfl⟩
    refine ⟨sSup lows, fun i => abs_le.mpr ⟨?_,?_⟩⟩
    · have h₁ : m i - e i ≤ sSup lows := le_csSup b ⟨i,rfl⟩
      linarith
    · have h₂ : sSup lows ≤ m i + e i := csSup_le n (bound i)
      linarith

theorem noisy_iff {ι : Type*} (o : ι) (D U E : ι → ℝ) (hd : ∀ i, D i ≠ 0) :
    (∃ c : ℝ, ∀ i, |U i - (-24*c*D i)| ≤ E i) ↔
      ∀ i j, |centre (D i) (U i) - centre (D j) (U j)| ≤
        radius (D i) (E i) + radius (D j) (E j) := by
  rw [← common_band o (fun i => centre (D i) (U i)) (fun i => radius (D i) (E i))]
  exact exists_congr fun c => forall_congr' fun i => band _ _ _ c (hd i)

-- Two exact, distinct, positive calibrations each pass against a broad
-- reference interval. They cannot both describe the same coupling.
theorem reference_only :
    (∃ c : ℝ, |c-2| ≤ 1 ∧ |c-1| ≤ 0) ∧
    (∃ c : ℝ, |c-2| ≤ 1 ∧ |c-3| ≤ 0) ∧
    ¬ ∃ c : ℝ, |c-1| ≤ 0 ∧ |c-3| ≤ 0 := by
  refine ⟨⟨1,by norm_num⟩,⟨3,by norm_num⟩,?_⟩
  rintro ⟨c,h₁,h₂⟩
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

end AnchorSymmetry
