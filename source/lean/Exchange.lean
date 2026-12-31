import Unified
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# What relates an energy exchange to a clock comparison?

A conversion evaluates one quantity of local energy in another laboratory.
Signed values represent credits and debits. Additivity, positivity and
consistent composition of conversions are extra assumptions. They do
not impose a coupling to a clock, or determine the active source of a
field. No site coordinate, exponential profile or equation of motion is
needed for the identification results.
-/

namespace ExchangeStudy
noncomputable section
open Filter Topology

variable {S : Type*}

/-- Reversible scalar conversion, with the origin and destination in
that order. Physical losses would require a different class of models. -/
structure Conversion (S : Type*) where
  send : S → S → ℝ →+ ℝ
  positive : ∀ i j e, 0 < e → 0 < send i j e
  local_id : ∀ i e, send i i e = e
  compose : ∀ i j k e, send j k (send i j e) = send i k e

namespace Conversion

variable (C : Conversion S)

/-- Positivity bounds the additive response near zero. No continuity
or proportionality assumption on send is required. -/
theorem proportional (i j : S) (e : ℝ) :
    C.send i j e = C.send i j 1 * e := by
  apply JointStudy.slope _ _ (map_zero _)
  · intro a b x y eq
    change a-b = x-y at eq
    rw [← map_sub, ← map_sub, eq]
  · refine ⟨0, 1, C.send i j 1, one_pos, ?_⟩
    intro x hx
    rw [sub_zero] at hx
    have d := C.positive i j (1-x) (sub_pos.mpr (abs_lt.mp hx).2)
    rw [map_sub] at d
    exact (sub_pos.mp d).le

/-- The factor cancels around any loop. A selected base b fixes its
normalization. -/
theorem factor (b i j : S) (e : ℝ) :
    C.send i j e = e * (C.send i b 1 / C.send j b 1) := by
  have h := C.compose i j b e
  rw [C.proportional j b, C.proportional i b] at h
  rw [← mul_div_assoc, eq_div_iff (C.positive j b 1 one_pos).ne', mul_comm, h, mul_comm]

/-- Every positive choice of scale yields a consistent conversion. -/
def fromScale (A : S → ℝ) (p : ∀ i, 0 < A i) : Conversion S where
  send i j := {
    toFun e := e * (A i / A j)
    map_zero' := zero_mul _
    map_add' x y := add_mul x y _
  }
  positive i j _ he := mul_pos he (div_pos (p i) (p j))
  local_id i e := by
    change e * (A i / A i) = e
    rw [div_self (p i).ne', mul_one]
  compose i j k e := by
    change e * (A i / A j) * (A j / A k) = e * (A i / A k)
    rw [mul_assoc, div_mul_div_cancel₀ (p j).ne']

theorem fromScale_send (A : S → ℝ) (p : ∀ i, 0 < A i) (i j : S) (e : ℝ) :
    (fromScale A p).send i j e = e * (A i / A j) := rfl

end Conversion

/-! ## Fixed operational data -/

/-- The very same family of instruments, including all its mixed trials,
memory, clock and total readings, admits different conversion laws. Only
this counterexample uses an exponential, inherited from Unified.lean. -/
theorem same_instruments :
    ∃ W : UnifiedStudy.Family, UnifiedStudy.Standards W ∧
      TransportStudy.Matches JointStudy.delta W ∧
      (∀ i, DimensionModels.Laws (ProtocolStudy.protocol (W i))) ∧
      (∀ i u, JointStudy.total (W i) u = 2) ∧
      ∃ C D : Conversion ℝ,
        (∀ i j e, C.send i j e = e * (JointStudy.clock (W i) 1 / JointStudy.clock (W j) 1)) ∧
        (∀ i j e, D.send i j e = e) ∧ C.send 1 0 1 ≠ D.send 1 0 1 := by
  let W := UnifiedStudy.witness (fun _ => 2) 1 1
  obtain ⟨std, law, _, base⟩ := UnifiedStudy.realization (fun _ => 2) 1 1
  have unit (i : ℝ) : JointStudy.clock (W i) 1 = Real.exp i := by
    simp [W, UnifiedStudy.witness, JointStudy.clock, JointStudy.origin, JointStudy.base,
      JointStudy.south]
  let C := Conversion.fromScale Real.exp Real.exp_pos
  let D := Conversion.fromScale (fun _ : ℝ => 1) (fun _ => one_pos)
  refine ⟨W, std, law, ?_, ?_, C, D, ?_, ?_, ?_⟩
  · intro i
    exact UnifiedStudy.site_laws law std i (by rw [base i]; norm_num)
  · intro i u
    simp [W, UnifiedStudy.witness, JointStudy.total, JointStudy.south]
  · intro i j e
    rw [unit,unit]
    rfl
  · intro i j e
    simp [D,Conversion.fromScale_send]
  · simp [C,D,Conversion.fromScale_send,Real.exp_eq_one_iff]

/-! ## One standard per link -/

/-- At least one strictly positive transfer on this link has the measured
ratio of the two clock rates. A physical way to test this follows below. -/
def Agrees (C : Conversion S) (N : S → ℝ) (i j : S) :=
  ∃ e : ℝ, 0 < e ∧ C.send i j e * N j = e * N i

variable {C : Conversion S} {N : S → ℝ} {i j : S} {link : S → S → Prop}

theorem one_standard (p : ∀ s, 0 < N s) (ok : Agrees C N i j) (e : ℝ) :
    C.send i j e = e * (N i / N j) := by
  obtain ⟨x,hx,test⟩ := ok
  rw [C.proportional] at test
  have r : C.send i j 1 * N j = N i := by
    apply mul_left_cancel₀ hx.ne'
    rw [← test]
    ring
  rw [C.proportional, (eq_div_iff (p j).ne').mpr r, mul_comm]

/-- A calibrated link works in either direction by composition with
its reverse. Equality propagates along finite paths. -/
theorem propagate (p : ∀ s, 0 < N s)
    (ok : ∀ a b, link a b → Agrees C N a b)
    (path : Relation.EqvGen link i j) (e : ℝ) :
    C.send i j e = e * (N i / N j) := by
  induction path generalizing e with
  | rel a b h => exact one_standard p (ok _ _ h) e
  | refl a => rw [C.local_id, div_self (p a).ne', mul_one]
  | symm a b _ ih =>
    have h := ih (C.send b a e)
    rw [C.compose, C.local_id] at h
    apply mul_right_cancel₀ (div_pos (p a) (p b)).ne'
    rw [← h, mul_assoc, div_mul_div_cancel₀ (p a).ne', div_self (p b).ne', mul_one]
  | trans a b d _ _ ih jk =>
    rw [← C.compose a b d, jk, ih, mul_assoc, div_mul_div_cancel₀ (p b).ne']

/-- Missing links leave an independent choice of scale on each component.
The two models agree on every amount on every tested link. -/
theorem identified_iff (p : ∀ s, 0 < N s) :
    (∀ D : Conversion S, (∀ a b, link a b → Agrees D N a b) →
      ∀ e : ℝ, D.send i j e = e * (N i / N j)) ↔ Relation.EqvGen link i j := by
  classical
  constructor
  · intro all
    by_contra gap
    let A (s : S) := if Relation.EqvGen link i s then N s else 2 * N s
    have positive (s : S) : 0 < A s := by
      unfold A
      split
      · exact p _
      · exact mul_pos (by norm_num) (p s)
    let D := Conversion.fromScale A positive
    have ok (a b : S) (h : link a b) : Agrees D N a b := by
      have reach : Relation.EqvGen link i a ↔ Relation.EqvGen link i b :=
        ⟨fun u => .trans _ _ _ u (.rel a b h),
         fun u => .trans _ _ _ u (.symm a b (.rel a b h))⟩
      refine ⟨1,one_pos,?_⟩
      rw [Conversion.fromScale_send, one_mul, one_mul]
      simp only [A,reach]
      split
      · exact div_mul_cancel₀ _ (p b).ne'
      · rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_mul_cancel₀ _ (p b).ne']
    have eq := all D ok 1
    have self : Relation.EqvGen link i i := .refl _
    simp [D,Conversion.fromScale_send,A,self,gap] at eq
    have pi := p i
    have pj := p j
    field_simp at eq
    linarith
  · exact fun path _ ok e => propagate p ok path e

/-! ## An independent local calibration using a freely propagating packet

Work in one spatial dimension of Minkowski space and orient its inertial
coordinate along the ray. T and X describe the worldline in local proper
time. The function tau gives the proper time of an event labelled by s.
Its derivative n is the independently compared clock rate for these events.
For stationary propagation the delays in a common time label are constant.
For moving laboratories this event matching must be checked separately.

The inputs are the inertial light cone, local four-velocities and the
Lorentz energy projection for a null four-momentum conserved along the
ray. There is no assumption relating energy to frequency. A scalar
conversion represents the packet only if an independent calorimetric
comparison agrees, with all relevant losses and recoil accounted for.
-/

structure Endpoint (c t n : ℝ) where
  T : ℝ → ℝ
  X : ℝ → ℝ
  tau : ℝ → ℝ
  gamma : ℝ
  beta : ℝ
  future : 0 < gamma
  timelike : |beta| < 1
  norm : gamma^2 * (1-beta^2) = 1
  time : HasDerivAt T gamma (tau t)
  space : HasDerivAt X (gamma * beta * c) (tau t)
  rate : HasDerivAt tau n t

namespace Endpoint

variable {c t n : ℝ} (A : Endpoint c t n)

def stamp (s : ℝ) := A.T (A.tau s) - A.X (A.tau s) / c
def factor := A.gamma * (1-A.beta)
def energy (e p : ℝ) := A.gamma * (e - A.beta * (c*p))

theorem positive : 0 < A.factor :=
  mul_pos A.future (sub_pos.mpr (abs_lt.mp A.timelike).2)

/-- Variation of the light-cone label, derived solely from event timing. -/
theorem timing (hc : 0 < c) : HasDerivAt A.stamp (A.factor * n) t := by
  have d := (A.time.comp t A.rate).sub ((A.space.comp t A.rate).div_const c)
  rw [show A.factor * n = A.gamma * n - A.gamma * A.beta * c * n / c by
    unfold factor
    field_simp]
  exact d

/-- The local energy projection of a right-moving null packet. -/
theorem projection {e p : ℝ} (null : e = c*p) : A.energy e p = e * A.factor := by
  unfold energy factor
  rw [← null]
  ring

end Endpoint

/-- The same light-cone label matches emission and reception for nearby
rays. The calorimetric test concerns one energy, not an energy per time. -/
theorem null_standard {c t e p : ℝ} (hc : 0 < c) (he : 0 < e) (null : e = c*p)
    (A : Endpoint c t (N i)) (B : Endpoint c t (N j))
    (ray : A.stamp =ᶠ[𝓝 t] B.stamp)
    (test : C.send i j (A.energy e p) = B.energy e p) :
    Agrees C N i j := by
  have h : A.factor * N i = B.factor * N j :=
    (A.timing hc).unique ((B.timing hc).congr_of_eventuallyEq ray)
  refine ⟨A.energy e p, ?_, ?_⟩
  · rw [A.projection null]
    exact mul_pos he A.positive
  · rw [test, B.projection null, A.projection null, mul_assoc, mul_assoc, h]

/-- A standard supported by independent timing and energy inputs. -/
def PacketTest (C : Conversion S) (N : S → ℝ) (i j : S) : Prop :=
  ∃ (c t e p : ℝ) (A : Endpoint c t (N i)) (B : Endpoint c t (N j)),
    0 < c ∧ 0 < e ∧ e = c*p ∧ A.stamp =ᶠ[𝓝 t] B.stamp ∧
      C.send i j (A.energy e p) = B.energy e p

/-- Packet calibration on a chain fixes the energy of any amount in the
same reversible scalar account. With N b = 1 this is the desired factor. -/
theorem base_energy {b : S} (p : ∀ s, 0 < N s) (base : N b = 1)
    (test : ∀ a d, link a d → PacketTest C N a d)
    (path : Relation.EqvGen link i b) (e : ℝ) :
    C.send i b e = e * N i := by
  have ok (a d : S) (l : link a d) : Agrees C N a d := by
    obtain ⟨_,_,_,_,A,B,hc,he,hp,ray,measure⟩ := test a d l
    exact null_standard hc he hp A B ray measure
  rw [propagate p ok path, base, div_one]

/-! ## Packet energy, received power and an active source -/

/-- An ideal train has e energy per emitted packet and r packets per unit
emitter time. Lossless counting gives the same packet count for matched
intervals. A second factor enters the received power. -/
theorem power (p : ∀ s, 0 < N s) (ok : Agrees C N i j)
    {r q : ℝ} (count : q * N j = r * N i) (e : ℝ) :
    C.send i j e * q = (e*r) * (N i / N j)^2 := by
  have rate : q = r * (N i / N j) := by
    rw [← mul_div_assoc, eq_div_iff (p j).ne']
    exact count
  rw [one_standard p ok, rate]
  ring

/-- A scalar active source Q is a separate observable. After calibration
at the base, identifying it with converted energy is equivalent to the
extra condition that it is preserved in every reversible relocation.
Nothing about a field equation or an arbitrary material follows here. -/
theorem source_iff {b : S} (Q : S → ℝ → ℝ) (cal : ∀ e, Q b e = e)
    (C : Conversion S) :
    (∀ i j e, Q j (C.send i j e) = Q i e) ↔
      ∀ i e, Q i e = C.send i b e := by
  constructor
  · intro preserve a e
    rw [← preserve a b e, cal]
  · intro identified a d e
    rw [identified, C.compose, identified]

end
end ExchangeStudy
