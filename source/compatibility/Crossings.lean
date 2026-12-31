import AnchorCore
import JointConflict
import JointDynamics
import CurvatureFamily
import ClockGenerator

/- Instances of the common-anchor theorem in the actual 0.14 declarations.
   The anchor is kept in every subtest. -/
noncomputable section
namespace AnchorCrossings
open CommonAnchor
variable {X I : Type*}

theorem unique_fit {A : X → Prop} (ha : ∃! x, A x) (P : I → X → Prop) :
    Together A P ↔ ∀ i, Fits A (P i) := by
  constructor
  · rintro ⟨x,ax,hx⟩ i
    exact ⟨x,ax,hx i⟩
  · exact assemble ((all_tests_iff A).mpr ha) P (fun _ => trivial)

-- It suffices to cover distinguishable profiles, rather than all hidden states.
theorem profiles (A : X → Prop) (P : I → X → Prop) (c : Finset X)
    (rep : ∀ x, A x → ∃ y ∈ c, A y ∧ ∀ i, P i x → P i y) :
    Together A P ↔ ∀ s : Finset I, s.card ≤ c.card → ∃ x, A x ∧ ∀ i ∈ s, P i x := by
  constructor
  · rintro ⟨x,ax,hx⟩ s _
    exact ⟨x,ax,fun i _ => hx i⟩
  · intro h
    suffices Together (fun x => A x ∧ x ∈ c) P by
      obtain ⟨x,⟨ax,_⟩,hx⟩ := this
      exact ⟨x,ax,hx⟩
    apply (finite_test c _ _ (fun _ h => h.2)).mpr
    intro s hs
    obtain ⟨x,ax,hx⟩ := h s hs
    obtain ⟨y,hy,ay,hh⟩ := rep x ax
    exact ⟨y,⟨ay,hy⟩,fun i hi => hh i (hx i hi)⟩

theorem two_choices {A : X → Prop} (a b : X) (ha : A a)
    (hh : ∀ x, A x → x = a ∨ x = b) (P : I → X → Prop) :
    Together A P ↔ ∀ i j, ∃ x, A x ∧ P i x ∧ P j x := by
  constructor
  · rintro ⟨x,ax,hx⟩ i j
    exact ⟨x,ax,hx i,hx j⟩
  · intro h
    by_cases ok : ∀ i, P i a
    · exact ⟨a,ha,ok⟩
    push Not at ok
    obtain ⟨i,hi⟩ := ok
    have force : ∀ j, A b ∧ P j b := by
      intro j
      obtain ⟨x,ax,hx,hj⟩ := h i j
      rcases hh x ax with rfl|rfl
      · exact (hi hx).elim
      · exact ⟨ax,hj⟩
    exact ⟨b,(force i).1,fun j => (force j).2⟩

open CurvatureFamily

def static (w v : ℝ) := 0 < v ∧ indexRatio w = indexRatio v

theorem static_pairs {w : ℝ} (hw : 0 < w) (P : I → ℝ → Prop) :
    Together (static w) P ↔ ∀ i j, ∃ v, static w v ∧ P i v ∧ P j v :=
  two_choices w (twin w) ⟨hw,rfl⟩ (fun _ hv => (candidates hw).mp hv.2) P

theorem static_clock {w q : ℝ} (hw : 0 < w) (hq : 1 < q) (P : I → ℝ → Prop) :
    let A := fun v => static w v ∧ q ^ slope w = q ^ slope v
    Together A P ↔ ∀ i, Fits A (P i) := by
  apply unique_fit
  exact ⟨w,⟨⟨hw,rfl⟩,rfl⟩,fun _ h => ((clock_inj hw h.1.1 hq).mp h.2).symm⟩

-- The two alternatives for one order coefficient are reflected about p.
def order (p P L x : ℝ) := x ≠ 0 ∧ (P*(p-x))^2 = (P*(p-L))^2

theorem order_pairs {P L : ℝ} (p : ℝ) (hp : P ≠ 0) (hl : L ≠ 0)
    (T : I → ℝ → Prop) : Together (order p P L) T ↔
      ∀ i j, ∃ x, order p P L x ∧ T i x ∧ T j x := by
  apply two_choices L (2*p-L) ⟨hl,rfl⟩ _ T
  intro x hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx.2 with he | he
  · left
    linarith [mul_left_cancel₀ hp he]
  · right
    rw [← mul_neg] at he
    linarith [mul_left_cancel₀ hp he]

theorem signed_source {P p C M J R : ℝ} (hp : P ≠ 0)
    (ok : JointDynamics.Signed P p C M J R) (T : I → ℝ × ℝ → Prop) :
    let A := fun w : ℝ × ℝ => 0 ≤ w.2 ∧ JointDynamics.Data P p C M J R w.1 w.2
    Together A T ↔ ∀ i, Fits A (T i) := by
  obtain ⟨L,κ,hk,hd⟩ := ok
  apply unique_fit
  refine ⟨(L,κ),⟨hk,hd⟩,?_⟩
  intro w hw
  obtain ⟨a,b⟩ := JointDynamics.reconstructed hd hp
  obtain ⟨d,e⟩ := JointDynamics.reconstructed hw.2 hp
  exact Prod.ext (d.trans a.symm) (e.trans b.symm)

theorem historical_conflict :
    let A := fun L => L ≠ 0 ∧ JointConflict.first L = 196
    let B := fun L => JointConflict.second L = 784
    let R := fun L => JointConflict.traceSlope L = 108
    Fits A B ∧ Fits A R ∧ Fits B R ∧ ¬ ∃ L, A L ∧ B L ∧ R L := by
  dsimp only
  refine ⟨⟨1,by norm_num [JointConflict.first,JointConflict.second]⟩,
    ⟨3,by norm_num [JointConflict.first,JointConflict.traceSlope]⟩,
    ⟨-3,by norm_num [JointConflict.second,JointConflict.traceSlope]⟩,?_⟩
  rintro ⟨L,⟨_,ha⟩,hb,hc⟩
  exact JointConflict.no_triple ⟨L,ha,hb,hc⟩

open ClockGenerator OrderLimit

def jet (x y u v : Vec) (z : ℝ × ℝ) :=
  0 < z.1 ∧ u = scale z.1 x ∧ v = change z.1 z.2 x y

theorem clock_tests {x y u v : Vec} (hx : dot x x ≠ 0)
    (ok : ∃ z, jet x y u v z) (P : I → ℝ × ℝ → Prop) :
    Together (jet x y u v) P ↔ ∀ i, Fits (jet x y u v) (P i) := by
  apply unique_fit
  have one : ∀ z, jet x y u v z → z = (rate x u,accel x y u v) := by
    rintro ⟨k,l⟩ ⟨_,hu,hv⟩
    rw [hu,hv]
    exact (Prod.ext (anchor x y hx k l).1 (anchor x y hx k l).2).symm
  obtain ⟨z,hz⟩ := ok
  exact ⟨z,hz,fun w hw => (one w hw).trans (one z hz).symm⟩

end AnchorCrossings
