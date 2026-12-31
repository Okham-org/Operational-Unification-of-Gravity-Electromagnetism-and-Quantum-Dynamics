import Clock
import Balance
import Quantum

/-!
# A joint test using an independently variable reference

The reading is a single scalar on a product. The comparison law applies
also when both arguments change. No separation of the reading is assumed.
-/

namespace JointStudy
noncomputable section
open Relational ClockStudy ExcursionStudy QuantumStudy

section Reference

variable {X D : Type*} {δ : X → X → D} {F : ℝ × X → ℝ}

def jointDelta (δ : X → X → D) (p q : ℝ × X) := (p.1 - q.1, δ p.2 q.2)

/-- A reference translation is the square of a half translation. -/
theorem split (law : Magnitude (jointDelta δ) F) (o x : X) (t : ℝ) :
    F (t,x) = (F (t,o) - F (0,o)) + F (0,x) := by
  let T (p : ℝ × X) := (p.1 + t/2, p.2)
  have pres : ∀ a b, jointDelta δ a b = jointDelta δ (T a) (T b) := by
    intro a b
    apply Prod.ext
    · change a.1 - b.1 = a.1 + t/2 - (b.1 + t/2)
      ring
    · rfl
  have shift (y : X) : T (T (0,y)) = (t,y) := by
    apply Prod.ext
    · change (0 : ℝ) + t/2 + t/2 = t
      ring
    · rfl
  have e := twice_signed law T pres (0,x) (0,o)
  rw [shift, shift] at e
  linarith only [e]

/-- Two magnitude comparisons, with and without a reference shift, determine
the sign on any other factor. Its comparison map can be arbitrary. -/
theorem recover_sign (law : Magnitude (jointDelta δ) F) (o : X) (d : ℝ)
    (signal : F (d,o) - F (0,o) ≠ 0) : Signed δ (fun x => F (0,x)) := by
  intro x y z w e
  have a (t : ℝ) := law (t,x) (0,y) (t,z) (0,w) (Prod.ext rfl e)
  have b (t : ℝ) : (F (t,x) - F (0,y))^2 = (F (t,z) - F (0,w))^2 := by
    rcases abs_eq_abs.mp (a t) with e' | e'
    · rw [e']
    · rw [e', neg_sq]
  have shifted := b d
  rw [split law o x, split law o z] at shifted
  apply mul_left_cancel₀ signal
  linarith only [b 0, shifted]

theorem reference_iff (o : X) (d : ℝ) (signal : F (d,o) - F (0,o) ≠ 0) :
    Magnitude (jointDelta δ) F ↔
      Stationary (fun t => F (t,o)) ∧ Signed δ (fun x => F (0,x)) ∧
      ∀ t x, F (t,x) = (F (t,o) - F (0,o)) + F (0,x) := by
  constructor
  · intro law
    refine ⟨real_iff.mp ?_, recover_sign law o d signal, fun t x => split law o x t⟩
    intro x y z w e
    exact law (x,o) (y,o) (z,o) (w,o) (Prod.ext e rfl)
  · rintro ⟨st, sign, sep⟩
    apply signed_magnitude
    rintro ⟨t,x⟩ ⟨s,y⟩ ⟨v,z⟩ ⟨u,w⟩ eq
    rw [sep t x, sep s y, sep v z, sep u w]
    have h := real_signed (real_iff.mpr st) t s v u (congrArg Prod.fst eq)
    have k := sign x y z w (congrArg Prod.snd eq)
    linarith only [h, k]

end Reference

/-- A one-sided local bound fixes the regularity needed for a real slope. -/
theorem slope {g : ℝ → ℝ} (law : Magnitude (fun a b : ℝ => a-b) g)
    (bound : LocalCeiling g) (zero : g 0 = 0) : ∀ t, g t = g 1 * t := by
  obtain ⟨a, b, eq⟩ := stationary_affine (real_iff.mp law) (continuous_of_ceiling law bound)
  have hb : b = 0 := by linarith only [eq 0, zero]
  intro t
  rw [eq t, eq 1, hb]
  ring

abbrev Context := ℝ × ℝ × PureState
abbrev Trial := ℝ × Context
abbrev Instrument := Trial → ℝ

def south : PureState := ⟨(0,0,-1), by norm_num [sphere]⟩
def north : PureState := ⟨(0,0,1), by norm_num [sphere]⟩
def origin : Context := (0,0,south)
def diff (x y : Context) := (x.1 - y.1, x.2.1 - y.2.1, x.2.2.val - y.2.2.val)
def delta := jointDelta diff

def base (F : Instrument) := F (0,origin)
def clock (F : Instrument) (t : ℝ) := F (t,origin) - base F
def level (F : Instrument) (h : ℝ) := F (0,h,0,south) - base F
def total (F : Instrument) (u : ℝ) := F (0,0,u,south)
def prob (F : Instrument) (p : PureState) := F (0,0,0,p) - base F

/-- Only the values on the unit sphere are used. -/
def response (F : Instrument) : Response := by
  classical
  exact fun x y z => if h : sphere x y z then prob F ⟨(x,y,z),h⟩ else 0

theorem on_sphere (F : Instrument) {x y z : ℝ} (p : sphere x y z) :
    response F x y z = prob F ⟨(x,y,z),p⟩ := by
  simp [response, p]

variable {F : Instrument}

theorem pairs_of_signal (law : Magnitude delta F) (sig : clock F 1 ≠ 0) :
    pairs (response F) := by
  intro x y z a b c u v w i j k p q r s ex ey ez
  rw [on_sphere F p, on_sphere F q, on_sphere F r, on_sphere F s]
  have e := recover_sign (δ := diff) law origin 1 sig
    (0,0,⟨(x,y,z),p⟩) (0,0,⟨(u,v,w),r⟩)
    (0,0,⟨(i,j,k),s⟩) (0,0,⟨(a,b,c),q⟩) (by
      simp only [diff, Prod.mk_sub_mk, Prod.mk.injEq]
      exact ⟨trivial, trivial, by linarith, by linarith, by linarith⟩)
  unfold prob
  linarith only [e]

/-- Side conditions are stated only on individual slices. They include no
symmetry, linearity or assumptions on mixed readings. -/
structure Controls (F : Instrument) : Prop where
  unit : clock F 1 = 1
  timeBound : LocalCeiling (clock F)
  levelBound : LocalCeiling (level F)
  floor : BddBelow (Set.range (total F))
  range : ∀ p, 0 ≤ prob F p ∧ prob F p ≤ 1
  pole : prob F north = 1

theorem clock_eq (law : Magnitude delta F) (c : Controls F) (t : ℝ) :
    clock F t = t := by
  have inv : Magnitude (fun a b : ℝ => a - b) (clock F) := by
    intro x y z w e
    unfold clock
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact law (x,origin) (y,origin) (z,origin) (w,origin) (Prod.ext e rfl)
  rw [slope inv c.timeBound (sub_self _) t, c.unit, one_mul]

theorem level_eq (law : Magnitude delta F) (bound : LocalCeiling (level F)) (h : ℝ) :
    level F h = level F 1 * h := by
  apply slope _ bound (sub_self _)
  intro x y z w e
  unfold level
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  exact law (0,x,0,south) (0,y,0,south) (0,z,0,south) (0,w,0,south)
    (Prod.ext rfl (Prod.ext e rfl))

theorem total_eq (law : Magnitude delta F) (floor : BddBelow (Set.range (total F))) (u : ℝ) :
    total F u = base F := by
  have inv : Magnitude (fun a b : ℝ => a - b) (total F) := by
    intro x y z w e
    exact law (0,0,x,south) (0,0,y,south) (0,0,z,south) (0,0,w,south)
      (Prod.ext rfl (Prod.ext rfl (Prod.ext e rfl)))
  exact BalanceStudy.equal_of_recenter floor inv (BalanceStudy.real_recenter u 0)

theorem prob_eq (law : Magnitude delta F) (c : Controls F) (p : PureState) :
    prob F p = (1 + p.val.2.2)/2 := by
  have hb : bounded (response F) := by
    intro x y z h
    rw [on_sphere F h]
    exact c.range _
  have hn : response F 0 0 1 = 1 :=
    (on_sphere F north.property).trans c.pole
  have hs : response F 0 0 (-1) = 0 :=
    (on_sphere F south.property).trans (sub_self _)
  have hp := pairs_of_signal law (by rw [c.unit]; exact one_ne_zero)
  exact (on_sphere F p.property).symm.trans (calibrated hb hp hn hs p.property)

/-- Additivity across unlike controls is a conclusion tested by mixed trials. -/
theorem decompose (law : Magnitude delta F) (sig : clock F 1 ≠ 0)
    (t h u : ℝ) (p : PureState) :
    F (t,h,u,p) = total F u + clock F t + level F h + prob F p := by
  have signed := recover_sign (δ := diff) law origin 1 sig
  have a := signed (h,u,p) (0,u,p) (h,0,south) (0,0,south) (by simp [diff])
  have b := signed (0,u,p) (0,0,p) (0,u,south) (0,0,south) (by simp [diff])
  rw [split (δ := diff) law origin (h,u,p) t]
  unfold total clock level prob base origin
  linarith only [a,b]

def Formula (F : Instrument) (k : ℝ) : Prop :=
  ∀ (t h u : ℝ) (p : PureState), F (t,h,u,p) = base F + t + k*h + (1+p.val.2.2)/2

theorem formula (law : Magnitude delta F) (c : Controls F) : Formula F (level F 1) := by
  intro t h u p
  rw [decompose law (by rw [c.unit]; exact one_ne_zero), total_eq law c.floor,
      clock_eq law c, level_eq law c.levelBound h, prob_eq law c]

theorem law_of_formula {k : ℝ} (form : Formula F k) : Magnitude delta F := by
  apply signed_magnitude
  rintro ⟨t,h,u,p⟩ ⟨s,g,v,q⟩ ⟨a,b,c,r⟩ ⟨d,e,f,w⟩ eq
  simp only [delta, jointDelta, diff, Prod.mk.injEq] at eq
  rw [form, form, form, form]
  have z := congrArg (fun l : ℝ => k*l) eq.2.1
  have ht := congrArg (fun l : ℝ × ℝ × ℝ => l.2.2) eq.2.2.2
  change p.val.2.2 - q.val.2.2 = r.val.2.2 - w.val.2.2 at ht
  linarith only [eq.1,z,ht]

theorem joint_iff (c : Controls F) :
    Magnitude delta F ↔ ∃! k : ℝ, Formula F k := by
  constructor
  · intro law
    refine ⟨level F 1, formula law c, ?_⟩
    intro k form
    have e := form 0 1 0 south
    change F (0,1,0,south) = base F + 0 + k*1 + (1+(-1 : ℝ))/2 at e
    unfold level
    linarith only [e]
  · rintro ⟨k, form, _⟩
    exact law_of_formula form

end
end JointStudy
