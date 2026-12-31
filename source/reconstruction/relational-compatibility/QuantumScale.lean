import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two independently supplied tables of transition energies H and K.
A common time unit, linear conversion of energy gaps to frequencies
within each sector and joint access to the four corners are inputs.
A mixed response means that a local gap changes with the other label.
The model is diagonal. It requires no transitions between populations.
-/
noncomputable section
namespace QuantumScale
open Complex Filter
open scoped Topology

def wave (v t : ℝ) : ℂ := Complex.exp (((-v*t : ℝ) : ℂ) * I)

theorem unit (v t : ℝ) : ‖wave v t‖ = 1 := norm_exp_ofReal_mul_I _

theorem add (v w t : ℝ) : wave (v+w) t = wave v t * wave w t := by
  rw [wave,wave,wave,← Complex.exp_add]
  push_cast
  ring_nf

theorem schrodinger (v t : ℝ) :
    HasDerivAt (wave v) (-I * v * wave v t) t := by
  have d := (((hasDerivAt_id' t).const_mul (-v)).ofReal_comp.mul_const I).cexp
  apply d.congr_deriv
  simp only [wave,mul_one,ofReal_neg]
  ring

/-- Equality near zero removes phase wrapping without choosing a logarithm. -/
theorem frequency {v w : ℝ} (h : ∀ᶠ t in 𝓝 (0:ℝ), wave v t = wave w t) : v = w := by
  have d := (schrodinger v 0).unique ((schrodinger w 0).congr_of_eventuallyEq h)
  simp only [wave,mul_zero,ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at d
  exact ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) d)

variable {X Y : Type*} {H K : X → Y → ℝ} {a b : ℝ}

/-- The two costs can be supplied independently. A chart is a choice
of unit phases, up to a common factor, at one specified time. -/
structure Chart (H K : X → Y → ℝ) (a b t : ℝ) (P : X → Y → ℂ) : Prop where
  normalized : ∀ x y, ‖P x y‖ = 1
  horizontal : ∀ x z y, P z y = wave (a*(H z y-H x y)) t * P x y
  vertical : ∀ x y w, P x w = wave (b*(K x w-K x y)) t * P x y

def Compatible (H K : X → Y → ℝ) (a b : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ P, Chart H K a b t P

def mixed (H : X → Y → ℝ) (x z : X) (y w : Y) :=
  (H z w-H x w) - (H z y-H x y)

/-- No global generator is assumed in this direction. Even choices
of phases made independently at each sufficiently short time must agree
on the energy changes around each rectangle. -/
theorem rectangle (h : Compatible H K a b) (x z : X) (y w : Y) :
    a*mixed H x z y w = b*mixed K x z y w := by
  have e : a*(H z w-H x w) + b*(K x w-K x y) =
      b*(K z w-K z y) + a*(H z y-H x y) := by
    apply frequency
    filter_upwards [h] with t ht
    obtain ⟨P,p⟩ := ht
    have ne : P x y ≠ 0 := by
      intro ez
      have m := p.normalized x y
      simp [ez] at m
    apply mul_right_cancel₀ ne
    rw [add,add,mul_assoc,mul_assoc,← p.vertical x y w,← p.horizontal x z w,
      ← p.horizontal x z y,← p.vertical z y w]
  unfold mixed
  linarith

/-- A global angular-frequency generator obtained by walking first
along the vertical reference edge and then along the selected row. -/
def generator (H K : X → Y → ℝ) (a b : ℝ) (x₀ : X) (y₀ : Y) (x : X) (y : Y) :=
  a*(H x y-H x₀ y) + b*(K x₀ y-K x₀ y₀)

theorem construct (x₀ : X) (y₀ : Y)
    (test : ∀ x z y w, a*mixed H x z y w = b*mixed K x z y w) (t : ℝ) :
    Chart H K a b t (fun x y => wave (generator H K a b x₀ y₀ x y) t) := by
  refine ⟨fun _ _ => unit _ _,?_,?_⟩
  · intro x z y
    rw [← add]
    apply congrArg (fun u => wave u t)
    unfold generator
    ring
  · intro x y w
    rw [← add]
    apply congrArg (fun u => wave u t)
    have m := test x₀ x y w
    unfold generator
    unfold mixed at m
    linarith

theorem criterion (x₀ : X) (y₀ : Y) :
    Compatible H K a b ↔ ∀ x z y w, a*mixed H x z y w = b*mixed K x z y w := by
  refine ⟨rectangle,fun h => ?_⟩
  exact Eventually.of_forall fun t => ⟨_,construct x₀ y₀ h t⟩

/-- Reciprocal work means equality of the *changes in gaps* in common
energy units. Single-site terms and energy zeros need not match. -/
def Reciprocal (H K : X → Y → ℝ) : Prop :=
  ∀ x z y w, mixed H x z y w = mixed K x z y w

def Active (H : X → Y → ℝ) : Prop :=
  ∃ x z y w, mixed H x z y w ≠ 0

def Energy (H K E : X → Y → ℝ) : Prop :=
  (∀ x z y, E z y-E x y = H z y-H x y) ∧ (∀ x y w, E x w-E x y = K x w-K x y)

theorem reciprocity (x₀ : X) (y₀ : Y) :
    Reciprocal H K ↔ ∃ E, Energy H K E := by
  constructor
  · intro h
    refine ⟨generator H K 1 1 x₀ y₀,?_,?_⟩
    · intros
      unfold generator
      ring
    · intro x y w
      have m := h x₀ x y w
      unfold generator
      unfold mixed at m
      linarith
  · rintro ⟨E,p,q⟩ x z y w
    unfold mixed
    linarith [p x z w,p x z y,q x y w,q z y w]

theorem separated (x₀ : X) (y₀ : Y) :
    ¬Active H ↔ ∃ L : X → ℝ, ∃ R : Y → ℝ, ∀ x y, H x y = L x + R y := by
  constructor
  · intro h
    refine ⟨fun x => H x y₀,fun y => H x₀ y-H x₀ y₀,?_⟩
    intro x y
    have e : mixed H x₀ x y₀ y = 0 := by
      by_contra ne
      exact h ⟨x₀,x,y₀,y,ne⟩
    unfold mixed at e
    linarith
  · rintro ⟨L,R,e⟩ ⟨x,z,y,w,h⟩
    apply h
    simp only [mixed,e]
    ring

/-- Equality of inverse action units follows precisely on an active
reciprocal interaction. Only one nonzero rectangle is needed. -/
theorem selection (x₀ : X) (y₀ : Y) (recip : Reciprocal H K) :
    Compatible H K a b ↔ (a = b ∨ ¬Active H) := by
  rw [criterion x₀ y₀]
  constructor
  · intro h
    by_cases active : Active H
    · obtain ⟨x,z,y,w,ne⟩ := active
      have e := h x z y w
      rw [← recip] at e
      exact Or.inl (mul_right_cancel₀ ne e)
    · exact Or.inr active
  · intro h x z y w
    rw [← recip]
    rcases h with eq | off
    · rw [eq]
    · have e : mixed H x z y w = 0 := by
        by_contra ne
        exact off ⟨x,z,y,w,ne⟩
      rw [e,mul_zero,mul_zero]

/-- At fixed energy data, every common inverse scale works. This is
a statement about compatibility, without calibrated frequency readings. -/
theorem free (x₀ : X) (y₀ : Y) (recip : Reciprocal H K) (s : ℝ) :
    Compatible H K s s := (selection x₀ y₀ recip).mpr (.inl rfl)

theorem hbar (recip : Reciprocal H K) (active : Active H) {h k : ℝ} :
    Compatible H K h⁻¹ k⁻¹ ↔ h = k := by
  obtain ⟨x,z,y,w,ne⟩ := active
  rw [selection x y recip,or_iff_left (not_not.mpr (show Active H from ⟨x,z,y,w,ne⟩)),inv_inj]

theorem isolated (x₀ : X) (y₀ : Y) (recip : Reciprocal H K) (passive : ¬Active H)
    (a b : ℝ) : Compatible H K a b := (selection x₀ y₀ recip).mpr (.inr passive)

/-- Gauge freedom is only a single common phase at fixed time. -/
theorem gauge {P Q : X → Y → ℂ} {t : ℝ}
    (p : Chart H K a b t P) (r : Chart H K a b t Q) (x₀ : X) (y₀ : Y) (x : X) (y : Y) :
    P x y * Q x₀ y₀ = Q x y * P x₀ y₀ := by
  rw [p.horizontal x₀ x y,r.horizontal x₀ x y,p.vertical x₀ y₀ y,r.vertical x₀ y₀ y]
  ring

/-- A nonzero measured spectral slope against an independently known
gap is a calibration, in contrast to a compatibility condition. -/
theorem calibrate {a gap ν : ℝ} (g : gap ≠ 0) (e : ν = a*gap) : a = ν/gap := by
  exact (eq_div_iff g).mpr e.symm


/-- Without reciprocity a reversed gain change can compensate a
different local energy conversion, even for an active coupling. -/
theorem rescale (x₀ : X) (y₀ : Y) (H : X → Y → ℝ) (s : ℝ) :
    Compatible H (fun x y => s * H x y) s 1 := by
  rw [criterion x₀ y₀]
  intros
  unfold mixed
  ring

/-- A common diagonal generator E observed with inverse action scale a.
Separability of this phase table is necessary for a product state to
remain a product when both prepared factors have full support. -/
def Product (P : X → Y → ℂ) : Prop :=
  ∃ L : X → ℂ, ∃ R : Y → ℂ, ∀ x y, P x y = L x * R y

theorem product_test {P : X → Y → ℂ} (h : Product P)
    (x z : X) (y w : Y) : P z w * P x y = P x w * P z y := by
  obtain ⟨L,R,h⟩ := h
  simp only [h]
  ring

theorem phase_test (H : X → Y → ℝ) (a t : ℝ) (x z : X) (y w : Y) :
    wave (a*H z w) t * wave (a*H x y) t =
    wave (a*mixed H x z y w) t * (wave (a*H x w) t * wave (a*H z y) t) := by
  rw [← add,← add,← add]
  apply congrArg (fun u => wave u t)
  unfold mixed
  ring

theorem pulse {v : ℝ} (hv : v ≠ 0) : wave v (Real.pi/v) = -1 := by
  rw [wave,show -v*(Real.pi/v) = -Real.pi by field_simp,ofReal_neg,neg_mul,
    Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num

/-- A common nonzero gain and a positive oriented mixed gap can generate
a non-product state in finite positive time from a product preparation.
The factors can be any nowhere-zero amplitudes, including a normalized
finite preparation. -/
theorem entangle (H : X → Y → ℝ) {a : ℝ} (ha : 0 < a) {x z : X} {y w : Y}
    (hm : 0 < mixed H x z y w) (L : X → ℂ) (R : Y → ℂ)
    (hl : ∀ i, L i ≠ 0) (hr : ∀ j, R j ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ¬Product (fun i j => wave (a*H i j) t * (L i * R j)) := by
  let t := Real.pi / (a * mixed H x z y w)
  have p := mul_pos ha hm
  refine ⟨t,div_pos Real.pi_pos p,?_⟩
  intro prod
  have e := product_test prod x z y w
  have d := phase_test H a t x z y w
  rw [show wave (a*mixed H x z y w) t = -1 from pulse p.ne'] at d
  have bad : wave (a*H x w) t * wave (a*H z y) t * (L x * L z * R y * R w) = 0 := by
    linear_combination (L x * L z * R y * R w / 2) * d - e / 2
  have nz (v : ℝ) : wave v t ≠ 0 := Complex.exp_ne_zero _
  exact (mul_ne_zero (mul_ne_zero (nz _) (nz _))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hl x) (hl z)) (hr y)) (hr w))) bad

/-- One observed time need not identify even the equality of scales.
A two-by-two joint energy with a single active entry of one unit. -/
def contact (x y : Bool) : ℝ := if x && y then 1 else 0

theorem contact_gap : mixed contact false true false true = 1 := by
  norm_num [mixed,contact]

theorem contact_active : Active contact := by
  exact ⟨false,true,false,true,by rw [contact_gap]; norm_num⟩

theorem contact_fails : ¬Compatible contact contact 1 2 := by
  rw [selection false false (fun _ _ _ _ => rfl),or_iff_left (not_not.mpr contact_active)]
  norm_num

theorem wrapped : Chart contact contact 1 2 (2*Real.pi) (fun _ _ => 1) := by
  have zero : wave 0 (2*Real.pi) = 1 := by simp [wave]
  have one : wave 1 (2*Real.pi) = 1 := by
    unfold wave
    push_cast
    rw [show (-1:ℂ) * (2 * Real.pi) * I = -(2 * Real.pi * I) by ring,
      Complex.exp_neg,Complex.exp_two_pi_mul_I]
    norm_num
  have two : wave 2 (2*Real.pi) = 1 := by
    simpa [show (1:ℝ)+1 = 2 by norm_num,one] using add 1 1 (2*Real.pi)
  have neg (v : ℝ) (p : wave v (2*Real.pi) = 1) : wave (-v) (2*Real.pi) = 1 := by
    simpa [p,zero] using (add v (-v) (2*Real.pi)).symm
  refine ⟨by simp,?_,?_⟩
  · intro x z y
    cases x <;> cases z <;> cases y <;> norm_num [contact,zero,one,neg 1 one]
  · intro x y w
    cases x <;> cases y <;> cases w <;> norm_num [contact,zero,two,neg 2 two]


/-- If the conversion from a shared time increment to each local
time is unknown, only ratios of time gain to action scale agree. -/
theorem time_units {h k r s : ℝ} (hh : 0 < h) (hk : 0 < k)
    (recip : Reciprocal H K) (active : Active H) :
    Compatible H K (r/h) (s/k) ↔ r*k = s*h := by
  obtain ⟨x,z,y,w,ne⟩ := active
  rw [selection x y recip,or_iff_left (not_not.mpr (show Active H from ⟨x,z,y,w,ne⟩)),
      div_eq_div_iff hh.ne' hk.ne']

theorem hidden_units {h k : ℝ} (hh : 0 < h) (hk : 0 < k)
    (recip : Reciprocal H K) (active : Active H) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ Compatible H K (r/h) (s/k) :=
  ⟨h,k,hh,hk,(time_units hh hk recip active).mpr (mul_comm h k)⟩

/- Networks can have different underlying label spaces at every site.
Edges describe calibrated, nonseparable reciprocal comparisons.
No vertex is assumed to have a calibrated value of its own. -/
variable {V : Type*} (D : V → Type*) (edges : V → V → Prop)
  (L R : ∀ i j, D i → D j → ℝ)

def Network (f : V → ℝ) :=
  ∀ i j, edges i j → Compatible (L i j) (R i j) (f i) (f j)

theorem transport (pair : ∀ i j, edges i j → Reciprocal (L i j) (R i j))
  (live : ∀ i j, edges i j → Active (L i j))
    (f : V → ℝ) :
    Network D edges L R f ↔ ∀ i j, Relation.ReflTransGen edges i j → f i = f j := by
  constructor
  · intro net i j path
    induction path with
    | refl => rfl
    | @tail j k _ e ih =>
      have h := live j k e
      obtain ⟨x,z,y,w,ne⟩ := h
      have v := (selection x y (pair j k e)).mp (net j k e)
      exact ih.trans (v.resolve_right (not_not.mpr ⟨x,z,y,w,ne⟩))
  · intro same i j e
    rw [same i j (Relation.ReflTransGen.single e)]
    obtain ⟨x,_,y,_,_⟩ := live i j e
    exact free x y (pair i j e) _

theorem connected (pair : ∀ i j, edges i j → Reciprocal (L i j) (R i j))
  (live : ∀ i j, edges i j → Active (L i j))
    (ref : V) (reach : ∀ j, Relation.ReflTransGen edges ref j)
    (f : V → ℝ) : Network D edges L R f ↔ ∀ j, f j = f ref := by
  rw [transport D edges L R pair live]
  exact ⟨fun h j => (h ref j (reach j)).symm,fun h i j _ => (h i).trans (h j).symm⟩

theorem components (pair : ∀ i j, edges i j → Reciprocal (L i j) (R i j))
  (live : ∀ i j, edges i j → Active (L i j))
    {C : Type*} (label : V → C)
    (separate : ∀ i j, edges i j → label i = label j) (g : C → ℝ) :
    Network D edges L R (fun i => g (label i)) := by
  rw [transport D edges L R pair live]
  intro i j path
  induction path with
  | refl => rfl
  | @tail j k _ e ih => exact ih.trans (congrArg g (separate j k e))


/-- If the energy gaps match, the global energy is unique up to a
single additive zero. -/
theorem origin {E F : X → Y → ℝ} (e : Energy H K E) (f : Energy H K F)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) : E x y - F x y = E x₀ y₀ - F x₀ y₀ := by
  linarith [e.1 x₀ x y, e.2 x₀ y₀ y, f.1 x₀ x y, f.2 x₀ y₀ y]

/-- At the shared scale the joint generator is simply the physical
energy multiplied by that scale. It works for every time, including
times outside the short interval used to establish compatibility. -/
theorem physical {E : X → Y → ℝ} (e : Energy H K E) (a t : ℝ) :
    Chart H K a a t (fun x y => wave (a*E x y) t) := by
  refine ⟨fun _ _ => unit _ _,?_,?_⟩
  · intro x z y
    rw [← add,← e.1 x z y, mul_sub,sub_add_cancel]
  · intro x y w
    rw [← add,← e.2 x y w, mul_sub,sub_add_cancel]

def evolve (E : X → Y → ℝ) (a t : ℝ) (ψ : X → Y → ℂ) (x : X) (y : Y) :=
  wave (a*E x y) t * ψ x y

theorem dynamics (E : X → Y → ℝ) (a t : ℝ) (ψ : X → Y → ℂ) (x : X) (y : Y) :
    HasDerivAt (fun s => evolve E a s ψ x y)
      (-I * ((a*E x y : ℝ) : ℂ) * evolve E a t ψ x y) t := by
  simpa only [evolve,mul_assoc] using (schrodinger (a*E x y) t).mul_const (ψ x y)

theorem conserved [Fintype X] [Fintype Y] (E : X → Y → ℝ) (a t : ℝ)
    (ψ : X → Y → ℂ) :
    (∑ x, ∑ y, ‖evolve E a t ψ x y‖^2 * E x y) = ∑ x, ∑ y, ‖ψ x y‖^2 * E x y := by
  simp only [evolve,norm_mul,unit,one_mul]

theorem signed {E : X → Y → ℝ} (e : Energy H K E) (live : Active H) :
    ∃ x z y w, 0 < mixed E x z y w := by
  obtain ⟨x,z,y,w,ne⟩ := live
  have shift : mixed E x z y w = mixed H x z y w := by rw [mixed,mixed,e.1,e.1]
  rcases ne.lt_or_gt with neg | pos
  · refine ⟨z,x,y,w,?_⟩
    unfold mixed at *
    linarith
  · exact ⟨x,z,y,w,shift.symm ▸ pos⟩

/-- A nonzero reciprocal interaction admits a joint generator and a
positive-time entanglement test for every common positive inverse scale. -/
theorem joint (recip : Reciprocal H K) (live : Active H) (ha : 0 < a) :
    ∃ E, Energy H K E ∧
      (∀ t, Chart H K a a t (fun x y => wave (a*E x y) t)) ∧
      ∀ (L : X → ℂ) (R : Y → ℂ), (∀ i, L i ≠ 0) → (∀ j, R j ≠ 0) →
        ∃ t : ℝ, 0 < t ∧ ¬Product (evolve E a t (fun x y => L x * R y)) := by
  have active := live
  obtain ⟨x,_,y,_,_⟩ := active
  obtain ⟨E,e⟩ := (reciprocity x y).mp recip
  obtain ⟨i,j,k,l,p⟩ := signed e live
  exact ⟨E,e,physical e a,entangle E ha p⟩

end QuantumScale
