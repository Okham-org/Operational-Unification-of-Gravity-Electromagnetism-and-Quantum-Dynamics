import PacketResponse

/-!
# Eliminating a linear field by reversible loading

S, F and D are arbitrary real vector spaces of sources, fields and equation
data. D can include both interior and boundary equations. A fixed background
is allowed. Existence and uniqueness of the solution are inputs, as are the
linear operator, additive source map and local work law. No polynomial form
for the stored energy or restriction on the dimension is imposed.

The work law refers to continuous loading along lines in source space.
A conservative energy forces reciprocity. Conversely reciprocity allows
the construction of such an energy, unique up to an additive constant.
The clock application then uses an additional marginal calibration.
-/

noncomputable section
namespace FieldComposition

structure System (S F D : Type*) [AddCommGroup S] [Module ℝ S]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup D] [Module ℝ D] where
  operator : F →ₗ[ℝ] D
  source : S →ₗ[ℝ] D
  fixed : D
  field : S → F
  solves : ∀ q, operator (field q) = fixed + source q
  unique : ∀ q f, operator f = fixed + source q → f = field q
  bare : S →ₗ[ℝ] ℝ
  pairing : S →ₗ[ℝ] F →ₗ[ℝ] ℝ

variable {S F D : Type*} [AddCommGroup S] [Module ℝ S]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup D] [Module ℝ D]
    (m : System S F D) {U : S → ℝ}

/-- Superposition applies to changes of the field even when the background
field at zero source is nonzero. -/
theorem affine (q x : S) (t : ℝ) :
    m.field (q + t • x) = m.field q + t • (m.field x - m.field 0) := by
  symm
  apply m.unique
  rw [map_add, map_smul, map_sub, m.solves, m.solves, m.solves, map_zero,
    add_zero, add_sub_cancel_left, map_add, map_smul, add_assoc]

/-- The linear solution operator is derived on the space of sources. -/
def response : S →ₗ[ℝ] F where
  toFun x := m.field x - m.field 0
  map_add' x y := by
    have d := affine m x y 1
    rw [one_smul, one_smul] at d
    rw [d]
    abel
  map_smul' t x := by
    have d := affine m 0 x t
    rw [zero_add] at d
    rw [d, add_sub_cancel_left]
    rfl

/-- B(x,y) is the marginal work on x induced by the field increment of y. -/
def B : S →ₗ[ℝ] S →ₗ[ℝ] ℝ where
  toFun x := (m.pairing x).comp (response m)
  map_add' x y := by ext z; simp
  map_smul' t x := by ext z; simp

def marginal (q x : S) := m.bare x + m.pairing x (m.field q)

theorem shift (q x y : S) (t : ℝ) :
    marginal m (q + t • y) x = marginal m q x + t * B m x y := by
  unfold marginal
  rw [affine, map_add, map_smul, smul_eq_mul, ← add_assoc]
  rfl

/-- Infinitesimal source work, supplied independently of the shape of U. -/
def Work (U : S → ℝ) : Prop :=
  ∀ q x : S, ∀ t : ℝ, HasDerivAt (fun s : ℝ => U (q + s • x))
    (marginal m (q + t • x) x) t

/-- Integrating the now affine marginal cost along one loading segment
produces the self-interaction factor 1/2. -/
theorem segment (w : Work m U) (q x : S) :
    U (q + x) - U q = marginal m q x + B m x x / 2 := by
  let G (t : ℝ) := U (q + t • x) - (marginal m q x * t + B m x x * t ^ 2 / 2)
  have dz (t : ℝ) : HasDerivAt G 0 t := by
    have h := hasDerivAt_id' t
    have d := (w q x t).fun_sub ((h.const_mul (marginal m q x)).fun_add
      (((h.fun_pow 2).const_mul (B m x x)).div_const 2))
    convert d using 1
    rw [shift]
    norm_num
    ring
  have eq := is_const_of_deriv_eq_zero (fun t => (dz t).differentiableAt)
    (fun t => (dz t).deriv) 1 0
  simp [G] at eq
  linarith

theorem eliminated (w : Work m U) (x : S) :
    U x = U 0 + marginal m 0 x + B m x x / 2 := by
  have h := segment m w 0 x
  rw [zero_add] at h
  linarith

/-- The two sources x,y need not be proportional, spatially separated,
of the same species, or orthogonal. -/
def mixed (U : S → ℝ) (q x y : S) :=
  (U (q + x + y) - U (q + x)) - (U (q + y) - U q)

theorem interaction (w : Work m U) (q x y : S) :
    mixed U q x y = B m y x := by
  have d := shift m q y x 1
  rw [one_smul, one_mul] at d
  rw [mixed, segment m w, segment m w, d]
  ring

theorem no_third (w : Work m U) (q x y z : S) :
    mixed U (q + z) x y - mixed U q x y = 0 := by
  rw [interaction m w, interaction m w, sub_self]

theorem reciprocity (w : Work m U) (x y : S) :
    B m x y = B m y x := by
  rw [← interaction m w 0 y x, ← interaction m w 0 x y]
  simp only [mixed, zero_add, add_comm y x]
  ring

/-- A candidate energy constructed *after* solving the field. -/
def potential (c : ℝ) (x : S) := c + marginal m 0 x + B m x x / 2

theorem construct (sym : ∀ x y, B m x y = B m y x) (c : ℝ) :
    Work m (potential m c) := by
  intro q x t
  have id (s : ℝ) :
      potential m c (q + s • x) =
        potential m c q + (marginal m q x * s + B m x x * s ^ 2 / 2) := by
    have d := shift m 0 x q 1
    rw [one_smul, one_mul, zero_add] at d
    rw [d]
    unfold potential marginal
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [sym q x]
    ring
  simp_rw [id]
  have h := hasDerivAt_id' t
  have d := ((h.const_mul (marginal m q x)).fun_add
    (((h.fun_pow 2).const_mul (B m x x)).div_const 2)).const_add (potential m c q)
  convert d using 1
  rw [shift]
  norm_num
  ring

/-- Reciprocity is equivalent to conservative work under this model.
Fixing the energy at zero removes the additive ambiguity. -/
theorem conservative_iff (c : ℝ) :
    (∃! U : S → ℝ, Work m U ∧ U 0 = c) ↔ ∀ x y, B m x y = B m y x := by
  constructor
  · rintro ⟨U, ⟨w,_⟩, _⟩
    exact reciprocity m w
  · intro sym
    refine ⟨potential m c, ⟨construct m sym c, by simp [potential, marginal]⟩, ?_⟩
    rintro U ⟨w, h⟩
    funext x
    rw [eliminated m w x, h]
    rfl

/-- For changes about the fixed background the boundary data cancel. -/
theorem increment_equation (x : S) :
    m.operator (response m x) = m.source x := by
  change m.operator (m.field x - m.field 0) = m.source x
  rw [map_sub, m.solves, m.solves, map_zero, add_zero, add_sub_cancel_left]

/-- A sufficient physical condition acts *before* eliminating the field.
Let V consist of admissible field variations (e.g. zero boundary values).
When the operator tested against such variations is symmetric and the
source couples through the same test, the induced response is reciprocal.
No inverse operator, energy, or source-space reciprocity is supplied. -/
theorem symmetric_field (V : Submodule ℝ F) (test : D →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (admissible : ∀ x, response m x ∈ V)
    (sym : ∀ u ∈ V, ∀ v ∈ V, test (m.operator u) v = test (m.operator v) u)
    (coupled : ∀ x, ∀ u ∈ V, m.pairing x u = test (m.source x) u) :
    ∀ x y, B m x y = B m y x := by
  intro x y
  change m.pairing x (response m y) = m.pairing y (response m x)
  rw [coupled x _ (admissible y), coupled y _ (admissible x),
    ← increment_equation m x, ← increment_equation m y]
  exact sym _ (admissible x) _ (admissible y)

/-- Restrict to a physical loading channel through an arbitrary fixed
background. The measurable coefficient is B(x,x) in this channel. -/
def channel (U : S → ℝ) (q x : S) (t : ℝ) := U (q + t • x)

theorem packet (w : Work m U) (q x : S) (t u v : ℝ) :
    PacketResponse.pair (channel U q x) t u v = B m x x * u * v := by
  have d := interaction m w (q + t • x) (u • x) (v • x)
  simp only [PacketResponse.pair, channel, add_smul, ← add_assoc]
  unfold mixed at d
  rw [d]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem pairwise (w : Work m U) (q x : S) (H : ℝ) :
    PacketResponse.Pairwise (channel U q x) H := by
  intro t u v _ _ _ _
  rw [packet m w, packet m w]

/-- If the marginal cost is a positive clock rate, it satisfies the
squared-clock law. This interpretation is extra physical information. -/
theorem clock (w : Work m U) (q x : S) {H : ℝ} (width : 0 < H)
    (N : ℝ → ℝ) (cal : ∀ t, ResponseLaw.inside H t →
      N t = marginal m (q + t • x) x)
    (pos : ∀ t, ResponseLaw.inside H t → 0 < N t) :
    PacketResponse.Calibration (channel U q x) N H ∧
    PacketResponse.Square (channel U q x) N H (B m x x) := by
  have c : PacketResponse.Calibration (channel U q x) N H := by
    refine ⟨width, pos, ?_⟩
    intro t ht
    rw [cal t ht]
    exact w q x t
  refine ⟨c, PacketResponse.square_of_local c ?_⟩
  intro t ht
  rw [cal t ht, cal 0 ⟨le_rfl, width.le⟩, shift, zero_smul, add_zero]
  ring

/-! ## A solvable boundary model and a failure of superposition

Two unknowns (u,v) obey u - v = q and v = b. Here u is the field at the
source, v a boundary value. The same linear operator has a unique solution
at every load even when a controller changes b with q.
-/

def boundaryOperator : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

theorem boundary_solve (q b : ℝ) (p : ℝ × ℝ) :
    boundaryOperator p = (q,b) ↔ p = (q + b,b) := by
  change (p.1 - p.2, p.2) = (q, b) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h, r⟩
    exact Prod.ext (show p.1 = q + b by linarith) r
  · rintro rfl
    simp

def fixedBoundary (b k : ℝ) : System ℝ (ℝ × ℝ) (ℝ × ℝ) where
  operator := boundaryOperator
  source := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod 0
  fixed := (0, b)
  field q := (q + b, b)
  solves q := by
    simpa using (boundary_solve q b (q + b,b)).mpr rfl
  unique q p h := by
    apply (boundary_solve q b p).mp
    simpa using h
  bare := LinearMap.id
  pairing := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (k • LinearMap.fst ℝ ℝ ℝ)

theorem fixed_response (b k x y : ℝ) :
    B (fixedBoundary b k) x y = k * x * y := by
  change x * (k * ((y + b) - (0 + b))) = _
  ring

/-- The resulting energy comes from solving and loading the field, for
either sign of the coupling. -/
theorem fixed_work (b k : ℝ) :
    Work (fixedBoundary b k) (fun q => (1 + k*b)*q + k*q^2/2) := by
  have sym : ∀ x y, B (fixedBoundary b k) x y = B (fixedBoundary b k) y x := by
    intro x y
    rw [fixed_response, fixed_response]
    ring
  have eq : potential (fixedBoundary b k) 0 = fun q => (1 + k*b)*q + k*q^2/2 := by
    funext q
    rw [potential, fixed_response]
    change 0 + (q + q * (k * (0 + b))) + k*q*q/2 = _
    ring
  rw [← eq]
  exact construct _ sym 0

/-- Change only the boundary command to b(q)=q². Keep the same operator,
the same source q and the same marginal reading 1+u as at k=1. Each static
problem is still uniquely solved. The resulting work has a nonzero third
difference and a positive marginal clock. -/
theorem moving_boundary :
    let V := fun q : ℝ => q + q^2/2 + q^3/3
    let field := fun q : ℝ => (q + q^2, q^2)
    (∀ q p, boundaryOperator p = (q, q^2) ↔ p = field q) ∧
    PacketResponse.Calibration V (fun q => 1 + (field q).1) 3 ∧
    PacketResponse.third V 1 = 2 ∧ ¬ PacketResponse.Pairwise V 3 := by
  intro V field
  have d : PacketResponse.third V 1 = 2 := by norm_num [PacketResponse.third, V]
  refine ⟨fun q => boundary_solve q (q^2), ⟨by norm_num, ?_, ?_⟩, d, ?_⟩
  · intro q hq
    have h := hq.1
    change 0 < 1 + (q + q^2)
    positivity
  · intro q _
    have h := hasDerivAt_id' q
    have g := (h.fun_add ((h.fun_pow 2).div_const 2)).fun_add ((h.fun_pow 3).div_const 3)
    convert g using 1
    norm_num [field]
    ring
  · intro p
    have z := PacketResponse.vanishing p (x := 1) (by norm_num) (by norm_num)
    linarith

end FieldComposition
