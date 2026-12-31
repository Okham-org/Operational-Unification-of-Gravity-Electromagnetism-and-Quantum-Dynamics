import NewtonBridge

/- Calibration by a spatially resolved transverse mode at r = 1.
   Calibrations are SI postulates. The field and exchange checks can
   be performed before imposing a gravitational equation. -/
noncomputable section
namespace FieldCalibration
open FreePhase (Path Init Flow)
open scoped Topology

variable {γ : Path} {κ K Q L m g d τ c k A I G χ ε ε₀ μ₀ B E uB uE W : ℝ}

/-- The two independent SI normalizations of the field and the
    reduced source at the preparation of FreePhase.Init. -/
def mode (K Q I uB uE : ℝ) : Prop :=
  uB = I*K/2 ∧ uE = I*Q^2/2

def localI (c k uB : ℝ) := 2*uB/(c^2*k^2)
def localG (c k χ uB : ℝ) := c^4*k^2*χ/(16*Real.pi*uB)

/-- Magnetic and electric magnitudes in a transverse spatial mode.
    B² = k² A² and E² = Q² A² are field identification hypotheses. -/
theorem maxwell (vacuum : ε₀*μ₀*c^2 = 1)
    (mag : B^2 = k^2*A^2) (ele : E^2 = Q^2*A^2)
    (hb : uB = B^2/(2*μ₀)) (he : uE = ε₀*E^2/2) :
    mode (c^2*k^2) Q (ε₀*A^2) uB uE := by
  have hn : μ₀ ≠ 0 := by
    intro z
    simp [z] at vacuum
  rw [mode,hb,mag,he,ele]
  constructor
  · field_simp
    linear_combination -A^2*k^2*vacuum
  · ring

theorem magnetic (hc : 0 < c) (hk : k ≠ 0) :
    uB = I*(c^2*k^2)/2 ↔ I = localI c k uB := by
  rw [localI]
  field_simp
  constructor <;> intro e <;> linarith only [e]

/-- Initial total energy density for twelve independent copies. -/
theorem sectors (i : Init γ Q L) (e : mode K Q (ε*τ) uB uE) :
    ε*ScaleBalance.rho γ K m g τ 0 = 12*(uB+uE) := by
  rw [NewtonBridge.initial_density i,e.1,e.2]
  ring

theorem recover (hc : 0 < c) (hk : k ≠ 0) (hb : 0 < uB)
    (mag : uB = I*(c^2*k^2)/2) :
    NewtonBridge.fit c G I χ ↔ G = localG c k χ uB := by
  rw [(magnetic hc hk).mp mag,NewtonBridge.fit,localI,localG]
  field_simp
  constructor <;> intro e <;> linarith only [e]

/-- One measured mode and the initial constraint suffice to identify G
    in the stated flat Friedmann model with twelve independent copies. -/
theorem from_readings (hc : 0 < c) (hk : k ≠ 0) (hb : 0 < uB) (hq : Q ≠ 0)
    (i : Init γ Q L) (e : mode (c^2*k^2) Q (ε*τ) uB uE)
    {o : LocalScale.Readings} (h : LocalScale.Ratios o (c^2*k^2) m g d Q L)
    (con : L^2=2*κ*τ*(c^2*k^2+Q^2)) :
    3*c^2*L^2=8*Real.pi*G*(ε*ScaleBalance.rho γ (c^2*k^2) m g τ 0) ↔
      G = localG c k (LocalScale.chi o) uB := by
  have hn : c^2*k^2+Q^2 ≠ 0 := by positivity
  have ch : LocalScale.chi o = κ*τ := by
    have eq : 1+c^2*k^2/Q^2=(c^2*k^2+Q^2)/Q^2 := by field_simp; ring
    rw [LocalScale.chi,h.x,h.h,eq,div_pow,con]
    field_simp
  rw [NewtonBridge.initial_density i,ch,NewtonBridge.friedmann hn con,recover hc hk hb e.1]

/-- A spatial calibration fixes the absolute field coefficient but does
    not use the matter density. Test both parts before fitting G. -/
theorem electric_test (hK : 0 < K) (hq : Q ≠ 0) (hb : 0 < uB)
    {o : LocalScale.Readings} (h : LocalScale.Ratios o K m g d Q L) :
    (∃! I, 0 < I ∧ mode K Q I uB uE) ↔ uB = LocalScale.X o * uE := by
  rw [h.x]
  constructor
  · rintro ⟨J,⟨_,e⟩,_⟩
    rw [e.1,e.2]
    field_simp
  · intro test
    refine ⟨2*uB/K, ⟨by positivity,?_,?_⟩,?_⟩
    · field_simp
    · rw [test]
      field_simp
    · rintro J ⟨_,f⟩
      rw [f.1]
      field_simp

/-- Scaled physical spin energy per sector, including the interaction once. -/
def spin (γ : Path) (m g ε t : ℝ) :=
  ε*(m*γ.r t*γ.z t+g*FreePhase.U γ t)

theorem spin_work (i : Init γ Q L) (f : Flow K κ m g d γ 0) :
    HasDerivAt (spin γ m g ε) (ε*g*Q) 0 := by
  have hd := ((((f.dr.const_mul m).mul f.dz).add
    (((f.dx.mul f.du).add (f.dy.mul f.dv)).const_mul g)).const_mul ε)
  apply hd.congr_deriv
  simp only [i.r0,i.z0,i.x0,i.y0,i.p0,i.q0,i.u0,i.v0]
  ring

/-- Work per unit y, expressed as a ratio to make the common clock cancel. -/
theorem displacement (i : Init γ Q L) (f : Flow K κ m g d γ 0) (hq : Q ≠ 0)
    (hg : g = τ*d) {φ : ℝ → ℝ} {a : ℝ} (t : HasDerivAt φ a 0)
    (h0 : φ 0 = 0) (ha : a ≠ 0) :
    deriv (spin γ m g ε ∘ φ) 0 / deriv (γ.y ∘ φ) 0 = (ε*τ)*d := by
  have hd : HasDerivAt (spin γ m g ε) (ε*g*Q) (φ 0) := by
    rw [h0]
    exact spin_work i f
  have hy : HasDerivAt γ.y Q (φ 0) := by rw [h0,← i.q0]; exact f.dy
  rw [(hd.comp 0 t).deriv,(hy.comp 0 t).deriv,hg]
  field_simp

theorem work_test (hq : Q ≠ 0)
    {o : LocalScale.Readings} (h : LocalScale.Ratios o K m g d Q L)
    (e : mode K Q I uB uE) (w : W=I*d) :
    W=2*uE*LocalScale.D o ∧ LocalScale.X o*W=2*uB*LocalScale.D o := by
  rw [w,e.1,e.2,h.d0,h.x]
  constructor <;> field_simp

/-- A work measurement per unit y replaces the magnetic energy reading. -/
theorem work_inverse (hc : 0 < c) (hk : k ≠ 0) (hd : 0 < d) (hq : Q ≠ 0)
    {o : LocalScale.Readings} (h : LocalScale.Ratios o (c^2*k^2) m g d Q L)
    (hi : 0 < I) (w : W=I*d) :
    I = W*LocalScale.X o/(c^2*k^2*LocalScale.D o) ∧
    (NewtonBridge.fit c G I χ ↔
      G=c^4*k^2*χ*LocalScale.D o/(8*Real.pi*W*LocalScale.X o)) := by
  rw [h.x,h.d0,w,NewtonBridge.fit]
  constructor
  · field_simp
  · field_simp
    constructor <;> intro e <;> linarith only [e]

/-- At fixed spatial phase, v = 1 and q = Q for the specified preparation.
    The two functions are the transverse comoving potential components. -/
def ax (A θ : ℝ) (γ : Path) (t : ℝ) :=
  A * (γ.x t * Real.cos θ + γ.y t * Real.sin θ)
def ay (A θ : ℝ) (γ : Path) (t : ℝ) :=
  A * (-γ.x t * Real.sin θ + γ.y t * Real.cos θ)

theorem electric_square (i : Init γ Q L) (f : Flow K κ m g d γ 0) (A θ : ℝ) :
    (-deriv (ax A θ γ) 0)^2 + (-deriv (ay A θ γ) 0)^2 = Q^2*A^2 := by
  have x := (((f.dx.mul_const (Real.cos θ)).add (f.dy.mul_const (Real.sin θ))).const_mul A).deriv
  have y := (((f.dx.neg.mul_const (Real.sin θ)).add (f.dy.mul_const (Real.cos θ))).const_mul A).deriv
  unfold ax ay
  simp only [Pi.add_apply,Pi.neg_apply] at x y
  rw [x,y,i.p0,i.q0]
  linear_combination A^2*Q^2*Real.sin_sq_add_cos_sq θ

theorem magnetic_square (i : Init γ Q L) (A θ k s : ℝ) :
    (-deriv (fun j => ay A (k*j+θ) γ 0) s)^2 +
    (deriv (fun j => ax A (k*j+θ) γ 0) s)^2 = k^2*A^2 := by
  have f : HasDerivAt (fun j => k*j+θ) k s := by
    simpa using ((hasDerivAt_id' s).const_mul k).add_const θ
  have x := (f.cos.const_mul A).deriv
  have y := ((f.sin.neg).const_mul A).deriv
  simp only [Pi.neg_apply] at y
  simp only [ax,ay,i.x0,i.y0,one_mul,zero_mul,add_zero,neg_mul]
  rw [x,y]
  linear_combination A^2*k^2*Real.sin_sq_add_cos_sq (k*s+θ)

end FieldCalibration
