import ExchangeSpan

/-!
Conformal FLRW component test from §§17.16–17.18. Each component of ρ and P
is the physical density or pressure times r⁴. A fixed real linear map g
weights the sectors in both Einstein components. Its entries may differ.
The metric equation, source split and conformal normalization are inputs.

B and C account for extra density and pressure in the *weighted* equations,
or for defects in satisfying those equations. Their interpretation as an
external sector must be supplied by a physical model.
-/
noncomputable section
namespace GeometricBalance
open Filter Topology

variable {ι : Type*}

def residual (r v : ℝ) (ρ P dρ : ι → ℝ) : ι → ℝ :=
  dρ - (v/r) • (ρ - (3:ℝ) • P)

/-- Conversion to physical densities. In the radiation sector this
subtracts the apparent work of the r⁻⁴ dilution. -/
theorem physical {r v ρ dρ P : ℝ} (pos : 0 < r) :
    (dρ*r^4 - ρ*(4*r^3*v))/(r^4)^2 + 3*(v/r)*(ρ/r^4 + P/r^4) =
      (dρ - (v/r)*(ρ - 3*P))/r^4 := by
  field_simp
  ring

/-- Additive part of the trace subtraction. -/
theorem regroup (a b c d : ℝ) :
    (a-b)-(c-d) = (a-c)-(b-d) := by ring

/-- Two component equations at an event and the derivative of the first.
No cancellation of the expansion speed is required at a turning point. -/
theorem with_boundary {g : (ι → ℝ) →ₗ[ℝ] ℝ} {r v a B C dB : ℝ}
    {ρ P dρ : ι → ℝ} (pos : 0 < r)
    (time : 3*v^2 = g ρ + B)
    (space : v^2 - 2*r*a = g P + C)
    (propagation : 6*v*a = g dρ + dB) :
    g (residual r v ρ P dρ) = (v/r)*(B-3*C) - dB := by
  have tr : g ρ - 3*g P = 6*r*a - (B-3*C) := by
    rw [show g ρ = 3*v^2 - B by linarith,
      show 3*g P = 3*(v^2-2*r*a) - 3*C by linarith, regroup]
    ring
  simp only [residual, map_sub, map_smul, smul_eq_mul, tr]
  rw [show g dρ = 6*v*a - dB by linarith]
  field_simp
  ring

theorem balance {g : (ι → ℝ) →ₗ[ℝ] ℝ} {r v a : ℝ}
    {ρ P dρ : ι → ℝ} (pos : 0 < r) (time : 3*v^2 = g ρ)
    (space : v^2 - 2*r*a = g P) (propagation : 6*v*a = g dρ) :
    g (residual r v ρ P dρ) = 0 := by
  simpa using with_boundary (g := g) (B := 0) (C := 0) (dB := 0)
    pos (time.trans (add_zero _).symm) (space.trans (add_zero _).symm)
    (propagation.trans (add_zero _).symm)

/-- A contribution proportional to r⁴ with pressure equal to the negative
density does not change the residual if its physical density is constant. -/
theorem vacuum_term {r v : ℝ} (_pos : 0 < r) (Λ : ℝ) :
    (v/r)*(Λ*r^4 - 3*(-Λ*r^4)) - 4*Λ*r^3*v = 0 := by
  field_simp
  ring

variable [Fintype ι]

/-- Differentiate the constraint in a neighbourhood. Constancy of g is
essential. A varying g would contribute a further derivative term. -/
theorem propagate {g : (ι → ℝ) →ₗ[ℝ] ℝ} {ρ : ℝ → ι → ℝ}
    {v B : ℝ → ℝ} {t a dB : ℝ} {dρ : ι → ℝ}
    (dv : HasDerivAt v a t) (den : HasDerivAt ρ dρ t)
    (ext : HasDerivAt B dB t)
    (time : ∀ᶠ u in 𝓝 t, 3*(v u)^2 = g (ρ u) + B u) :
    6*v t*a = g dρ + dB := by
  have f : HasDerivAt (fun u => g (ρ u)) (g dρ) t :=
    g.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t den
  have h : HasDerivAt (fun u => 3*(v u)^2) (g dρ + dB) t :=
    (f.add ext).congr_of_eventuallyEq time
  have h' := ((dv.fun_pow 2).const_mul 3).unique h
  norm_num at h'
  linarith

theorem flrw {g : (ι → ℝ) →ₗ[ℝ] ℝ} {ρ : ℝ → ι → ℝ}
    {r v : ℝ → ℝ} {t a : ℝ} {dρ P : ι → ℝ}
    (pos : 0 < r t) (dr : HasDerivAt r (v t) t)
    (dv : HasDerivAt v a t) (den : HasDerivAt ρ dρ t)
    (time : ∀ᶠ u in 𝓝 t, 3*(v u)^2 = g (ρ u))
    (space : (v t)^2 - 2*r t*a = g P) :
    g (residual (r t) (deriv r t) (ρ t) P dρ) = 0 := by
  have h := propagate (g := g) dv den (hasDerivAt_const t (0:ℝ))
    (by simpa using time)
  rw [dr.deriv]
  exact balance pos time.self_of_nhds space (by simpa using h)

/-- A source record using only the two independent component equations,
with the time component known in a neighbourhood. -/
def Event (g : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) : Prop :=
  ∃ (r v : ℝ → ℝ) (ρ : ℝ → ι → ℝ) (t a : ℝ) (P dρ : ι → ℝ),
    0 < r t ∧ HasDerivAt r (v t) t ∧ HasDerivAt v a t ∧ HasDerivAt ρ dρ t ∧
    (∀ᶠ u in 𝓝 t, 3*(v u)^2 = g (ρ u)) ∧ (v t)^2 - 2*r t*a = g P ∧
    x = residual (r t) (v t) (ρ t) P dρ

theorem vanishes {g : (ι → ℝ) →ₗ[ℝ] ℝ} {x : ι → ℝ}
    (event : Event g x) : g x = 0 := by
  obtain ⟨r,v,ρ,t,a,P,dρ,hr,dr,dv,den,time,space,rfl⟩ := event
  simpa only [dr.deriv] using flrw hr dr dv den time space

/-- Free signed histories can realize every kernel vector on a constant
scale. Mere existential realizability adds no evidence. The differential
test is informative for specified, independently reconstructed histories. -/
theorem event_iff {g : (ι → ℝ) →ₗ[ℝ] ℝ} {x : ι → ℝ} :
    Event g x ↔ g x = 0 := by
  refine ⟨vanishes, fun h => ?_⟩
  refine ⟨fun _ => 1, fun _ => 0, fun u => u • x, 0, 0, 0, x,
    zero_lt_one, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  · exact Eventually.of_forall fun u => by simp [h]
  · simp
  · simp [residual]

/-- Normalize the actual violation of the Friedmann constraint by r.
This quantity vanishes on an exact closed solution. -/
def defect (g : (ι → ℝ) →ₗ[ℝ] ℝ) (r v : ℝ → ℝ) (ρ : ℝ → ι → ℝ) (t : ℝ) :=
  (3*(v t)^2 - g (ρ t)) / r t

/-- Only the spatial equation is imposed here. The exact differential
of the constraint defect gives the work crossing the temporal endpoints
and an explicit pressure correction. -/
theorem defect_derivative {g : (ι → ℝ) →ₗ[ℝ] ℝ} {ρ : ℝ → ι → ℝ}
    {r v : ℝ → ℝ} {t a C : ℝ} {dρ P : ι → ℝ}
    (pos : 0 < r t) (dr : HasDerivAt r (v t) t)
    (dv : HasDerivAt v a t) (den : HasDerivAt ρ dρ t)
    (space : (v t)^2 - 2*r t*a = g P + C) :
    HasDerivAt (defect g r v ρ)
      (-g (residual (r t) (v t) (ρ t) P dρ) / r t - 3*v t*C/(r t)^2) t := by
  have f : HasDerivAt (fun u => g (ρ u)) (g dρ) t :=
    g.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t den
  apply ((((dv.fun_pow 2).const_mul 3).sub f).div dr pos.ne').congr_deriv
  simp only [residual, map_sub, map_smul, smul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, Pi.sub_apply]
  rw [show g P = (v t)^2 - 2*r t*a - C by linarith]
  field_simp
  ring

/-- The net integral can vanish while internal transfers change sign.
Equal boundary readings alone are weaker than propagation at every time. -/
theorem endpoint {g : (ι → ℝ) →ₗ[ℝ] ℝ} {ρ dρ P : ℝ → ι → ℝ}
    {r v a C : ℝ → ℝ} {l u : ℝ}
    (pos : ∀ t ∈ Set.uIcc l u, 0 < r t)
    (dr : ∀ t ∈ Set.uIcc l u, HasDerivAt r (v t) t)
    (dv : ∀ t ∈ Set.uIcc l u, HasDerivAt v (a t) t)
    (den : ∀ t ∈ Set.uIcc l u, HasDerivAt ρ (dρ t) t)
    (space : ∀ t ∈ Set.uIcc l u, (v t)^2 - 2*r t*a t = g (P t) + C t)
    (int : IntervalIntegrable (fun t =>
      -g (residual (r t) (v t) (ρ t) (P t) (dρ t)) / r t - 3*v t*C t/(r t)^2)
      MeasureTheory.volume l u) :
    (∫ t in l..u, -g (residual (r t) (v t) (ρ t) (P t) (dρ t)) / r t -
      3*v t*C t/(r t)^2) = defect g r v ρ u - defect g r v ρ l := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => defect_derivative (pos t ht) (dr t ht) (dv t ht) (den t ht) (space t ht)) int

/-- A nonnegative density on a fixed scale with zero pressure satisfies
the spatial equation throughout and the time equation at both endpoints.
The intermediate failure and a nonzero initial exchange are visible.
This tests the weaker endpoint specification, not an Einstein solution. -/
theorem endpoints_insufficient :
    let g : (Unit → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj ()
    let r : ℝ → ℝ := fun _ => 1
    let v : ℝ → ℝ := fun _ => 0
    let ρ : ℝ → Unit → ℝ := fun t _ => t*(1-t)
    (∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ g (ρ t)) ∧
    (∀ t, (v t)^2 - 2*r t*deriv v t = g 0) ∧
    defect g r v ρ 0 = 0 ∧ defect g r v ρ 1 = 0 ∧
    defect g r v ρ (1/2) = -1/4 ∧
    g (residual (r 0) (v 0) (ρ 0) 0 (deriv ρ 0)) = 1 := by
  have d : HasDerivAt (fun t : ℝ => fun _ : Unit => t*(1-t))
      (fun _ => 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa using (hasDerivAt_id' (0:ℝ)).fun_mul ((hasDerivAt_id' (0:ℝ)).const_sub 1)
  dsimp only
  refine ⟨fun t ht => mul_nonneg ht.1 (sub_nonneg.mpr ht.2), ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [defect, residual, d.deriv]

variable [DecidableEq ι]

theorem compatible {g : (ι → ℝ) →ₗ[ℝ] ℝ} {S : Set (ι → ℝ)}
    (pos : ∀ i, 0 < g (ExchangeSpan.unit i))
    (events : ∀ x ∈ S, Event g x) : ExchangeSpan.Compatible S g :=
  ⟨pos, fun x hx => vanishes (events x hx)⟩

theorem common {g : (ι → ℝ) →ₗ[ℝ] ℝ} {S : Set (ι → ℝ)}
    (pos : ∀ i, 0 < g (ExchangeSpan.unit i))
    (events : ∀ x ∈ S, Event g x) {i j : ι}
    (span : ExchangeSpan.unit i - ExchangeSpan.unit j ∈ Submodule.span ℝ S) :
    g (ExchangeSpan.unit i) = g (ExchangeSpan.unit j) :=
  ExchangeSpan.forced (compatible pos events) span

end GeometricBalance
