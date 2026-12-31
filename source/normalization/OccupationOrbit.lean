import JointScale

/-!
Fixed physical units, cell volume, time weight and spatial mode.
Only the occupation count and the physical normalization of the whole
twelve-sector stress change. The same reduced solution serves every count.
The source identification and counted action are explicit assumptions.
-/
noncomputable section
namespace OccupationOrbit
open FreePhase (Path Init Flow)
open RelEinstein (X Tensor)
open scoped Topology
open Filter

variable {N n : ℕ} {γ : Path} {c ħ V τ k K κ Q L m g d ε G χ : ℝ}

def density (ħ V : ℝ) (N : ℕ) := ħ * (N : ℝ) / V
def coupling (c κ ħ V : ℝ) (N : ℕ) :=
  c^2 * κ / (8 * Real.pi * density ħ V N)

theorem positive (hh : 0 < ħ) (hv : 0 < V) (hn : 0 < N) :
    0 < density ħ V N := by unfold density; positivity

theorem counted (hv : 0 < V) (ħ τ : ℝ) (N : ℕ) :
    density ħ V N * V = ħ * (N:ℝ) ∧
    density ħ V N * τ = ActionDensity.weight ħ τ V N := by
  have h : density ħ V N * V = ħ * (N : ℝ) :=
    div_mul_cancel₀ _ hv.ne'
  exact ⟨h, ActionDensity.density hv h τ⟩

theorem match_count (hh : 0 < ħ) (hv : 0 < V) (hn : 0 < N) (c κ τ : ℝ) :
    NewtonBridge.fit c (coupling c κ ħ V N) (ActionDensity.weight ħ τ V N) (κ * τ) := by
  have h := positive hh hv hn
  rw [← (counted hv ħ τ N).2, NewtonBridge.fit, coupling]
  field_simp

theorem replicate (n : ℕ) (c κ ħ V τ : ℝ) (N : ℕ) :
    density ħ V (n * N) = (n:ℝ) * density ħ V N ∧
    ActionDensity.weight ħ τ V (n * N) = (n:ℝ) * ActionDensity.weight ħ τ V N ∧
    coupling c κ ħ V (n * N) = coupling c κ ħ V N / (n:ℝ) := by
  have eq : density ħ V (n * N) = (n:ℝ) * density ħ V N := by
    rw [density,density,Nat.cast_mul]
    ring
  refine ⟨eq,?_,?_⟩
  · rw [ActionDensity.weight,ActionDensity.weight,Nat.cast_mul]
    ring
  · rw [coupling,coupling,eq,div_div]
    ring

/-- In the time convention of the reduced equations this source enters
    c² Einstein = 8πG stress. Comoving density and pressure are ερ/r⁴ and εP/r⁴. -/
def stress (γ : Path) (K m g τ ε : ℝ) : X → Tensor :=
  Geometry.total γ.r (fun t => ε * ScaleBalance.rho γ K m g τ t)
    (fun t => ε * ScaleBalance.pressure γ K g τ t)

theorem factor (γ : Path) (K m g τ ε : ℝ) (P : X) (j : Fin 4 × Fin 4) :
    stress γ K m g τ ε P j = ε * ScaleBalance.source γ K m g τ P j := by
  simp only [stress,ScaleBalance.source,Geometry.total,Geometry.source]
  split_ifs <;> ring

/-- The two sources generally differ. Their gravitational products agree
    at every point, even before imposing evolution. -/
theorem source_orbit (hn : 0 < n) (γ : Path) (K m g τ ε G : ℝ)
    (P : X) (j : Fin 4 × Fin 4) :
    stress γ K m g τ (n * ε) P j = (n:ℝ) * stress γ K m g τ ε P j ∧
    G/(n:ℝ) * stress γ K m g τ (n * ε) P j = G * stress γ K m g τ ε P j := by
  rw [factor,factor]
  constructor
  · ring
  · field_simp

/-- The initial Friedmann match propagates to all tensor components,
    conditional on using the same ε for every sector and event. -/
theorem physical_equation (h : NewtonBridge.fit c G (ε * τ) (κ * τ)) (ht : 0 < τ)
    (P : X) (j : Fin 4 × Fin 4)
    (ein : Geometry.einsteinTensor γ.r P j = κ * ScaleBalance.source γ K m g τ P j) :
    c^2 * Geometry.einsteinTensor γ.r P j = 8*Real.pi*G * stress γ K m g τ ε P j := by
  have hm : c^2 * κ = 8*Real.pi*G*ε := by
    apply mul_right_cancel₀ ht.ne'
    rw [mul_assoc, mul_assoc (8*Real.pi*G)]
    exact h
  rw [ein,factor,← mul_assoc,hm,mul_assoc]

/-- Every fixed normalization gives a covariantly conserved stress on
    the same open neighbourhood of preparation. -/
theorem conservation (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) (h : g = τ*d) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < γ.r t → ∀ P : X, P 0 = t → ∀ ε : ℝ,
      ∀ j, Geometry.divergence γ.r (stress γ K m g τ ε) P j = 0 := by
  have de := ScaleBalance.exchange flow τ
  unfold PhaseResponse.D at de
  filter_upwards [flow,de] with t f ht
  intro hr P hp ε
  subst t
  have dr := (ht.const_mul 12).const_mul ε
  apply (Geometry.conserved_iff _ _ _ _ _ P hr f.dr dr).mpr
  simp only [ScaleBalance.total,ScaleBalance.pressure,h]
  ring

/-- A single local trajectory, metric and clock for every positive integer
    count. All sixteen equations and conservation hold on one interval. -/
theorem family (hh : 0 < ħ) (hv : 0 < V) (ht : 0 < τ) (hk : κ ≠ 0)
    (hq : Q ≠ 0) (h : g = τ*d) (con : L^2 = 2*κ*τ*(K+Q^2)) (c m : ℝ) :
    ∃ γ : Path, Init γ Q L ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      Flow K κ m g d γ t ∧ FreePhase.normSq γ t = 1 ∧ 0 < γ.r t ∧
      ∀ N : ℕ, 0 < N → ∀ P : X, P 0 = t →
      (∀ j, c^2 * Geometry.einsteinTensor γ.r P j =
        8*Real.pi*coupling c κ ħ V N * stress γ K m g τ (density ħ V N) P j) ∧
      (∀ j, Geometry.divergence γ.r (stress γ K m g τ (density ħ V N)) P j = 0) := by
  obtain ⟨γ,i,localSol,_⟩ := FreePhase.realized K κ m g d Q L
  have flow := localSol.mono (fun _ q => q.1)
  have ein := (ScaleBalance.tensor_iff i flow hk hq ht.ne').mpr ⟨h,con⟩
  refine ⟨γ,i,?_⟩
  filter_upwards [localSol,ein,conservation flow h] with t f eq div
  refine ⟨f.1,f.2.1,f.2.2,?_⟩
  intro N hn P hp
  refine ⟨?_,div f.2.2 P hp _⟩
  have fit := match_count hh hv hn c κ τ
  rw [← (counted hv ħ τ N).2] at fit
  exact fun j => physical_equation fit ht P j (eq P hp j)

/-- Once a count is specified the interpretation is unique. Without one,
    the positive alternatives at a single cell are exactly indexed by N. -/
theorem fixed_count (hh : 0 < ħ) (hv : 0 < V) (ht : 0 < τ) (hn : 0 < N) :
    NewtonBridge.fit c G (ActionDensity.weight ħ τ V N) (κ * τ) ↔
      G = coupling c κ ħ V N := by
  have hi : 0 < ActionDensity.weight ħ τ V N := by
    rw [← (counted hv ħ τ N).2]
    exact mul_pos (positive hh hv hn) ht
  rw [NewtonBridge.calibrated hi,
      (NewtonBridge.calibrated hi).mp (match_count hh hv hn c κ τ)]
  exact eq_comm

theorem strength_changes (hc : 0 < c) (hk : 0 < k) (hh : 0 < ħ)
    (hv : 0 < V) (hκ : 0 < κ) (hN : 0 < N) (hn : 1 < n) :
    let a := JointScale.strength c k ħ (coupling c κ ħ V N)
    let b := JointScale.strength c k ħ (coupling c κ ħ V (n * N))
    b = a / (n:ℝ) ∧ 0 < b ∧ b < a := by
  intro a b
  have hn' : (1:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hp := positive hh hv hN
  have ha : 0 < a := by unfold a JointScale.strength coupling; positivity
  have he : b = a / (n:ℝ) := by
    unfold b a JointScale.strength
    rw [(replicate n c κ ħ V 1 N).2.2]
    ring
  rw [he]
  exact ⟨rfl, by positivity, div_lt_self ha hn'⟩

/-- At the prepared event the physical density separates the alternatives.
    No independent knowledge of the density is supplied by the geometry. -/
theorem initial_separates (i : Init γ Q L) (hh : 0 < ħ) (hv : 0 < V)
    (ht : 0 < τ) (hK : 0 < K) (hN : 0 < N) (hn : 1 < n) (m g : ℝ) :
    density ħ V N * ScaleBalance.rho γ K m g τ 0 <
      density ħ V (n * N) * ScaleBalance.rho γ K m g τ 0 := by
  have hn' : (1:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hp := positive hh hv hN
  rw [(replicate n 1 1 ħ V τ N).1,mul_assoc]
  apply lt_mul_of_one_lt_left _ hn'
  rw [NewtonBridge.initial_density i]
  positivity

variable {A B E ε₀ μ₀ uB uE : ℝ}

/-- Vacuum constants stay fixed. A change of physical mode amplitude
    preserves the electromagnetic identifications with the new weight. -/
theorem maxwell_copy (n : ℕ) (vacuum : ε₀*μ₀*c^2 = 1)
    (idA : ε*τ = ε₀*A^2)
    (mag : B^2 = k^2*A^2) (ele : E^2 = Q^2*A^2)
    (hb : uB = B^2/(2*μ₀)) (he : uE = ε₀*E^2/2) :
    let s := Real.sqrt (n:ℝ)
    (n*ε)*τ = ε₀*(s*A)^2 ∧
    (s*B)^2 = k^2*(s*A)^2 ∧ (s*E)^2 = Q^2*(s*A)^2 ∧
    (n:ℝ)*uB = (s*B)^2/(2*μ₀) ∧ (n:ℝ)*uE = ε₀*(s*E)^2/2 ∧
    FieldCalibration.mode (c^2*k^2) Q ((n*ε)*τ) (n*uB) (n*uE) := by
  intro s
  have sq : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have ia : (n*ε)*τ = ε₀*(s*A)^2 := by rw [mul_assoc,idA,mul_pow,sq]; ring
  have ma : (s*B)^2 = k^2*(s*A)^2 := by rw [mul_pow,mag,mul_pow s]; ring
  have el : (s*E)^2 = Q^2*(s*A)^2 := by rw [mul_pow,ele,mul_pow s]; ring
  have mb : (n:ℝ)*uB = (s*B)^2/(2*μ₀) := by rw [hb,mul_pow,sq]; ring
  have me : (n:ℝ)*uE = ε₀*(s*E)^2/2 := by rw [he,mul_pow,sq]; ring
  exact ⟨ia,ma,el,mb,me, by rw [ia]; exact FieldCalibration.maxwell vacuum ma el mb me⟩

/-- A separately measured work channel distinguishes the copies. -/
theorem work_copy (i : Init γ Q L) (f : Flow K κ m g d γ 0) (hq : Q ≠ 0)
    (hg : g = τ*d) {φ : ℝ → ℝ} {a : ℝ} (t : HasDerivAt φ a 0)
    (h0 : φ 0 = 0) (ha : a ≠ 0) (n : ℕ) (ε : ℝ) :
    deriv (FieldCalibration.spin γ m g (n*ε) ∘ φ) 0 / deriv (γ.y ∘ φ) 0 =
      n * ((ε*τ)*d) := by
  rw [FieldCalibration.displacement i f hq hg t h0 ha]
  ring

/-- A unit step in every copy would be inconsistent with n > 1. -/
theorem unit_step (n N : ℕ) : n*(N+1) = n*N+1 ↔ n = 1 := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_left_cancel_iff]

/-- A calibrated linear microscopic response g = eA with fixed e rules out
    the copy when active. This law is an extra hypothesis. -/
theorem fixed_vertex {e : ℝ} (hg : g ≠ 0)
    (first : g = e*A) (second : g = e*(Real.sqrt (n:ℝ) * A)) : n = 1 := by
  have eq : Real.sqrt (n:ℝ) = 1 := by
    apply mul_right_cancel₀ hg
    calc
      Real.sqrt (n:ℝ) * g = e*(Real.sqrt (n:ℝ)*A) := by rw [first]; ring
      _ = 1 * g := by rw [one_mul]; exact second.symm
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ) by positivity)
  rw [eq,one_pow] at sq
  exact_mod_cast sq.symm

/-- The measured dimensionless strength is a product with the count. -/
theorem product_iff (hc : 0 < c) (hk : 0 < k) (hh : 0 < ħ)
    (hv : 0 < V) (ht : 0 < τ) :
    NewtonBridge.fit c G (ActionDensity.weight ħ τ V N) χ ↔
      JointScale.strength c k ħ G * (N:ℝ) = χ * JointScale.cell c k V τ / (8*Real.pi) := by
  rw [ActionDensity.signal_iff hh ht hv,ActionDensity.signal,JointScale.strength,JointScale.cell]
  field_simp
  constructor <;> intro eq <;> linarith only [eq]

/-- For a fixed positive product B the possible strengths B/N have an
    attained maximum and no positive lower bound. -/
theorem envelope {B δ : ℝ} (hb : 0 < B) (hd : 0 < δ) :
    (∀ N : ℕ, 0 < N → B / (N:ℝ) ≤ B) ∧ B / ((1:ℕ):ℝ) = B ∧
      ∃ N : ℕ, 0 < N ∧ 0 < B / (N:ℝ) ∧ B / (N:ℝ) < δ := by
  refine ⟨fun N hn => div_le_self hb.le (by exact_mod_cast hn), by simp, ?_⟩
  obtain ⟨N,h⟩ := exists_nat_gt (B/δ)
  have hp : (0:ℝ) < (N:ℝ) := lt_trans (div_pos hb hd) h
  refine ⟨N, by exact_mod_cast hp, div_pos hb hp, (div_lt_iff₀ hp).mpr ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hd).mp h

/-- A larger but unknown step changes the interpretation of the same
    cell contrast. The one-particle test is recovered at n = 1. -/
theorem step_product {I W U : ℝ} (hc : 0 < c) (ht : 0 < τ) (hv : 0 < V)
    (hu : 0 < U) (hw : 0 < W)
    (first : I = ActionDensity.weight ħ τ V N)
    (second : I = ActionDensity.weight ħ U W (N+n))
    (fit : NewtonBridge.fit c G I χ) (mag : uB = I*(c^2*k^2)/2) :
    let δ := JointScale.cell c k W U - JointScale.cell c k V τ
    JointScale.strength c k ħ G * (n:ℝ) = χ * δ / (8*Real.pi) ∧
      2*uB*δ = ħ*c*k^4*(n:ℝ) := by
  intro δ
  have h := ActionDensity.difference ht hv hu hw first second
  have scaled : I*δ = ħ*k^2*(n:ℝ)/c := by
    by_cases hz : k = 0
    · simp [δ,JointScale.cell,hz]
    have cell : δ = k^2/c * (W/U - V/τ) := by unfold δ JointScale.cell; field_simp
    rw [cell,mul_left_comm I,h]
    ring
  unfold NewtonBridge.fit at fit
  constructor
  · unfold JointScale.strength
    have hs := (eq_div_iff hc.ne').mp scaled
    field_simp
    linear_combination -c*δ*fit - 8*Real.pi*G*hs
  · rw [mag]
    calc
      _ = c^2*k^2*(I*δ) := by ring
      _ = _ := by rw [scaled]; field_simp

end OccupationOrbit
