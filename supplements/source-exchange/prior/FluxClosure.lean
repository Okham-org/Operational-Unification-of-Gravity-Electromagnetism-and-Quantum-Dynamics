import FluxPairs
import JointInverse
import CrossOrbit

/- The physical bridge uses the published homogeneous preparation, not a
   static Aharonov–Bohm formula applied to a time-dependent potential.
   All fluxes below are simultaneous on their respective spatial slices. -/
noncomputable section
namespace FluxClosure
open FluxPairs
open scoped Topology
open Filter

def matter (ε₀ l : ℝ) (f g : Pair) : ℝ := ε₀ * area l f g
def estimate (c ε₀ l χ : ℝ) (f g : Pair) : ℝ :=
  NewtonBridge.estimate c (matter ε₀ l f g) χ

theorem explicit_formula {f g : Pair} {c ε₀ l χ : ℝ} (hf : FluxPairs.sq f ≠ 0)
    (hj : gap f g ≠ 0) (he : 0 < ε₀) (hl : 0 < l) :
    estimate c ε₀ l χ f g =
    c^2 * χ * l^2 * gap f g / (8 * Real.pi * ε₀ * (FluxPairs.sq f)^2) := by
  unfold estimate NewtonBridge.estimate matter area
  field_simp

theorem recalibration (c ε₀ l χ s : ℝ) (f g : Pair) (hs : s ≠ 0) :
    estimate c ε₀ l χ (mul (s,0) f) (mul (s,0) g) =
    estimate c ε₀ l χ f g / s^2 := by
  unfold estimate NewtonBridge.estimate matter
  rw [gain f g l s hs]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A charge-based phase record must be independently calibrated and unwrapped.
    No equation of motion for an interferometer is assumed by this conversion. -/
theorem phase_relation {c ε₀ l χ q ħ : ℝ} {f g : Pair}
    (hc : 0 < c) (he : 0 < ε₀) (hl : 0 < l) (hq : q ≠ 0) (hh : 0 < ħ)
    (hf : FluxPairs.sq f ≠ 0) (hj : gap f g ≠ 0) :
    let a := mul (q/ħ,0) f
    let b := mul (q/ħ,0) g
    estimate c ε₀ l χ f g * ħ / (c^3*l^2) =
      (q^2/(4*Real.pi*ε₀*ħ*c)) * χ * gap a b / (2 * (FluxPairs.sq a)^2) := by
  intro a b
  have ha : FluxPairs.sq a = (q/ħ)^2 * FluxPairs.sq f := by
    change FluxPairs.sq (mul (q/ħ,0) f) = _
    rw [sq_mul]
    simp [FluxPairs.sq]
  have hb : gap a b = (q/ħ)^2 * gap f g := by
    dsimp [a,b,gap,FluxPairs.sq,chord,mul]; ring
  rw [explicit_formula hf hj he hl, ha,hb]
  field_simp
  ring

/-- Construct the seven published readings directly from one two-channel
    signed flux history and the two spin histories. All derivatives refer
    to the same instrument coordinate. -/
def readings (F : ℝ → Pair) (u z : ℝ → ℝ) : LocalScale.Readings :=
  let X := fun s => (decode (F 0) (F s)).1
  let Y := fun s => (decode (F 0) (F s)).2
  ⟨deriv (deriv X) 0, deriv Y 0, deriv (deriv Y) 0,
   deriv u 0, deriv (deriv u) 0, deriv z 0, deriv (deriv z) 0⟩

variable {γ : FreePhase.Path} {φ : ℝ → ℝ}
  {Q L K κ m g d a b k c G l h ε₀ ε τ : ℝ}

theorem recovered (F : ℝ → Pair) (hn : FluxPairs.sq (F 0) ≠ 0)
    (transport : ∀ s, F s = mul (F 0) (γ.x (φ s), γ.y (φ s))) :
    readings F (γ.u ∘ φ) (γ.z ∘ φ) = LocalScale.observe γ φ := by
  have inv (s : ℝ) : decode (F 0) (F s) = (γ.x (φ s),γ.y (φ s)) := by
    rw [transport s,decode_mul hn]
  have hX : (fun s => (decode (F 0) (F s)).1) = γ.x ∘ φ :=
    funext fun s => congrArg Prod.fst (inv s)
  have hY : (fun s => (decode (F 0) (F s)).2) = γ.y ∘ φ :=
    funext fun s => congrArg Prod.snd (inv s)
  dsimp only [readings]
  rw [hX,hY]; rfl

/-- A rigid comoving profile in two transverse directions. At preparation
    its spatial phase may be arbitrary. -/
def strip (A : ℝ → ℝ → Pair) (l h s : ℝ) := flux (A s) l 0 h

theorem transport_law (A : ℝ → ℝ → Pair) (sm : ∀ s, ContDiff ℝ 1 (A s))
    (p : Pair) (k l h : ℝ) (i : FreePhase.Init γ Q L) (zero : φ 0 = 0)
    (mode : ∀ s z, A s z = mul (mul (turn (k*z)) p) (γ.x (φ s), γ.y (φ s)))
    (s : ℝ) :
    strip A l h s = mul (strip A l h 0) (γ.x (φ s), γ.y (φ s)) := by
  simp only [strip,endpoints (sm _),mode,zero,i.x0,i.y0]
  rw [linear_strip,linear_strip]
  simp [mul,chord]
  constructor <;> ring

/-- The measured estimator uses neither G, k, sector count, action calibration,
    a separately measured energy density nor the Ricci slope as an input.
    Einstein and the physical normalization remain hypotheses.
    L is the initial expansion, l is the calibrated strip edge. -/
theorem from_flux_and_spin
    (i : FreePhase.Init γ Q L)
    (flow : ∀ᶠ t in 𝓝 (0:ℝ), FreePhase.Flow K κ m g d γ t)
    (e : LocalScale.Retime φ a b) (ha : a ≠ 0) (hq : 0 < Q) (hm : m ≠ 0)
    (hg : 0 < g) (ht : 0 < τ) (hk : κ ≠ 0) (hK : 0 < K)
    (ein : ∀ᶠ t in 𝓝 (0:ℝ), ∀ P : RelEinstein.X, P 0 = t →
      ∀ j, Geometry.einsteinTensor γ.r P j = κ * ScaleBalance.source γ K m g τ P j)
    (p : Pair) (A : ℝ → ℝ → Pair)
    (sm : ∀ s, ContDiff ℝ 1 (A s))
    (mode : ∀ s z, A s z = mul (mul (turn (k*z)) p) (γ.x (φ s), γ.y (φ s)))
    (hn : FluxPairs.sq (strip A l h 0) ≠ 0)
    (hε : 0 < ε) (physical : ε*τ = ε₀ * FluxPairs.sq p) :
    let f := strip A l h
    let g₂ := flux (A 0) l h (2*h)
    let o := readings f (γ.u ∘ φ) (γ.z ∘ φ)
    matter ε₀ l (f 0) g₂ = ε*τ ∧
    (3*c^2*L^2 = 8*Real.pi*G*(ε*ScaleBalance.rho γ K m g τ 0) ↔
      estimate c ε₀ l (LocalScale.chi o) (f 0) g₂ = G) := by
  intro f g₂ o
  have ah (z : ℝ) : A 0 z = mul (turn (k*z)) p := by
    rw [mode,e.zero,i.x0,i.y0]; simp [mul]
  have mat : matter ε₀ l (f 0) g₂ = ε*τ := by
    unfold matter
    rw [show area l (f 0) g₂ = FluxPairs.sq p from
      (helical (sm 0) p k l h ah hn).2.2,physical]
  have read : o = LocalScale.observe γ φ :=
    recovered f hn (transport_law A sm p k l h i e.zero mode)
  have hcon := ((ScaleBalance.tensor_iff i flow hk hq.ne' ht.ne').mp ein).2
  have r := LocalScale.ratios i flow e ha hq.ne' hm hg.ne'
  have kt : K + Q^2 ≠ 0 := by positivity
  have chi : LocalScale.chi o = κ*τ := by
    rw [read,LocalScale.chi,r.h,r.x,div_pow,hcon]
    rw [show 1+K/Q^2=(K+Q^2)/Q^2 by field_simp;ring]
    field_simp
  refine ⟨mat,?_⟩
  rw [NewtonBridge.initial_density i,NewtonBridge.friedmann kt hcon,estimate,
    chi,mat,NewtonBridge.calibrated (mul_pos hε ht)]

/-- Connect both relative routes to the spatial record. Once the matter
    coefficient is fixed, all seven matching equations have at most one fit. -/
theorem joint_unique {d : CrossOrbit.Data} (x y : CrossOrbit.Fit d)
    (f g : Pair) (ε₀ l : ℝ)
    (hx : x.I = matter ε₀ l f g) (hy : y.I = matter ε₀ l f g) : x = y := by
  apply x.one_anchor y
  exact Or.inr (Or.inr (Or.inr (Or.inl (hx.trans hy.symm))))

end FluxClosure

