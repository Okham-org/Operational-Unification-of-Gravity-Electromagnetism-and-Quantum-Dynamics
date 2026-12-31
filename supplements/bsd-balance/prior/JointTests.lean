import FluxClosure
import StaticRoute

noncomputable section
namespace JointTests
open FluxPairs

/-- Two consecutive strips fix a rotation. Predict the next signed pair
    with no new scale, pitch, orientation, spin or gravitational input. -/
theorem holdout {A : ℝ → Pair} (sm : ContDiff ℝ 1 A) (p : Pair) (k l d : ℝ)
    (helix : ∀ s, A s = mul (turn (k*s)) p)
    (hn : FluxPairs.sq (flux A l 0 d) ≠ 0) :
    let f := flux A l 0 d
    let g := flux A l d (2*d)
    flux A l (2*d) (3*d) = mul (decode f g) g := by
  intro f g
  let z := turn (k*d)
  have h0 : A 0 = p := by simp [helix,turn,mul]
  have h1 : A d = mul z p := helix d
  have h2 : A (2*d) = mul z (mul z p) := by
    rw [helix,show k*(2*d)=k*d+k*d by ring,add_turn]
  have h3 : A (3*d) = mul z (mul z (mul z p)) := by
    rw [helix,show k*(3*d)=k*d+k*d+k*d by ring,add_turn,add_turn]
  have hf : f = chord p (mul z p) l := by unfold f; rw [endpoints sm,h0,h1]
  have hg : g = chord (mul z p) (mul z (mul z p)) l := by
    unfold g; rw [endpoints sm,h1,h2]
  have rg : g = mul f z := by
    rw [hg,rotate_strip,← hf]
    ext <;> simp only [mul] <;> ring
  have recZ : decode f g = z := by rw [rg,decode_mul hn]
  rw [endpoints sm,h2,h3,recZ,hg,rotate_strip (mul z p)]

/-- G inferred from an absolute signed transfer between two static states. -/
def clocks (A B ω p q c E : ℝ) : ℝ :=
  c^4*A*(StaticRoute.compact (B/A) (StaticRoute.contrast ω q) -
         StaticRoute.compact (B/A) (StaticRoute.contrast ω p))/E

variable {A B m n ω p q c E G : ℝ}

theorem clocks_iff (hm : 0 < m) (hn : 0 < n) (ha : 2*m < A) (hnA : 2*n < A)
    (hb : A < B) (hw : 0 < ω) (hc : 0 < c) (he : E ≠ 0) (hg : 0 < G)
    (first : StaticRoute.scan A B m ω p) (second : StaticRoute.scan A B n ω q) :
    clocks A B ω p q c E = G ↔ NewtonClock.ledger c G E m n := by
  have aa := (Exterior.domain hm ha).1
  rw [clocks,StaticRoute.compact_eq hm ha hb hw first,
      StaticRoute.compact_eq hn hnA hb hw second,
      NewtonClock.ledger_iff hc hg hm hn,div_eq_iff he]
  rw [show c^4*A*(n/A-m/A)=c^4*(n-m) by field_simp]

theorem flux_fit {d : CrossOrbit.Data} (x : CrossOrbit.Fit d)
    (f g : Pair) (ε₀ l : ℝ) (hx : x.I = FluxClosure.matter ε₀ l f g) :
    FluxClosure.estimate d.c ε₀ l d.chi f g = x.G := by
  rw [FluxClosure.estimate,← hx,← NewtonBridge.calibrated x.hI]
  exact x.friedmann.symm

/-- Compatibility test. The equality between the two data estimates is
    equivalent to the exterior transfer using the cosmological fit's G.
    We do not assume that the two preparations share that coupling. -/
theorem common_iff {d : CrossOrbit.Data} (x : CrossOrbit.Fit d)
    (f g : Pair) (ε₀ l : ℝ) (hx : x.I = FluxClosure.matter ε₀ l f g)
    (hm : 0 < m) (hn : 0 < n) (ha : 2*m < A) (hnA : 2*n < A)
    (hb : A < B) (hw : 0 < ω) (he : E ≠ 0)
    (first : StaticRoute.scan A B m ω p) (second : StaticRoute.scan A B n ω q) :
    clocks A B ω p q d.c E = FluxClosure.estimate d.c ε₀ l d.chi f g ↔
      NewtonClock.ledger d.c x.G E m n := by
  rw [flux_fit x f g ε₀ l hx]
  exact clocks_iff hm hn ha hnA hb hw d.hc he x.hG first second

end JointTests
