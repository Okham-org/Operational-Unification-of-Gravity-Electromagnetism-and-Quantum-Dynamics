import EnergyHistory
import RadiativeBalance

/-! Edges carry no numerical rates. A Planck link must hold on each actual
pair of increments for every common comparison interval. We do not assume
linear counters. Their offsets are arbitrary. -/
noncomputable section
namespace ThermalCounters
open EnergyHistory RadiativeBalance

variable {I : Type*} {b : I} {T ρ : I → ℝ} {a : ℝ} {E : I → I → Prop}

def paired (E : I → I → Prop) (T : I → ℝ) (r : Pairing b) :=
  ∀ u v : ℝ, u < v → ∀ i j, E i j →
    Link (T i) (T j) ((r.count j v - r.count j u) / (r.count i v - r.count i u))

theorem propagate {r : Pairing b} (ht : ∀ i, 0 < T i) (h : paired E T r)
    {i : I} (path : Relation.ReflTransGen E b i) {u v : ℝ} (hu : u < v) :
    (r.count i v - r.count i u) * T i = (v-u) * T b := by
  induction path with
  | refl => rw [r.ref, r.ref]
  | @tail j k _ e ih =>
    have link := (link_iff (ht j) (ht k)).mp (h u v hu j k e)
    have nz := (sub_pos.mpr (r.moves j hu)).ne'
    rw [div_eq_div_iff nz (ht k).ne'] at link
    exact link.trans ((mul_comm _ _).trans ih)

/-- Existence and uniqueness of *increments*, modulo independent clock
origins. Only the topology of the paths is supplied. -/
theorem characterize (ht : ∀ i, 0 < T i) (ha : 0 < a) (eq : ∀ i, ρ i = a*(T i)^4)
    (connected : ∀ i, Relation.ReflTransGen E b i) (r : Pairing b) :
    paired E T r ↔ ∀ u v : ℝ, u < v → ∀ i,
      r.count i v - r.count i u = (v-u) * ratio (ρ b) (ρ i) := by
  have pred (i : I) : ratio (ρ b) (ρ i) = T b / T i := by
    rw [eq b, eq i, density (ht b) (ht i) ha]
  constructor
  · intro h u v hu i
    rw [pred, ← mul_div_assoc, eq_div_iff (ht i).ne']
    exact propagate ht h (connected i) hu
  · intro h u v hu i j _
    rw [link_iff (ht i) (ht j), h u v hu j, h u v hu i, pred, pred]
    field_simp [(sub_pos.mpr hu).ne', (ht b).ne', (ht i).ne', (ht j).ne']

/-- For fixed cell volumes and stationary total cell energies, the same
operational record admits these thermal clocks. Remove mode matching and
there is no unique remote readout, even with those same data. -/
theorem compatible [Fintype I] (H : History I) (V : I → ℝ) (hv : ∀ i, 0 < V i)
    (ht : ∀ i, 0 < T i) (ha : 0 < a)
    (eq : ∀ i u, H.left i u + H.right i u = V i * (a*(T i)^4))
    (connected : ∀ i, Relation.ReflTransGen E b i) :
    ∃ r : Pairing b, paired E T r ∧ ∀ i, DimensionModels.Laws (lab H r i) ∧
      ∀ u v, u < v → EnergyHistory.read r i u v =
        ratio ((H.left b u + H.right b u)/V b) ((H.left i u + H.right i u)/V i) := by
  let P : Operational.Profile b :=
    ⟨fun i => T b / T i, fun i => div_pos (ht b) (ht i), div_self (ht b).ne'⟩
  refine ⟨linear P, ?_, ?_⟩
  · apply (characterize ht ha (ρ := fun i => a*(T i)^4) (fun _ => rfl) connected _).mpr
    intro u v _ i
    rw [density (ht b) (ht i) ha]
    simp only [linear, P]
    ring
  · intro i
    refine ⟨laws H _ _, ?_⟩
    intro u v hu
    rw [measured P i hu, eq, eq, mul_div_cancel_left₀ _ (hv b).ne',
      mul_div_cancel_left₀ _ (hv i).ne', density (ht b) (ht i) ha]

end ThermalCounters
