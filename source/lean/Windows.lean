import Energy

open Finset Filter
open scoped Topology ComplexConjugate
open Okham.Eta Okham.Octahedron
noncomputable section
namespace Window

def pos (s : ℂ) (n : ℕ) := ∑ i ∈ range n, arm s i
def pairMass (s : ℂ) (n : ℕ) := ‖pos s n‖ ^ 2 + ‖pos s (n+1)‖ ^ 2
def mass (s : ℂ) (n : ℕ) := pairMass s n + pairMass (1 - conj s) n
def Small (s : ℂ) : Prop := Tendsto (mass s) atTop (𝓝 0)
def Returns (s : ℂ) : Prop :=
  ∃ K : ℝ, ∀ N : ℕ, ∃ n ≥ N, ((n:ℝ)+1) * mass s n ≤ K
def Blocks (s : ℂ) : Prop :=
  ∃ K : ℝ, ∀ L : ℕ, ∃ N ≥ L, (∑ n ∈ Ico N (2*N), mass s n) ≤ K
def SingleBlocks (s : ℂ) : Prop :=
  ∃ K : ℝ, ∀ L : ℕ, ∃ N ≥ L, (∑ n ∈ Ico N (2*N), pairMass s n) ≤ K

theorem pairSmall {s : ℂ} (h : Closes s) :
    Tendsto (pairMass s) atTop (𝓝 0) := by
  have a : Tendsto (pos s) atTop (𝓝 0) := h
  have b := (tendsto_add_atTop_iff_nat 1).2 a
  unfold pairMass
  simpa [Function.comp_def] using (a.norm.pow 2).add (b.norm.pow 2)

theorem bothSmall {s : ℂ} (h : Closes s) (h' : Closes (1 - conj s)) : Small s := by
  unfold Small mass
  simpa using (pairSmall h).add (pairSmall h')

theorem radPair (s : ℂ) (n : ℕ) : radius s (n+1) ^ 2 ≤ 2 * pairMass s n := by
  have h : ‖pos s (n+1) - pos s n‖ = radius s (n+1) := by
    simp [pos, sum_range_succ, arm, norm_pow, radius]
  rw [← h]
  have h' := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (pos s (n+1)) (pos s n)) 2
  unfold pairMass
  nlinarith [sq_nonneg (‖pos s (n+1)‖ - ‖pos s n‖)]

theorem estimate (s : ℂ) (n : ℕ) :
    scaleEnergy s (n+1) ≤ (806/9) * (((n:ℝ)+1) * mass s n) := by
  rw [scaleEnergy, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he := add_le_add (radPair s n) (radPair (1 - conj s) n)
  have ha := mul_le_mul_of_nonneg_left he (show 0 ≤ ((n:ℝ)+1)/2 by positivity)
  unfold mass
  linarith

theorem uniformOfReturns {s : ℂ} (h : Returns s) : UniformEnergy s := by
  obtain ⟨K,hK⟩ := h
  apply (uniform_energy_iff s).mpr
  apply (z_eq_zero_iff s.re).mp
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((energy_unbounded hn).eventually
    (eventually_gt_atTop ((806/9)*K)))
  obtain ⟨n,hn',hm⟩ := hK N
  exact (not_le_of_gt (hN (n+1) (by omega))) ((estimate s n).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num)))

theorem returnsOfBlocks {s : ℂ} (h : Blocks s) : Returns s := by
  obtain ⟨K,hK⟩ := h
  refine ⟨2*K, fun L => ?_⟩
  obtain ⟨N,hN,hB⟩ := hK (L+1)
  by_contra! hbad
  have hlt : (∑ _n ∈ Ico N (2*N), 2*K) <
      ∑ n ∈ Ico N (2*N), (2*(N:ℝ)) * mass s n := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨N, Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
    intro n hn
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hn
    have hc : (n:ℝ)+1 ≤ 2*(N:ℝ) := by exact_mod_cast (show n+1 ≤ 2*N by omega)
    exact lt_of_lt_of_le (hbad n (by omega)) (mul_le_mul_of_nonneg_right hc (by
      unfold mass pairMass
      positivity))
  rw [← Finset.mul_sum _ _ (2*(N:ℝ)), Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
    show 2*N-N=N by omega] at hlt
  have hscale := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*(N:ℝ) by positivity)
  exact (not_le_of_gt hlt) (le_trans hscale (show 2*(N:ℝ)*K ≤ (N:ℝ)*(2*K) by apply le_of_eq; ring))

theorem rawDecay {s : ℂ} (h : Small s) :
    Tendsto (fun n : ℕ => scaleEnergy s (n+1) / ((n:ℝ)+1)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (show Tendsto (fun n => (806/9) * mass s n) atTop (𝓝 0) from ?_)
  · unfold scaleEnergy; positivity
  · apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    exact (estimate s n).trans (by apply le_of_eq; ring)
  · simpa only [mul_zero] using (show Tendsto (mass s) atTop (𝓝 0) from h).const_mul (806/9)
end Window
