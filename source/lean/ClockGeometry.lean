import Kernel
import PathWork
import Ground
import ForgetOrigin
import Modes
import FixedProbe

/-!
# Clock measurements and Euclidean dimension

The load domain includes zero. Differentiation there is relative to the
nonnegative orthant. The positive kernel supplies an operational choice
of squared distances. No point coordinates occur in the input.
-/

noncomputable section
namespace GeometryStudy
open Filter Topology ResponseStudy KernelStudy RealizationStudy PathWorkStudy

variable {ι : Type} [Fintype ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
variable (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)

def clocks (E : ι → ℝ) := rates (state L E)
def responseGram (E : ι → ℝ) := gram L E (state L E)

include symm positive

theorem measured [DecidableEq ι] (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) :
    HasFDerivWithinAt (clocks L) (-(responseGram L E).toContinuousLinearMap)
      {B | ∀ i, 0 ≤ B i} E := by
  obtain ⟨U, h, near, diff, _⟩ := equilibrium_response L E (state L E)
    symm positive loads (state_equilibrium L symm positive E loads)
  have he : -(responseGram L E).toContinuousLinearMap =
      susceptibility L E (state L E) := by
    ext v i
    change -(-susceptibility L E (state L E) v i) = _
    rw [neg_neg]
  rw [he]
  refine diff.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with B he hn
    exact congrArg rates (EnvelopeStudy.unique L B _ _ symm positive hn
      (state_equilibrium L symm positive B hn) he)
  · exact congrArg rates h.symm

theorem zero_field [DecidableEq ι] : state L 0 = 0 :=
  EnvelopeStudy.unique L 0 _ _ symm positive (fun _ => le_rfl)
    (state_equilibrium L symm positive 0 (fun _ => le_rfl)) (by simp)

theorem at_rest [DecidableEq ι] (v : ι → ℝ) : L (responseGram L 0 v) = v := by
  rw [responseGram,zero_field L symm positive]
  exact unloaded_inverse L positive v

omit symm in
theorem reconstruct (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (posM : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, x i * M x i)
    (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i)
    (rate : clocks L E = clocks M E) (data : responseGram L E = responseGram M E) :
    L = M :=
  identify L E (state L E) positive loads M (state M E) posM rate data

theorem same_rest_readings [DecidableEq ι] : clocks L 0 = fun _ => 1 := by
  funext i
  simp [clocks,rates,zero_field L symm positive]

theorem fixed_patterns {α : Type} [Fintype α] [DecidableEq α]
    (B : (α → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) :
    IsLeast {n : ℕ | ∃ v : α → EuclideanSpace ℝ (Fin n),
      Fits (FixedProbeStudy.observed B (responseGram L E)) v}
      (Module.finrank ℝ (LinearMap.range B)) :=
  FixedProbeStudy.minimum B _ (gram_symm L E _ positive loads symm)
    (gram_positive L E _ positive loads)

variable [DecidableEq ι]

theorem anchored (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) :
    (∃ v : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)), Fits (responseGram L E) v) ∧
    (∀ (n : ℕ) (v : ι → EuclideanSpace ℝ (Fin n)),
      Fits (responseGram L E) v → Fintype.card ι ≤ n) := by
  obtain ⟨⟨v,h,_⟩,lo⟩ := realization (responseGram L E)
    (gram_symm L E _ positive loads symm) (gram_positive L E _ positive loads)
  exact ⟨⟨v,h⟩,lo⟩

theorem between_sites (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) :
    (∃ v : ι → EuclideanSpace ℝ (Fin (Fintype.card ι - 1)), PairwiseFits (responseGram L E) v) ∧
    (∀ (n : ℕ) (v : ι → EuclideanSpace ℝ (Fin n)),
      PairwiseFits (responseGram L E) v → Fintype.card ι - 1 ≤ n) :=
  ForgetOriginStudy.forget_origin (responseGram L E)
    (gram_symm L E _ positive loads symm) (gram_positive L E _ positive loads)

omit symm positive

variable {V : Type} [Fintype V] [DecidableEq V] (G : SourceStudy.Network V) (b : V)

theorem network_kernel (i j : GroundStudy.Free b) :
    entry (responseGram (GroundStudy.L G b) 0) i j = GroundStudy.kernel G b i j :=
  GroundStudy.unit_solution G b j _
    (at_rest _ (GroundStudy.symm G b) (GroundStudy.positive G b) (Pi.single j 1)) i

theorem network_distance {n : ℕ} (v : GroundStudy.Free b → EuclideanSpace ℝ (Fin n))
    (h : PairwiseFits (responseGram (GroundStudy.L G b) 0) v) (i j : GroundStudy.Free b) :
    ‖v i - v j‖ = Real.sqrt (G.resistance i j) := by
  have eq := h i j
  simp only [network_kernel] at eq
  have en : ‖v i - v j‖^2 = G.resistance i j := by
    linarith only [eq,GroundStudy.distance G b i j]
  rw [← en,Real.sqrt_sq (norm_nonneg _)]

theorem cycle :
    responseGram ModesStudy.operator 0 = ModesStudy.response := by
  apply LinearMap.ext
  intro v
  have h := at_rest _ ModesStudy.operator_symmetric ModesStudy.operator_positive v
  exact (ModesStudy.recover _).symm.trans (congrArg ModesStudy.response h)

end GeometryStudy
end
