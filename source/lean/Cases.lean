import Observable
import Boundary

/-!
# Four clocks at equal total imposed load

The four configurations have the same sum of local loads. This is
a comparison of equilibria. No path, conservation of the minimized
action, or dynamical law for redistribution is assumed.
-/

namespace CasesStudy
noncomputable section
open Real Matrix ReadingStudy ObservableStudy CouplingStudy

abbrev Site := Fin 4

def uniform := coupled Site (1/8)

def minimumAt (L : (Site → ℝ) →ₗ[ℝ] (Site → ℝ)) (E : Site → ℝ) (d : ℕ) :=
  IsLeast {k : ℕ | ∃ v : Site → EuclideanSpace ℝ (Fin k), records (signal L E) v} d

def point : Site → ℝ := ![5/2, 5/2, 5/2, 5/2]
def line : Site → ℝ := ![1, 1, 4, 4]
def plane : Site → ℝ := ![1, 5/2, 5/2, 4]
def volume : Site → ℝ := ![1, 2, 3, 4]

theorem same_total (s : ℝ) :
    (∑ i, (s • point) i) = 10*s ∧ (∑ i, (s • line) i) = 10*s ∧
    (∑ i, (s • plane) i) = 10*s ∧ (∑ i, (s • volume) i) = 10*s := by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [Fin.sum_univ_four, point,line,plane,volume] <;> ring

theorem scaled (s : ℝ) (hs : 0 < s) (F : Site → ℝ) (h : ∀ i, 0 ≤ F i) :
    minimumAt uniform (s • F) (min 3 ((Finset.univ.image F).card - 1)) := by
  have inj : Function.Injective (fun t : ℝ => s*t) := fun _ _ he => mul_left_cancel₀ hs.ne' he
  have card : (Finset.univ.image (s • F)).card = (Finset.univ.image F).card := by
    have eq := Finset.card_image_of_injective (Finset.univ.image F) inj
    rw [Finset.image_image] at eq
    exact eq
  rw [← card]
  exact dimension (r := 1/8) (by norm_num [Site]) _
    (fun i => mul_nonneg hs.le (h i))

theorem redistribution (s : ℝ) (hs : 0 < s) :
    minimumAt uniform (s • point) 0 ∧ minimumAt uniform (s • line) 1 ∧
    minimumAt uniform (s • plane) 2 ∧ minimumAt uniform (s • volume) 3 := by
  have a := scaled s hs point (by intro i; fin_cases i <;> norm_num [point])
  have b := scaled s hs line (by intro i; fin_cases i <;> norm_num [line])
  have c := scaled s hs plane (by intro i; fin_cases i <;> norm_num [plane])
  have d := scaled s hs volume (by intro i; fin_cases i <;> norm_num [volume])
  have univ : (Finset.univ : Finset Site) = {0,1,2,3} := by decide
  have h0 : (Finset.univ.image point).card = 1 := by
    norm_num [univ,Finset.image_insert,point,Finset.card_insert_of_notMem]
  rw [h0] at a
  have h1 : (Finset.univ.image line).card = 2 := by
    norm_num [univ,Finset.image_insert,line,Finset.card_insert_of_notMem]
  rw [h1] at b
  have h2 : (Finset.univ.image plane).card = 3 := by
    norm_num [univ,Finset.image_insert,plane,Finset.card_insert_of_notMem]
  rw [h2] at c
  have h3 : (Finset.univ.image volume).card = 4 := by
    norm_num [univ,Finset.image_insert,volume,Finset.card_insert_of_notMem]
  rw [h3] at d
  exact ⟨a,b,c,d⟩

theorem same_load_different_operators :
    minimumAt uniform BoundaryStudy.E 3 ∧ minimumAt BoundaryStudy.L BoundaryStudy.E 1 := by
  constructor
  · have eq : BoundaryStudy.E = exp 1 • volume := by
      funext i
      change volume i * exp 1 = exp 1 * volume i
      exact mul_comm _ _
    rw [eq]
    exact (redistribution _ (exp_pos 1)).2.2.2
  · rw [← BoundaryStudy.exact_rank 0]
    exact exact_dimension (signal BoundaryStudy.L BoundaryStudy.E) 0

end
end CasesStudy
