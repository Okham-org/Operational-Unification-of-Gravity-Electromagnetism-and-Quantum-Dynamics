import RadiationScale

/-!
Four null readings suffice for the angular mean in 3+1 dimensions.
The lower bound is for unrestricted real symmetric forms and fixed
directions, with no additional information about the form. It applies
even to nonlinear processing of those readings.
-/
noncomputable section
namespace Tetra
open RadiationScale

def r : ℝ := 1 / Real.sqrt 3

def rays : Fin 4 → Vec :=
  ![⟨r,r,r⟩, ⟨r,-r,-r⟩, ⟨-r,r,-r⟩, ⟨-r,-r,r⟩]

def read (T : Form) (n : Vec) : ℝ := H T n.x n.y n.z

def four (T : Form) : ℝ := ∑ i, (1/4 : ℝ) * read T (rays i)

theorem radius : r^2 = 1/3 := by
  unfold r
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem normalized (i : Fin 4) :
    (rays i).x^2 + (rays i).y^2 + (rays i).z^2 = 1 := by
  fin_cases i <;> norm_num [rays, radius]

theorem weights : (∑ _i : Fin 4, (1/4 : ℝ)) = 1 := by norm_num

theorem average (T : Form) : four T = mean T := by
  rw [six]
  norm_num [four, read, rays, Fin.sum_univ_succ, H, tr, radius]
  ring

theorem calibrate {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ)
    (rad : tr T = 0) (hρ : T.tt ≠ 0) :
    inferK (four R) T.tt = κ ∧ inferL (four R) R.tt = Λ := by
  rw [average]
  exact recover field rad hρ

theorem general_channel {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ) :
    channel (four R) R.tt = κ*T.tt + Λ := by
  rw [average]
  exact channel_identity field

variable {ι : Type}

/-- An estimator from these directions exists only if equal observations
force equal means. No linearity assumption is made in this definition. -/
def Determines (n : ι → Vec) : Prop :=
  ∀ T U : Form, (∀ i, read T (n i) = read U (n i)) → mean T = mean U

/-- A rank-one form evaluated on (1,n) is the square of an affine function. -/
def outer (v : Fin 4 → ℝ) : Form :=
  ⟨v 0^2, v 0*v 1, v 0*v 2, v 0*v 3, v 1^2, v 2^2, v 3^2,
    v 1*v 2, v 1*v 3, v 2*v 3⟩

def evaluate (n : ι → Vec) : (Fin 4 → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := v 0 + v 1*(n i).x + v 2*(n i).y + v 3*(n i).z
  map_add' v w := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c v := by funext i; simp; ring

theorem outer_read (n : ι → Vec) (v : Fin 4 → ℝ) (i : ι) :
    read (outer v) (n i) = (evaluate n v i)^2 := by
  simp [read,outer,H,evaluate]
  ring

theorem outer_mean (v : Fin 4 → ℝ) :
    mean (outer v) = v 0^2 + (v 1^2+v 2^2+v 3^2)/3 := by
  rw [six]
  simp only [outer,tr]
  ring

theorem injective (n : ι → Vec) (det : Determines n) : Function.Injective (evaluate n) := by
  have vanish (v : Fin 4 → ℝ) (h : evaluate n v = 0) : v = 0 := by
    have eq := det (outer v) (outer 0) (by intro i; simp [outer_read, h])
    simp only [outer_mean,Pi.zero_apply] at eq
    funext j
    fin_cases j <;> norm_num <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  intro v w h
  exact sub_eq_zero.mp (vanish (v-w) (by rw [map_sub,h,sub_self]))

theorem lower_bound [Fintype ι] (n : ι → Vec) (det : Determines n) :
    4 ≤ Fintype.card ι := by
  have h := LinearMap.finrank_le_finrank_of_injective (injective n det)
  simpa using h

/-- The weights may be arbitrary real numbers, including negative values. -/
theorem weighted_lower_bound [Fintype ι] (n : ι → Vec) (w : ι → ℝ)
    (rule : ∀ T, ∑ i, w i * read T (n i) = mean T) : 4 ≤ Fintype.card ι := by
  apply lower_bound n
  intro T U h
  rw [← rule T,← rule U]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

#print axioms radius
#print axioms normalized
#print axioms weights
#print axioms average
#print axioms calibrate
#print axioms general_channel
#print axioms outer_read
#print axioms outer_mean
#print axioms injective
#print axioms lower_bound
#print axioms weighted_lower_bound
end Tetra
