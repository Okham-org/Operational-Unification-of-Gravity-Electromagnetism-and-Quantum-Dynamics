import CubeScale
import SquareMultiples

/-! A sum is represented by a list of arms. Multiplication acts pairwise in
square coordinates. No intermediate angle decoding. Lists can grow exponentially. -/
noncomputable section
namespace ArmCalculator
open ArmFeedback ArmSquare ArmCube

structure Signal where
  xy : Pair
  weight : ℝ
  valid : ∃ θ : ℝ, xy = square (unit θ)

def input (w θ : ℝ) : Signal := ⟨square (unit θ), w, θ, rfl⟩
def read (p : Signal) : ℂ := decode (p.xy, p.weight)
def combine (p q : Signal) : Signal where
  xy := mulBox p.xy q.xy
  weight := p.weight*q.weight
  valid := by
    obtain ⟨a,ha⟩ := p.valid
    obtain ⟨b,hb⟩ := q.valid
    exact ⟨a+b, by rw [ha,hb,add_angles]⟩

theorem input_law (w θ : ℝ) :
    read (input w θ) = ⟨w*Real.cos θ, w*Real.sin θ⟩ := by
  simp only [input, read, decode, (from_circle (unit_radius θ)).2]
  rfl

theorem real_input (x : ℝ) : read (input x 0) = (x : ℂ) := by
  rw [input_law]
  apply Complex.ext <;> simp

theorem wraps (w θ : ℝ) : input w (θ + 2*Real.pi) = input w θ := by
  simp [input, unit]

theorem combine_law (p q : Signal) : read (combine p q) = read p * read q := by
  obtain ⟨a,ha⟩ := p.valid
  obtain ⟨b,hb⟩ := q.valid
  simp only [read, decode, combine, ha, hb, add_angles,
    (from_circle (unit_radius (a+b))).2, (from_circle (unit_radius a)).2,
    (from_circle (unit_radius b)).2]
  apply Complex.ext <;> simp only [unit, Complex.mul_re, Complex.mul_im,
    Real.cos_add, Real.sin_add] <;> ring

def output : List Signal → ℂ
  | [] => 0
  | p :: ps => read p + output ps

def distribute : List Signal → List Signal → List Signal
  | [], _ => []
  | p :: ps, qs => qs.map (combine p) ++ distribute ps qs

theorem append_law (xs ys : List Signal) : output (xs ++ ys) = output xs + output ys := by
  induction xs with
  | nil => simp [output]
  | cons _ _ ih => simp only [List.cons_append, output, ih, add_assoc]

theorem scale_law (p : Signal) (xs : List Signal) :
    output (xs.map (combine p)) = read p * output xs := by
  induction xs with
  | nil => simp [output]
  | cons _ _ ih => simp only [List.map_cons, output, combine_law, ih, mul_add]

theorem product_law (xs ys : List Signal) :
    output (distribute xs ys) = output xs * output ys := by
  induction xs with
  | nil => simp [distribute, output]
  | cons _ _ ih => rw [distribute, append_law, scale_law, ih, output, add_mul]

inductive Formula (I : Type) where
  | port : I → Formula I
  | add : Formula I → Formula I → Formula I
  | mul : Formula I → Formula I → Formula I

variable {I : Type}

def circuit (s : I → Signal) : Formula I → List Signal
  | .port i => [s i]
  | .add a b => circuit s a ++ circuit s b
  | .mul a b => distribute (circuit s a) (circuit s b)

def value (s : I → ℂ) : Formula I → ℂ
  | .port i => s i
  | .add a b => value s a + value s b
  | .mul a b => value s a * value s b

theorem correct (s : I → Signal) (f : Formula I) :
    output (circuit s f) = value (read ∘ s) f := by
  induction f with
  | port _ => simp [output, circuit, value]
  | add _ _ l r => rw [circuit, append_law, l, r, value]
  | mul _ _ l r => rw [circuit, product_law, l, r, value]

#print axioms input_law
#print axioms real_input
#print axioms wraps
#print axioms combine_law
#print axioms append_law
#print axioms scale_law
#print axioms product_law
#print axioms correct
end ArmCalculator
