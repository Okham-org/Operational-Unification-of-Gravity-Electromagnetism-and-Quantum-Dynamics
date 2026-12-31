import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A continuation experiment with a calibrated complex signal. The phase
    law, control range and coherent multiplication are physical inputs. -/
noncomputable section
namespace PhaseTorus
abbrev Pair := Circle × Circle

def angles (a b w : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (b*x.2-a*x.1, b*x.2-(a+w)*x.1)
def e (t : ℝ × ℝ) : Pair := (Circle.exp t.1, Circle.exp t.2)
def phase (a b w : ℝ) (x : ℝ × ℝ) : Pair := e (angles a b w x)

theorem compose (a b w : ℝ) (x y : ℝ × ℝ) :
    phase a b w (x+y) = phase a b w x * phase a b w y := by
  apply Prod.ext <;> simp only [phase, e, angles, Prod.fst_add, Prod.snd_add,
    Prod.fst_mul, Prod.snd_mul, ← Circle.exp_add] <;> congr 1 <;> ring

theorem solve (a b w : ℝ) (hb : b ≠ 0) (hw : w ≠ 0) (u v : ℝ) :
    angles a b w ((u-v)/w, (u+a*((u-v)/w))/b) = (u,v) := by
  apply Prod.ext <;> simp only [angles] <;> field_simp <;> ring

theorem onto (a b w : ℝ) (hb : b ≠ 0) (hw : w ≠ 0) :
    Function.Surjective (phase a b w) := by
  rintro ⟨z,t⟩
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z
  obtain ⟨v, rfl⟩ := Circle.exp_surjective t
  refine ⟨((u-v)/w, (u+a*((u-v)/w))/b), ?_⟩
  unfold phase
  rw [solve a b w hb hw u v]
  rfl

theorem lattice (a b w : ℝ) (x y : ℝ × ℝ) :
    phase a b w x = phase a b w y ↔
      (∃ n : ℤ, (angles a b w x).1 = (angles a b w y).1 + n*(2*Real.pi)) ∧
      (∃ m : ℤ, (angles a b w x).2 = (angles a b w y).2 + m*(2*Real.pi)) := by
  rw [Prod.ext_iff]
  exact and_congr Circle.exp_eq_exp Circle.exp_eq_exp

def F (z : Pair) : ℂ := ((z.1 : ℂ) + z.2)/2
def flip : Pair := (1, -1)
def reads (z : Pair) : ℂ × ℂ := (F z, F (z*flip))

theorem flipped (z : Pair) : F (z*flip) = ((z.1 : ℂ) - z.2)/2 := by
  simp [F,flip,sub_eq_add_neg]

theorem recover (z : Pair) : F z + F (z*flip) = (z.1 : ℂ) ∧
    F z - F (z*flip) = (z.2 : ℂ) := by
  rw [flipped]
  unfold F
  constructor <;> ring

theorem inject : Function.Injective reads := by
  intro z t h
  have ha : F z = F t := congrArg Prod.fst h
  have hb : F (z*flip) = F (t*flip) := congrArg Prod.snd h
  apply Prod.ext <;> apply Circle.ext
  · rw [← (recover z).1, ← (recover t).1, ha,hb]
  · rw [← (recover z).2, ← (recover t).2, ha,hb]

theorem indistinguishable (z t : Pair) :
    (∀ s : Pair, F (z*s) = F (t*s)) ↔ z=t := by
  refine ⟨fun h => inject (Prod.ext ?_ (h flip)), by rintro rfl s; rfl⟩
  simpa [reads] using h 1

theorem observational (a b w : ℝ) (hb : b ≠ 0) (hw : w ≠ 0) (x y : ℝ × ℝ) :
    (∀ c, F (phase a b w (x+c)) = F (phase a b w (y+c))) ↔
      phase a b w x = phase a b w y := by
  simp only [compose]
  rw [← indistinguishable (phase a b w x) (phase a b w y)]
  exact ((onto a b w hb hw).forall (p := fun s => F (phase a b w x * s) = F (phase a b w y * s))).symm

theorem continuous_reads : Continuous reads := by
  unfold reads F
  fun_prop

def imageHomeomorphism : Pair ≃ₜ Set.range reads :=
  (continuous_reads.isClosedEmbedding inject).isEmbedding.toHomeomorph

theorem full_range (a b w : ℝ) (hb : b ≠ 0) (hw : w ≠ 0) :
    Set.range (reads ∘ phase a b w) = Set.range reads := by
  rw [Set.range_comp, (onto a b w hb hw).range_eq, Set.image_univ]

theorem one_scan_loses : F (1,-1) = F (-1,1) ∧ ((1,-1) : Pair) ≠ (-1,1) := by
  constructor
  · simp [F]
  · intro h
    have e₁ : (1 : Circle) = -1 := congrArg Prod.fst h
    have e₂ := congrArg (fun z : Circle => (z : ℂ)) e₁
    norm_num at e₂

theorem visibility_loses (z s : Pair) : ‖F ((-z.1,-z.2)*s)‖ = ‖F (z*s)‖ := by
  have h : F ((-z.1,-z.2)*s) = -F (z*s) := by
    simp [F]
    ring
  rw [h, norm_neg]

theorem integer_control (a b : ℤ) : (a+b)+(a-b) = a+a := by ring

end PhaseTorus

