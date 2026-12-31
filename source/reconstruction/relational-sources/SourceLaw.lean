import RateBalance
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Composition in the measured interval, distinct from composition in
its logarithm. The currents here are abstract balance terms, not optical flux.
Inputs are signed deviations or oriented intervals relative to a fixed unit. -/
noncomputable section
namespace SourceLaw
open RateBalance

structure Additive (f : ℝ → ℝ) : Prop where
  split : ∀ a b, f (a+b) = f a + f b
  regular : Continuous f

theorem form {f : ℝ → ℝ} (h : Additive f) (x : ℝ) : f x = f 1 * x := by
  have z : f 0 = 0 := by
    have e := h.split 0 0
    rw [add_zero] at e
    linarith
  let g : ℝ →+ ℝ := ⟨⟨f,z⟩,h.split⟩
  have e : f (x*1) = x*f 1 := map_real_smul g h.regular x 1
  rwa [mul_one,mul_comm x] at e

/-- Additivity in paired changes and no response to equal increments. -/
structure Wire (f : ℝ → ℝ → ℝ) : Prop where
  merge : ∀ a b c d, f (a+c) (b+d) = f a b + f c d
  rest : ∀ a, f a a = 0
  regular : Continuous (fun x => f x 0)

theorem wire {f : ℝ → ℝ → ℝ} (h : Wire f) (x y : ℝ) :
    f x y = f 1 0 * (x-y) := by
  have a : Additive (fun t => f t 0) :=
    ⟨fun u v => by simpa only [add_zero] using h.merge u 0 v 0,h.regular⟩
  have e := h.merge (x-y) 0 y y
  rw [sub_add_cancel,zero_add,h.rest,add_zero] at e
  exact e.trans (form a _)

/-- Partitioning a load and concatenating stationary intervals are
independent tests. One coefficient per type of active source remains. -/
structure Sink (f : ℝ → ℝ → ℝ) : Prop where
  loads : ∀ t, Additive (fun e => f e t)
  duration : Additive (f 1)

theorem sink {f : ℝ → ℝ → ℝ} (h : Sink f) (e t : ℝ) :
    f e t = f 1 1 * e * t := by
  have he : f e t = f 1 t * e := form (h.loads t) e
  rw [he,form h.duration t]
  ring

variable {I : Type*} [Fintype I] (G : Links I)

/-- Link gains are measured once on unit inputs. The exterior clock is
clamped to one. Local balance of the three contributions is an extra law. -/
theorem derive (J : I → I → ℝ → ℝ → ℝ) (B : I → ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) (E N : I → ℝ)
    (j : ∀ i k, Wire (J i k)) (b : ∀ i, Wire (B i)) (f : Sink F)
    (links : ∀ i k, J i k 1 0 = G.w i k) (anchor : ∀ i, B i 1 0 = G.b i) :
    (∀ i, B i (N i) 1 + (∑ k, J i k (N i) (N k)) + F (E i) (N i) = 0)
      ↔ Solves G (fun i => F 1 1 * E i) N := by
  rw [Solves,funext_iff]
  apply forall_congr'
  intro i
  rw [wire (b i),anchor,sink f,row]
  have w (k : I) : J i k (N i) (N k) = G.w i k * (N i - N k) := by rw [wire (j i k),links]
  simp_rw [w]
  constructor <;> intro e <;> linarith

/-- Even in a single cell an independent gain is needed. A stiffness of
one suffices for any strictly subunit rate at a known positive load. -/
theorem adjustable {e n : ℝ} (he : 0 < e) (hn : 0 < n) (hs : n < 1) :
    ∃ k : ℝ, 0 < k ∧ (n-1)+k*e*n=0 := by
  refine ⟨(1-n)/(e*n),div_pos (sub_pos.mpr hs) (mul_pos he hn),?_⟩
  field_simp
  ring

/-- At identical dimensionless gain and stiffness the §16.10.2 law
log n + q n = 0 and the interval law n - 1 + q n = 0 disagree at every
positive load. This is a way to test the coordinate choice. -/
theorem discriminate {n q : ℝ} (hn : 0 < n) (hq : 0 < q)
    (paper : Real.log n + q*n = 0) : 1/(1+q) < n := by
  have ne : n ≠ 1 := by intro e; rw [e,Real.log_one,mul_one,zero_add] at paper; exact hq.ne' paper
  have strict := Real.log_lt_sub_one_of_pos hn ne
  rw [div_lt_iff₀ (by linarith : 0 < 1 + q)]
  nlinarith

end SourceLaw
