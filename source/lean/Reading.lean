import ClockGeometry

/-!
# Collective measurements under load

The three channels use a rate, the negative response to a common load
increment, and the negative response to a fractional load increment.
The rule is fixed. The second probe direction is the current load,
so this protocol is not a fixed linear pullback of a positive kernel.

As an example the same operator I acts on every independent branch to
ground. The parametrization E = x exp x covers every nonnegative load.
-/

noncomputable section
namespace ReadingStudy
open GeometryStudy ResponseStudy KernelStudy PathWorkStudy Real Matrix

variable {ι : Type} [Fintype ι]

def signal (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : ι → ℝ) (i : ι) : Fin 3 → ℝ :=
  ![clocks L E i, responseGram L E (fun _ => 1) i, responseGram L E E i]

def star (ι : Type) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.id

omit [Fintype ι] in
theorem star_apply (a : ι → ℝ) : star ι a = a := rfl

theorem star_symm (a b : ι → ℝ) :
    (∑ i, a i * star ι b i) = ∑ i, b i * star ι a i := by
  simp only [star_apply, mul_comm]

theorem star_positive (a : ι → ℝ) (ha : a ≠ 0) : 0 < ∑ i, a i * star ι a i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (a j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

def load (x : ℝ) := x * exp x

theorem load_nonnegative {x : ℝ} (h : 0 ≤ x) : 0 ≤ load x := mul_nonneg h (exp_pos x).le

theorem load_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : load x < load y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h.le) hx)
    (mul_lt_mul_of_pos_right h (exp_pos _))

theorem cancel_rate (x : ℝ) : load x * exp (-x) = x := by
  rw [load, mul_assoc, ← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem complete {e : ℝ} (h : 0 ≤ e) : ∃ x : ℝ, 0 ≤ x ∧ load x = e := by
  have he : Continuous load := continuous_id.mul continuous_exp
  have lo : load 0 ≤ e := by simpa [load] using h
  have hi : e ≤ load e := le_mul_of_one_le_right h (one_le_exp_iff.mpr h)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc h he.continuousOn ⟨lo,hi⟩
  exact ⟨x,hx.1,hxe⟩

def gain (x : ℝ) := exp (-2*x)/(1+x)

def profile (x : ℝ) : Fin 3 → ℝ :=
  ![exp (-x), gain x, x * exp (-x) / (1+x)]

theorem gain_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : gain y < gain x := by
  unfold gain
  exact lt_trans
    (div_lt_div_of_pos_right (exp_lt_exp.mpr (by linarith : -2*y < -2*x))
      (by linarith : 0 < 1+y))
    (div_lt_div_of_pos_left (exp_pos _) (by linarith) (by linarith))

theorem load_gain (x : ℝ) : gain x * load x = x * exp (-x) / (1+x) := by
  rw [gain,div_mul_eq_mul_div,load,mul_left_comm,← exp_add]
  ring_nf

variable [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
include hx

theorem star_state : state (star ι) (load ∘ x) = -x := by
  have h (i : ι) : 0 ≤ (load ∘ x) i := load_nonnegative (hx i)
  apply EnvelopeStudy.unique _ _ _ _ star_symm star_positive h
    (state_equilibrium _ star_symm star_positive _ h)
  intro i
  simp [star_apply, cancel_rate]

theorem star_gram (v : ι → ℝ) (i : ι) :
    responseGram (star ι) (load ∘ x) v i = gain (x i) * v i := by
  rw [responseGram,star_state x hx]
  have z := congrFun (recover_action (star ι) (load ∘ x) (-x) star_positive
    (fun j => load_nonnegative (hx j)) v) i
  simp only [star_apply, Function.comp_apply, Pi.neg_apply] at z
  have hz := (div_eq_iff (exp_pos _).ne').mp z
  rw [sub_mul, mul_right_comm (load (x i)), cancel_rate,
    mul_right_comm _ (v i), ← exp_add, show -(x i) + -(x i) = -2*x i by ring] at hz
  rw [gain,div_mul_eq_mul_div,eq_div_iff (by linarith [hx i] : 1 + x i ≠ 0)]
  linarith

theorem star_signal (i : ι) : signal (star ι) (load ∘ x) i = profile (x i) := by
  simp only [signal, clocks, star_state x hx, rates, Pi.neg_apply, star_gram x hx,
    Function.comp_apply, mul_one, load_gain, profile]

end ReadingStudy
end
