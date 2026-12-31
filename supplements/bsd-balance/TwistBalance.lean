import Mathlib

/-! Composition of log magnitudes on a finite character list. A relation
is specified by equality of multiplicity vectors. No special L-value
identity is assumed for a tensor product or for evaluation at a point. -/
noncomputable section
namespace TwistBalance
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def value (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * w i
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,mul_assoc]

/-- At the trivial index t supply log D. Keep every other character fixed. -/
def patch (t : ι) (D : ℝ) (w : ι → ℝ) (i : ι) :=
  if i=t then Real.log D else w i

theorem difference (t : ι) (D E : ℝ) (w x : ι → ℝ) :
    value (patch t D w) x - value (patch t E w) x = x t * (Real.log D - Real.log E) := by
  simp only [value,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single t]
  · simp [patch,mul_sub]
  · intro j _ hj
    simp [patch,hj]
  · simp

theorem distinguish {t : ι} {D E : ℝ} (hd : 0 < D) (he : 0 < E)
    (w x y : ι → ℝ) :
    value (patch t D w) x - value (patch t D w) y =
      value (patch t E w) x - value (patch t E w) y ↔
      x t = y t ∨ D = E := by
  rw [← map_sub,← map_sub,← sub_eq_zero,difference,Pi.sub_apply,mul_eq_zero,
    sub_eq_zero,sub_eq_zero]
  have log : Real.log D = Real.log E ↔ D = E :=
    ⟨Real.log_injOn_pos (show D ∈ Set.Ioi (0:ℝ) from hd)
      (show E ∈ Set.Ioi (0:ℝ) from he),congrArg _⟩
  rw [log]

theorem recompose {κ : Type*} [Fintype κ] (s : κ → ι → ℝ) (a : κ → ℝ)
    (relation : ∑ j, a j • s j = 0) (t : ι) (D : ℝ) (w : ι → ℝ) :
    ∑ j, a j * value (patch t D w) (s j) = 0 := by
  have h := congrArg (value (patch t D w)) relation
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using h

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def line (s : F) (z : F × F) : ℝ := if z.1 = s*z.2 then 1 else 0
def axis (z : F × F) : ℝ := if z.2=0 then 1 else 0
def center (z : F × F) : ℝ := if z=0 then 1 else 0
def allChars (_ : F × F) : ℝ := 1

/-- Each nonzero index appears once. Zero appears on every line. -/
theorem incidence :
    (∑ s : F, line s) + axis = allChars + (Fintype.card F : ℝ) • center := by
  ext ⟨a,b⟩
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  by_cases hb : b=0
  · subst b
    by_cases ha : a=0
    · simp [ha,line,axis,allChars,center,Prod.mk_eq_zero,add_comm]
    · simp [ha,line,axis,allChars,center,Prod.mk_eq_zero]
  · have ne : (a,b) ≠ (0 : F × F) := fun h => hb (congrArg Prod.snd h)
    have one : ∑ s : F, line s (a,b) = 1 := by
      rw [Finset.sum_eq_single (a/b)]
      · simp [line,div_mul_cancel₀ _ hb]
      · intro s _ h
        have hn : a ≠ s*b := fun e => h ((div_eq_iff hb).mpr e).symm
        simp [line,hn]
      · simp
    rw [one]
    simp [axis,hb,allChars,center,ne]

theorem composed (w : F × F → ℝ) :
    (∑ s : F, value w (line s)) + value w axis =
    value w allChars + Fintype.card F * value w center := by
  have h := congrArg (value w) (incidence (F:=F))
  simpa only [map_add,map_sum,map_smul,smul_eq_mul] using h

theorem center_value (D : ℝ) (w : F × F → ℝ) :
    value (patch 0 D w) center = Real.log D := by
  change (∑ i : F × F, center i * patch 0 D w i) = _
  rw [Finset.sum_eq_single (0 : F × F)]
  · simp [center,patch]
  · intro i _ ne
    simp [center,ne]
  · simp

local instance : Fact (Nat.Prime 97) := ⟨by decide⟩

abbrev Plane := ZMod 97 × ZMod 97

theorem at97 (w : Plane → ℝ) (D : ℝ) :
    (∑ s : ZMod 97, value (patch 0 D w) (line s)) + value (patch 0 D w) axis =
    value (patch 0 D w) allChars + 97 * Real.log D := by
  have c := center_value D w
  rw [composed,c,ZMod.card]
  norm_num

end TwistBalance

