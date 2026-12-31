import ClockReadout
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
Static clock and phase data do not determine the spatial Einstein tensor.

Use coordinates (t,x,y,z), c=1 and signature (-+++), with one global
chart for each real a,b. The metric is diagonal with entries
(-1,1,exp(-a*x^2),exp(-b*x^2)). Every coefficient depends only on x.
The Christoffel and Ricci formulas below use actual derivatives in x.
The calculation at x=0 requires no source or field equation.

The observations compare stationary dwells. Extra phases are controlled
inputs. There is no spatial survey, transport-time measurement or access
to measurements along freely chosen moving trajectories.
-/

noncomputable section
namespace StaticObstruction

abbrev I := Fin 4
abbrev Site := Fin 3 → ℝ

variable (a b : ℝ)

def signature (i : I) : ℝ := if i = 0 then -1 else 1
def k (i : I) : ℝ := if i = 2 then a else if i = 3 then b else 0
def g (x : ℝ) (i : I) := signature i * Real.exp (-k a b i * x^2)
def metric (x : ℝ) (i j : I) := if i = j then g a b x i else 0
def lapse (s : Site) := Real.sqrt (-metric a b (s 0) 0 0)
def ratio (s t : Site) := lapse a b t / lapse a b s
def fringe (s t : Site) (T e ω φ : ℝ) (p : ℂ) :=
  ClockReadout.signal e ω φ (T * (ratio a b s t - 1)) p

theorem temporal (x : ℝ) : g a b x 0 = -1 := by simp [g,signature,k]
theorem spatial (x : ℝ) {i : I} (hi : i ≠ 0) : 0 < g a b x i := by
  unfold g signature
  rw [ite_eq_right hi, one_mul]
  exact Real.exp_pos _

theorem unit (s : Site) : lapse a b s = 1 := by simp [lapse,metric,temporal]
theorem clocks (s t : Site) : ratio a b s t = 1 := by simp [ratio,unit]
theorem phases (s t : Site) (T e ω φ : ℝ) (p : ℂ) :
    fringe a b s t T e ω φ p = ClockReadout.signal e ω φ 0 p := by
  simp [fringe,clocks]

/-- For coefficient functions of x, every partial except ∂₁ vanishes. -/
def D (i : I) (f : ℝ → ℝ) (x : ℝ) := if i = 1 then deriv f x else 0
def dg (x : ℝ) (d i j : I) := D d (fun u => metric a b u i j) x
def first (i : I) (x : ℝ) := g a b x i * (-2*k a b i*x)

theorem differentiate (x : ℝ) (i : I) :
    HasDerivAt (fun u => g a b u i) (first a b i x) x := by
  have d := ((((hasDerivAt_id' x).fun_pow 2).const_mul (-k a b i)).exp).const_mul (signature i)
  apply d.congr_deriv
  unfold first g
  norm_num
  ring

theorem zero (i : I) : g a b 0 i = signature i := by simp [g]

theorem second (i : I) :
    HasDerivAt (first a b i) (-2*signature i*k a b i) 0 := by
  have d := (differentiate a b 0 i).fun_mul ((hasDerivAt_id' (0:ℝ)).const_mul (-2*k a b i))
  apply d.congr_deriv
  rw [zero]
  ring

def H (d i j : I) := if d = 1 ∧ i = j then -2*signature i*k a b i else 0

theorem dg_formula (x : ℝ) (d i j : I) :
    dg a b x d i j = if d = 1 ∧ i = j then first a b i x else 0 := by
  by_cases e : i = j
  · subst j
    simp [dg,D,metric,(differentiate a b x i).deriv]
  · simp [dg,D,metric,e]

theorem dg_zero (d i j : I) : dg a b 0 d i j = 0 := by simp [dg_formula, first]

theorem differentiate_dg (d i j : I) :
    HasDerivAt (fun u => dg a b u d i j) (H a b d i j) 0 := by
  by_cases c : d = 1 ∧ i = j
  · simpa only [dg_formula,H,ite_eq_left c] using second a b i
  · simp only [dg_formula,H,ite_eq_right c]
    exact hasDerivAt_const _ _

/-- For a diagonal metric, the only nonzero inverse entry in row i is
1 / gᵢᵢ. Thus the usual sum over the raised slot reduces to one term. -/
def gamma (x : ℝ) (i j l : I) :=
  (dg a b x j l i + dg a b x l j i - dg a b x i j l) / (2 * g a b x i)

theorem gamma_zero (i j l : I) : gamma a b 0 i j l = 0 := by
  simp [gamma,dg_zero]

def K (i j l : I) :=
  (H a b j l i + H a b l j i - H a b i j l) / (2 * signature i)

theorem gamma_first (i j l : I) :
    HasDerivAt (fun x => gamma a b x i j l) (K a b i j l) 0 := by
  have e : 2 * g a b 0 i ≠ 0 := by
    rw [zero]; unfold signature; split <;> norm_num
  have q := (((differentiate_dg a b j l i).fun_add (differentiate_dg a b l j i)).fun_sub
    (differentiate_dg a b i j l)).fun_div ((differentiate a b 0 i).const_mul 2) e
  apply q.congr_deriv
  simp only [dg_zero,zero,add_zero,sub_zero,zero_mul,K]
  rw [zero] at e
  field_simp

def riemann (x : ℝ) (i j k l : I) :=
  D k (fun u => gamma a b u i l j) x - D l (fun u => gamma a b u i k j) x +
    ∑ m, (gamma a b x i k m * gamma a b x m l j -
      gamma a b x i l m * gamma a b x m k j)

def ricci (x : ℝ) (j l : I) := ∑ i, riemann a b x i j i l
def scalar (x : ℝ) := ∑ i, ricci a b x i i / g a b x i
def einstein (x : ℝ) (j l : I) :=
  ricci a b x j l - scalar a b x * metric a b x j l / 2

theorem curvature (i j k l : I) :
    riemann a b 0 i j k l = (if k = 1 then K a b i l j else 0) -
      (if l = 1 then K a b i k j else 0) := by
  simp [riemann,D,gamma_zero,(gamma_first a b i l j).deriv,(gamma_first a b i k j).deriv]

theorem time_legs (i j : I) : riemann a b 0 0 i 0 j = 0 := by
  simp [curvature,K,H,signature,k]

def diagRicci (i : I) :=
  if i = 1 then a+b else if i = 2 then a else if i = 3 then b else 0

theorem components (j l : I) :
    ricci a b 0 j l = if j = l then diagRicci a b j else 0 := by
  fin_cases j <;> fin_cases l <;>
    norm_num [ricci,Fin.sum_univ_succ,curvature,K,H,signature,k,diagRicci]
  ring

theorem trace : scalar a b 0 = 2*(a+b) := by
  norm_num [scalar,Fin.sum_univ_succ,components,zero,signature,diagRicci]
  ring

def diagG (i : I) :=
  if i = 0 then a+b else if i = 2 then -b else if i = 3 then -a else 0

theorem field (j l : I) :
    einstein a b 0 j l = if j = l then diagG a b j else 0 := by
  rw [einstein,components,trace,metric,zero]
  by_cases e : j = l
  · subst l
    fin_cases j <;> norm_num [signature,diagRicci,diagG]
    ring
  · simp [e]

/-- The diagonal inverse metric contracts both slots. Different values
cannot be produced by relabelling a common orthonormal spatial frame. -/
def square (x : ℝ) :=
  ∑ i, ∑ j, (einstein a b x i j)^2 / (g a b x i * g a b x j)

theorem invariant : square a b 0 = (a+b)^2 + a^2 + b^2 := by
  norm_num [square,Fin.sum_univ_succ,field,zero,signature,diagG]
  ring

/-- All the listed stationary data plus the first metric jet, the
temporal tide, the Ricci scalar and G₀₀ at the reference point. -/
def data :=
  (lapse a b, ratio a b, fringe a b, metric a b 0, dg a b 0,
    fun i j => riemann a b 0 0 i 0 j, scalar a b 0, einstein a b 0 0 0)

theorem identical (c d : ℝ) : data a b = data c d ↔ a+b = c+d := by
  simp [data,funext_iff,unit,clocks,phases,metric,zero,dg_zero,time_legs,
    trace,field,diagG]

/-- The diagonal components obey the pointwise dominant-energy
inequalities for a zero cosmological term and positive Einstein coupling.
A matter theory realizing these stresses is a separate input. -/
theorem stress_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (i : I) :
    |einstein a b 0 i i| ≤ einstein a b 0 0 0 := by
  rw [field,field]
  fin_cases i <;> norm_num [diagG, abs_of_nonneg ha, abs_of_nonneg hb,
    abs_of_nonneg (add_nonneg ha hb)] <;> linarith

/-- At fixed positive G₀₀, a continuous family of distinct tensor
invariants survives. All three diagonal stresses are bounded in magnitude
by G₀₀ at this point when the two parameters are nonnegative. -/
theorem freedom (s t u : ℝ) (hu : 0 ≤ u) (ht : u < t) (hs : t ≤ s) :
    data (s+t) (s-t) = data (s+u) (s-u) ∧
    0 < einstein (s+t) (s-t) 0 0 0 ∧
    square (s+u) (s-u) 0 < square (s+t) (s-t) 0 := by
  rw [identical,field,invariant,invariant]
  simp [diagG]
  constructor
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t+u by linarith)]

theorem no_reader :
    ¬ ∃ decode : _ → I → I → ℝ, ∀ c d : ℝ, 0 < c → 0 < d →
      decode (data c d) = einstein c d 0 := by
  rintro ⟨decode,h⟩
  have eq := (identical 2 2 3 1).mpr (by norm_num)
  have w := (h 2 2 (by norm_num) (by norm_num)).symm.trans
    ((congrArg decode eq).trans (h 3 1 (by norm_num) (by norm_num)))
  have bad := congrFun (congrFun w 2) 2
  norm_num [field,diagG] at bad

/-- One spatial stress reading is sufficient to remove this particular
one-parameter ambiguity. This is a result within this family only. -/
theorem one_more (c d : ℝ) :
    (data a b = data c d ∧ einstein a b 0 2 2 = einstein c d 0 2 2) ↔
      (a = c ∧ b = d) := by
  rw [identical,field,field]
  norm_num [diagG]
  intro hd
  rw [hd]
  exact add_left_inj _

end StaticObstruction
