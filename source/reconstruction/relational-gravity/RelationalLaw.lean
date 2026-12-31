import RateBalance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
A finite, static analogue based on clock comparison alone.
Composition in local units, source balance and the calibrated couplings
are additional assumptions. There are no distances or spacetime equations.
-/
noncomputable section
namespace RelationalLaw
open Finset RateBalance Real

/-- An increment quoted in the second clock's units is rescaled by
the first measured ratio before being added. The argument is log ratio. -/
def Composes (f : ℝ → ℝ) : Prop :=
  ∀ x y, f (x+y) = f x + exp x * f y

/-- The cocycle and one calibration at a ratio of two suffice.
No regularity of f is required. -/
theorem classify (f : ℝ → ℝ) :
    Composes f ↔ ∀ x, f x = f (log 2) * (exp x - 1) := by
  constructor
  · intro h x
    have e := (h x (log 2)).symm.trans ((congrArg f (add_comm x _)).trans (h (log 2) x))
    rw [exp_log (by norm_num : (0:ℝ) < 2)] at e
    linarith
  · intro h x y
    rw [h (x+y),h x,h y,exp_add]
    ring

variable {I : Type*} [Fintype I] (G : Links I)

def field (u : I → ℝ) (i : I) :=
  G.b i * (exp (-u i) - 1) + ∑ j, G.w i j * (exp (u j-u i)-1)

def lap (u : I → ℝ) (i : I) :=
  G.b i * (-u i) + ∑ j, G.w i j * (u j-u i)

def clocks (u : I → ℝ) (i : I) := exp (u i)

theorem local_balance (J : I → I → ℝ → ℝ) (B : I → ℝ → ℝ)
    (hj : ∀ i j, Composes (J i j)) (hb : ∀ i, Composes (B i))
    (hw : ∀ i j, J i j (log 2) = G.w i j) (ha : ∀ i, B i (log 2) = G.b i)
    (u : I → ℝ) (i : I) :
    B i (-u i) + ∑ j, J i j (u j-u i) = field G u i := by
  have E (j : I) := (classify _).mp (hj i j) (u j-u i)
  simp_rw [E, hw, (classify _).mp (hb i) (-u i), ha]
  rfl

theorem residual (q u : I → ℝ) (i : I) :
    op G q (clocks u) i - G.b i = clocks u i * (q i - field G u i) := by
  rw [row,field,← sub_sub, mul_sub,mul_sub,Finset.mul_sum]
  have e : ∑ j, G.w i j * (clocks u i - clocks u j) =
      -(∑ j, clocks u i * (G.w i j * (exp (u j - u i)-1))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [exp_sub]
    unfold clocks
    field_simp
    ring
  rw [e,exp_neg]
  unfold clocks
  field_simp
  ring

theorem field_iff (q u : I → ℝ) : field G u = q ↔ Solves G q (clocks u) := by
  rw [Solves,funext_iff,funext_iff]
  apply forall_congr'
  intro i
  conv_rhs => rw [← sub_eq_zero, residual]
  change _ ↔ exp (u i) * _ = 0
  rw [mul_eq_zero,or_iff_right (exp_ne_zero _),sub_eq_zero,eq_comm]

variable {q x u v : I → ℝ}

theorem unique (hq : 0 ≤ q) : ∃! u, field G u = q := by
  obtain ⟨N,hN,un⟩ := exists_unique G hq
  have pos := (bounds G hq hN).1
  let L : I → ℝ := fun i => log (N i)
  have e : clocks L = N := funext fun i => exp_log (pos i)
  refine ⟨L, (field_iff _ _ _).mpr (by rw [e]; exact hN), ?_⟩
  intro u hu
  have eq := (un _ ((field_iff _ _ _).mp hu)).trans e.symm
  exact funext fun i => exp_injective (congrFun eq i)

theorem slows (hq : 0 ≤ q) (h : field G u = q) : u ≤ 0 := by
  have a := (bounds G hq ((field_iff _ _ _).mp h)).2
  intro i
  apply exp_le_exp.mp
  rw [Pi.zero_apply,exp_zero]
  exact a i

/-- The nonnegative correction uses the *measured* ratio itself as a bound. -/
def defect (x : ℝ) := exp x - 1 - x

theorem scalar_error (x : ℝ) :
    0 ≤ defect x ∧ defect x ≤ max 1 (exp x) * x^2 := by
  have a := add_one_le_exp x
  have b := add_one_le_exp (-x)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos x)] at b
  unfold defect
  constructor
  · linarith
  · have c : exp x - 1 ≤ x * exp x := by linarith
    have d : exp x - 1 - x ≤ x * (exp x - 1) := by linarith
    rcases le_total 0 x with pos | neg
    · apply d.trans
      apply (mul_le_mul_of_nonneg_left c pos).trans
      rw [show x * (x * exp x) = exp x * x^2 by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · apply d.trans
      have t := mul_le_mul_of_nonpos_left (show x ≤ exp x - 1 by linarith) neg
      apply t.trans
      rw [← sq]
      exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)

def aggregate (F : ℝ → ℝ) (u : I → ℝ) (i : I) :=
  G.b i * F (-u i) + ∑ j, G.w i j * F (u j-u i)

theorem split (u : I → ℝ) (i : I) :
    field G u i - lap G u i = aggregate G defect u i := by
  rw [field,lap,aggregate,add_sub_add_comm,← sum_sub_distrib]
  simp_rw [← mul_sub]
  rfl

theorem weak_bound (h : field G u = q) (i : I) :
    0 ≤ q i - lap G u i ∧
    q i - lap G u i ≤ aggregate G (fun x => max 1 (exp x) * x^2) u i := by
  rw [← h,split,aggregate,aggregate]
  exact ⟨add_nonneg (mul_nonneg (G.pin i) (scalar_error _).1)
      (sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (scalar_error _).1),
    add_le_add (mul_le_mul_of_nonneg_left (scalar_error _).2 (G.pin i))
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (scalar_error _).2 (G.nonneg i j))⟩

theorem laplace (u : I → ℝ) : lap G u = -op G 0 u := by
  funext i
  simp only [lap,Pi.neg_apply,row,Pi.zero_apply,add_zero,neg_add,← sum_neg_distrib]
  simp_rw [← mul_neg,neg_sub]

/-- The entire linear prediction is a lower bound. If a positive test
function controls the local error, it controls the global error too. -/
theorem poisson (h : field G u = q) (v0 : lap G v = q)
    (z : I → ℝ) (test : ∀ i, aggregate G (fun x => max 1 (exp x) * x^2) u i ≤ op G 0 z i) :
    v ≤ u ∧ u ≤ v + z := by
  have order (i : I) := weak_bound G h i
  rw [laplace] at v0
  constructor
  · apply compare G (le_refl 0)
    intro i
    have e := (order i).1
    rw [← v0,laplace,Pi.neg_apply,Pi.neg_apply] at e
    linarith
  · apply compare G (le_refl 0)
    intro i
    have e := (order i).2.trans (test i)
    rw [← v0,laplace,Pi.neg_apply,Pi.neg_apply] at e
    rw [map_add,Pi.add_apply]
    linarith


/-- Reciprocal couplings enter the variational argument, global flux balance and the separation of the two source laws. -/
def Reciprocal : Prop := ∀ i j, G.w i j = G.w j i

def form (q x y : I → ℝ) :=
  ∑ i, ((G.b i + q i) * x i * y i +
    ∑ j, G.w i j * (x i - x j) * (y i - y j) / 2)

def action (q x : I → ℝ) :=
  form G q x x / 2 - ∑ i, G.b i * x i

theorem symmetric (q x y : I → ℝ) : form G q x y = form G q y x := by
  apply sum_congr rfl
  intro i _
  congr 1
  · ring
  · apply sum_congr rfl
    intro j _
    ring

/-- Finite integration by parts. -/
theorem green (sym : Reciprocal G) (q x y : I → ℝ) :
    form G q x y = ∑ i, op G q x i * y i := by
  simp only [form,row,add_mul,sum_mul,sum_add_distrib]
  congr 1
  let f (i j : I) := G.w i j * (x i - x j) * y i
  have e (i j : I) : G.w i j * (x i - x j) * (y i - y j) / 2 =
      (f i j + f j i)/2 := by
    unfold f
    rw [sym j i]
    ring
  simp_rw [e, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  conv_rhs => simp only [sum_mul]
  change ((∑ i, ∑ j, f i j) + ∑ i, ∑ j, f i j) * (2:ℝ)⁻¹ = ∑ i, ∑ j, f i j
  ring

theorem expansion (sym : Reciprocal G) (q x d : I → ℝ) (t : ℝ) :
    action G q (x + t • d) =
      action G q x + t * (∑ i, (op G q x i - G.b i)*d i) +
      t^2 * (form G q d d / 2) := by
  have exchange : ∑ i, op G q d i * x i = ∑ i, op G q x i * d i := by
    rw [← green G sym,← green G sym,symmetric]
  unfold action
  simp only [green G sym,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have product (a b c d : ℝ) : (a + t*b) * (c + t*d) = a*c + t*(a*d) + t*(b*c) + t^2*(b*d) := by ring
  have offset (a c d : ℝ) : a * (c + t*d) = a*c + t*(a*d) := by ring
  simp only [product,offset,sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum, exchange]
  ring

theorem variation (sym : Reciprocal G) (q x d : I → ℝ) :
    HasDerivAt (fun t : ℝ => action G q (x + t • d))
      (∑ i, (op G q x i-G.b i) * d i) 0 := by
  simp_rw [expansion G sym q x d]
  have t := hasDerivAt_id' (0:ℝ)
  simpa using ((t.mul_const (∑ i, (op G q x i-G.b i) * d i)).const_add (action G q x)).fun_add
    ((t.fun_pow 2).mul_const (form G q d d / 2))

def Stationary (q x : I → ℝ) : Prop :=
  ∀ d : I → ℝ, HasDerivAt (fun t : ℝ => action G q (x + t • d)) 0 0

theorem variational (sym : Reciprocal G) (q u : I → ℝ) :
    Stationary G q (clocks u) ↔ field G u = q := by
  rw [field_iff]
  constructor
  · intro h
    classical
    funext i
    let d (j : I) := if j = i then (1:ℝ) else 0
    have e := (variation G sym q (clocks u) d).unique (h d)
    simpa [d,mul_ite,sub_eq_zero] using e
  · intro h d
    have a := variation G sym q (clocks u) d
    rw [show op G q (clocks u) = G.b from h] at a
    simpa using a


theorem definite (hq : 0 ≤ q) {d : I → ℝ} (hd : d ≠ 0) : 0 < form G q d d := by
  let S : Set I := {i | d i ≠ 0}
  have nz : S.Nonempty := by
    by_contra e
    exact hd (funext fun i => by_contra fun neq => e ⟨i,neq⟩)
  obtain ⟨i,h,exit⟩ := G.exit S nz
  have b (j : I) := add_nonneg (G.pin j) (show 0 ≤ q j from hq j)
  have e (j k : I) (_ : k ∈ univ) : 0 ≤ G.w j k * (d j-d k)^2/2 :=
    div_nonneg (mul_nonneg (G.nonneg j k) (sq_nonneg _)) (by norm_num)
  unfold form
  simp only [mul_assoc, ← sq]
  apply sum_pos' (fun j _ => add_nonneg (mul_nonneg (b j) (sq_nonneg _)) (sum_nonneg (e j)))
  refine ⟨i,mem_univ _,?_⟩
  change d i ≠ 0 at h
  rcases exit with pin | ⟨j,hj,pos⟩
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (add_pos_of_pos_of_nonneg pin (hq i)) (sq_pos_of_ne_zero h)) (sum_nonneg (e i))
  · have zero : d j = 0 := not_ne_iff.mp hj
    have ne : d i-d j ≠ 0 := by simpa [zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (b i) (sq_nonneg _))
      (sum_pos' (e i) ⟨j,mem_univ _,div_pos (mul_pos pos (sq_pos_of_ne_zero ne)) (by norm_num)⟩)

theorem minimum (sym : Reciprocal G) (hq : 0 ≤ q) (h : field G u = q)
    (diff : x ≠ clocks u) : action G q (clocks u) < action G q x := by
  have e := expansion G sym q (clocks u) (x - clocks u) 1
  have eq := (field_iff _ _ _).mp h
  rw [one_smul,add_sub_cancel,show op G q (clocks u) = G.b from eq] at e
  have pos := definite G hq (sub_ne_zero.mpr diff)
  simp only [sub_self,zero_mul,sum_const_zero,one_mul,one_pow,add_zero] at e
  linarith

theorem solution (sym : Reciprocal G) (hq : 0 ≤ q) :
    ∃! u, Stationary G q (clocks u) ∧ u ≤ 0 ∧
      ∀ x, x ≠ clocks u → action G q (clocks u) < action G q x := by
  obtain ⟨u,h,un⟩ := unique G hq
  exact ⟨u,⟨(variational G sym q u).mpr h,slows G hq h,fun _ => minimum G sym hq h⟩,
    fun v hv => un _ ((variational G sym q v).mp hv.1)⟩


/-- Reciprocal link terms cancel after summing the field in rate units. -/
theorem boundary (sym : Reciprocal G) (q x : I → ℝ) :
    (∑ i, op G q x i) = ∑ i, (G.b i + q i) * x i := by
  have e := (green G sym q x 1).symm
  simpa [form] using e

theorem flux (sym : Reciprocal G) (h : field G u = q) :
    (∑ i, q i * clocks u i) = ∑ i, G.b i * (1 - clocks u i) := by
  have e := boundary G sym q (clocks u)
  have f : op G q (clocks u) = G.b := (field_iff _ _ _).mp h
  rw [f] at e
  simp only [add_mul, sum_add_distrib] at e
  simp only [mul_sub,mul_one,sum_sub_distrib]
  linarith

theorem total (sym : Reciprocal G) (u : I → ℝ) :
    (∑ i, lap G u i) = ∑ i, G.b i * (-u i) := by
  simp only [laplace,Pi.neg_apply,sum_neg_distrib,boundary G sym,Pi.zero_apply,add_zero,mul_neg]

/-- At fixed nonzero loads, no equilibrium on a reciprocal connected-to-boundary
network can simultaneously satisfy the logarithmic balance from §16.10.2. -/
theorem distinguish (sym : Reciprocal G) (hq : 0 ≤ q) (nonzero : ∃ i, 0 < q i)
    (h : field G u = q) :
    (∑ i, q i * clocks u i) < ∑ i, lap G u i := by
  obtain ⟨k,hk⟩ := nonzero
  have positive : 0 < ∑ i, G.b i * (1 - clocks u i) := by
    rw [← flux G sym h]
    exact sum_pos' (fun i _ => mul_nonneg (hq i) (exp_pos _).le)
      ⟨k,mem_univ _,mul_pos hk (exp_pos _)⟩
  have side : ∃ j, 0 < G.b j * (1 - clocks u j) := by
    by_contra! no
    exact positive.not_ge (sum_nonpos fun j _ => no j)
  obtain ⟨j,hj⟩ := side
  have bj := lt_of_le_of_ne (G.pin j)
    (by intro eq; rw [← eq,zero_mul] at hj; exact lt_irrefl _ hj)
  have ne : clocks u j ≠ 1 := by intro eq; rw [eq,sub_self,mul_zero] at hj; exact lt_irrefl _ hj
  have strict := log_lt_sub_one_of_pos (show 0 < clocks u j from exp_pos _) ne
  simp only [clocks, log_exp] at strict
  rw [flux G sym h,total G sym]
  apply sum_lt_sum
  · intro i _
    apply mul_le_mul_of_nonneg_left _ (G.pin i)
    unfold clocks
    linarith [add_one_le_exp (u i)]
  · refine ⟨j,mem_univ _,mul_lt_mul_of_pos_left ?_ bj⟩
    unfold clocks
    linarith

theorem no_common (sym : Reciprocal G) (hq : 0 ≤ q) (nonzero : ∃ i, 0 < q i)
    (h : field G u = q) : ¬ ∀ i, lap G u i = q i * exp (u i) := by
  intro old
  have test := distinguish G sym hq nonzero h
  exact test.ne (sum_congr rfl fun i _ => (old i).symm)


/-- The nonnegative potential p is the inverse linear Dirichlet operator
applied to the prescribed load. Thus lap (-p) = q. -/
theorem potential (hq : 0 ≤ q) :
    ∃! p, op G 0 p = q ∧ 0 ≤ p := by
  obtain ⟨p,h⟩ := (bijective G (le_refl 0)).2 q
  exact ⟨p,⟨h,RateBalance.minimum G (le_refl 0) (h.symm ▸ hq)⟩,
    fun _ e => (bijective G (le_refl 0)).1 (e.1.trans h.symm)⟩

def alternative (q u : I → ℝ) : Prop :=
  field G u = q ∨ ∀ i, lap G u i = q i * clocks u i

theorem lower (hq : 0 ≤ q) (h : alternative G q u) {p : I → ℝ}
    (hp : op G 0 p = q) : -p ≤ u := by
  have cmp (i : I) : lap G u i ≤ q i := by
    rcases h with law | old
    · exact sub_nonneg.mp (weak_bound G law i).1
    · have ge : 0 ≤ op G 0 (-u) := by
        intro j
        rw [map_neg,← laplace,old]
        exact mul_nonneg (hq j) (exp_pos _).le
      have neg : u i ≤ 0 := neg_nonneg.mp (show 0 ≤ -u i from
        RateBalance.minimum G (le_refl 0) ge i)
      rw [old]
      exact mul_le_of_le_one_right (hq i) (exp_le_one_iff.mpr neg)
  apply compare G (le_refl 0)
  rw [map_neg,hp]
  intro i
  have e := cmp i
  rw [laplace,Pi.neg_apply] at e
  exact neg_le.mp e

theorem auxiliary (h : alternative G q u) :
    ∃ d : I → ℝ, d ≤ -u ∧ ∀ i, op G 0 d i = q i * clocks u i := by
  rcases h with law | old
  · refine ⟨1-clocks u, ?_, ?_⟩
    · intro i
      simp only [Pi.sub_apply,Pi.one_apply,Pi.neg_apply,clocks]
      linarith [add_one_le_exp (u i)]
    · intro i
      rw [map_sub,Pi.sub_apply,row]
      have s := shift G q 0 (clocks u) i
      rw [show op G q (clocks u) = G.b from (field_iff _ _ _).mp law, Pi.zero_apply, sub_zero] at s
      simpa using s
  · exact ⟨-u,le_rfl,fun i => by rw [map_neg,← laplace,old]⟩

/-- A controlled Poisson limit for both equilibria. If 0 ≤ p_i ≤ M,
then the error in using -p_i as log rate is between zero and M p_i.
The bound scales quadratically under a common rescaling of the loads. -/
theorem uniform_error (hq : 0 ≤ q) (h : alternative G q u) {p : I → ℝ}
    (hp : op G 0 p = q) {M : ℝ} (top : ∀ i, p i ≤ M) (i : I) :
    0 ≤ u i + p i ∧ u i + p i ≤ M * p i := by
  have lo (j : I) : -p j ≤ u j := lower G hq h hp j
  obtain ⟨d,hd,od⟩ := auxiliary G h
  have a : (1-M) • p ≤ d := by
    apply compare G (le_refl 0)
    rw [map_smul,hp]
    intro j
    rw [Pi.smul_apply,smul_eq_mul,od,mul_comm (q j)]
    apply mul_le_mul_of_nonneg_right _ (hq j)
    unfold clocks
    linarith [add_one_le_exp (u j),lo j,top j]
  have z : (1-M)*p i ≤ -u i := (a.trans hd) i
  constructor <;> linarith [lo i]

theorem scaled {p : I → ℝ} (hq : 0 ≤ q) (hp : op G 0 p = q)
    {M t : ℝ} (top : ∀ i, p i ≤ M) (ht : 0 ≤ t)
    (h : alternative G (t • q) u) (i : I) :
    0 ≤ u i + t * p i ∧ u i + t * p i ≤ t^2 * M * p i := by
  have e : op G 0 (t • p) = t • q := by rw [map_smul,hp]
  have hi (j : I) : (t • p) j ≤ t*M := mul_le_mul_of_nonneg_left (top j) ht
  have eq := uniform_error G (fun j => mul_nonneg ht (hq j)) h e hi i
  simpa only [Pi.smul_apply,smul_eq_mul,show t*M*(t*p i) = t^2*M*p i by ring] using eq


/-- Only ratios enter the observable test at two sites. A bound with no
factor two follows because both individual errors have the same sign. -/
theorem ratio_error {p : I → ℝ} (hq : 0 ≤ q) (hp : op G 0 p = q)
    {M t : ℝ} (top : ∀ i, p i ≤ M) (ht : 0 ≤ t)
    (h : alternative G (t • q) u) (i j : I) :
    |log (clocks u j / clocks u i) + t * (p j - p i)| ≤ t^2 * M^2 := by
  have pos : 0 ≤ p := RateBalance.minimum G (le_refl 0) (hp.symm ▸ hq)
  have hm : 0 ≤ M := (pos i).trans (top i)
  have hi (k : I) : 0 ≤ u k + t*p k ∧ u k + t*p k ≤ t^2*M^2 := by
    obtain ⟨a,b⟩ := scaled G hq hp top ht h k
    rw [sq M,← mul_assoc]
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_left (top k) (mul_nonneg (sq_nonneg t) hm))⟩
  unfold clocks
  rw [← exp_sub,log_exp,abs_le]
  constructor <;> linarith [(hi i).1,(hi i).2,(hi j).1,(hi j).2]

end RelationalLaw
