import Wiring
import GlobalJoin
import Modelos
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Arbitrary families of residual constraints. One scalar functional is
evaluated on finite lists representing finitely supported dual multipliers.
No infinite sum or norm on the space of histories is needed. Stationarity
here tests affine multiplier variations along specified history paths.
-/
noncomputable section
namespace Families
open Filter
open scoped Topology
variable {X I : Type*} {Y : I → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

abbrev Mult (Y : I → Type*) [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, NormedSpace ℝ (Y i)] := List (Σ i, Y i →L[ℝ] ℝ)

variable (F : ∀ i, X → Y i)
def action (x : X) (p : Mult Y) := (p.map fun v => v.2 (F v.1 x)).sum

def Through (x : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ ∀ i, ContinuousAt (fun t => F i (γ t)) 0

def Stationary (x : X) (p : Mult Y) :=
  ∀ γ, Through F x γ → ∀ q : Mult Y,
    HasDerivAt (fun t => action F (γ t) p + t * action F (γ t) q) 0 0

theorem finite_test {x : X} {γ : ℝ → X} (path : Through F x γ) (q : Mult Y) :
    HasDerivAt (fun t => t * action F (γ t) q) (action F x q) 0 := by
  have cont : ContinuousAt (fun t => action F (γ t) q) 0 := by
    induction q with
    | nil => simp [action,continuousAt_const]
    | cons v q ih =>
      simp only [action,List.map_cons,List.sum_cons]
      exact (v.2.continuous.continuousAt.comp (path.2 v.1)).add ih
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have lim : Tendsto (fun t => action F (γ t) q) (𝓝[≠] 0) (𝓝 (action F x q)) := by
    rw [← path.1]
    exact cont.tendsto.mono_left nhdsWithin_le_nhds
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add,zero_mul,sub_zero,smul_eq_mul,inv_mul_cancel_left₀ (show t ≠ 0 from ht)]

theorem first_order (x : X) (p : Mult Y) :
    Stationary F x p ↔ (∀ i, F i x = 0) ∧
      ∀ γ, Through F x γ → HasDerivAt (fun t => action F (γ t) p) 0 0 := by
  constructor
  · intro test
    constructor
    · intro i
      by_contra ne
      have nz := norm_ne_zero_iff.mpr ne
      obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ (F i x) nz
      have path : Through F x (fun _ => x) := ⟨rfl,fun _ => continuousAt_const⟩
      have d := (finite_test F path [⟨i,l⟩]).const_add (action F x p)
      apply nz
      simpa [action,hl] using d.unique (test _ path [⟨i,l⟩])
    · intro γ path
      simpa [action] using test γ path []
  · rintro ⟨zero,d⟩ γ path q
    have h := (d γ path).fun_add (finite_test F path q)
    simpa [action,zero] using h

/-- All constraints, even an uncountable family, are imposed at the same
    history. No single finite experiment certifies this universal condition. -/
theorem project (x : X) :
    (∃ p : Mult Y, Stationary F x p) ↔ ∀ i, F i x = 0 := by
  constructor
  · rintro ⟨p,h⟩
    exact ((first_order F x p).mp h).1
  · intro h
    exact ⟨[],(first_order F x []).mpr ⟨h,fun _ _ => by simpa [action] using
      (hasDerivAt_const (0:ℝ) (0:ℝ))⟩⟩

open GlobalJoin
variable {J : Type*} {V : J → Type*} (S : Set (Model V))

/-- A direct logical encoding. The residual is discontinuous in general.
    The path condition can restrict variations to unchanged truth values. -/
def flag (i : S) (x : Row V) : ℝ := by
  classical
  exact if i.val.accepts x then 0 else 1

theorem universal (x : Row V) :
    (∃ p, Stationary (flag S) x p) ↔ joint S x := by
  rw [project]
  classical
  simp only [flag,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
  exact ⟨fun h m hm => h ⟨m,hm⟩,fun h i => h i.val i.property⟩

theorem preserves_iff :
    Realizes S (fun x => ∃ p, Stationary (flag S) x p) ↔ Exact S := by
  constructor
  · intro h
    exact (exists_iff S).mp ⟨_,h⟩
  · intro e
    refine ⟨fun x => (universal S x).mp,?_⟩
    intro m hm y hy
    obtain ⟨x,hx,a⟩ := e m hm y hy
    exact ⟨x,(universal S x).mpr hx,a⟩


/-- For continuous residuals the variation test can include every
    continuous path through x, independently of the equations. -/
theorem continuous_paths [TopologicalSpace X] (x : X)
    (hc : ∀ i, ContinuousAt (F i) x) :
    (∃ p : Mult Y, ∀ γ : ℝ → X, γ 0 = x → ContinuousAt γ 0 → ∀ q : Mult Y,
      HasDerivAt (fun t => action F (γ t) p + t * action F (γ t) q) 0 0) ↔
      ∀ i, F i x = 0 := by
  constructor
  · rintro ⟨p,h⟩ i
    by_contra bad
    have nz := norm_ne_zero_iff.mpr bad
    obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ (F i x) nz
    have path : Through F x (fun _ => x) := ⟨rfl,fun _ => continuousAt_const⟩
    have d := (finite_test F path [⟨i,l⟩]).const_add (action F x p)
    apply nz
    simpa [action,hl] using d.unique (h (fun _ => x) rfl continuousAt_const [⟨i,l⟩])
  · intro hx
    obtain ⟨p,h⟩ := (project F x).mpr hx
    refine ⟨p,fun γ e k => h γ ⟨e,fun i => ?_⟩⟩
    exact ContinuousAt.comp (f := γ) (g := F i) (by rw [e]; exact hc i) k

open CommonRecord Wiring
variable {E : Type} {T A O : E → Type} {U : Type}
variable (C : ∀ i, CommonRecord.Model (T i) (A i) (O i)) (wire : Wire U A O)

def constraint (u : U) (x y : ∀ i, T i) (i : Option E) (a : ∀ i, A i) : ℝ := by
  classical
  exact if (match i with
    | none => wire u (outputs C x) a (outputs C y)
    | some j => (C j).step (a j) (x j) (y j)) then 0 else 1

/-- An arbitrary public wiring can itself be represented by one stationary
    test. The action tuple is existentially hidden. The predicates are
    still supplied and this encoding need not be smooth. -/
theorem coupled (u : U) (x y : ∀ i, T i) :
    (couple C wire).step u x y ↔
      ∃ a p, Stationary (constraint C wire u x y) a p := by
  classical
  simp only [project,constraint,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
  constructor
  · rintro ⟨a,step,w⟩
    refine ⟨a,?_⟩
    rintro (_|i)
    · exact w
    · exact step i
  · rintro ⟨a,h⟩
    exact ⟨a,fun i => h (some i),h none⟩

end Families
