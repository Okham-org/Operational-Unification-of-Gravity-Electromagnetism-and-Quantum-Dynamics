import Operational
import TransportRates
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# From matching clock intervals to a common profile

A response on a link is a single function of a signed input increment.
This stationarity assumption excludes start-dependent drift. Composition
of intervals on this link is an additional condition. The operational
axioms alone do not require such a response to exist.
-/

namespace IntervalLink
noncomputable section
open TransportRates

structure Regular (f : ℝ → ℝ) : Prop where
  add : ∀ u v, f (u+v) = f u + f v
  cont : Continuous f
  unit : 0 < f 1

theorem linear {f : ℝ → ℝ} (h : Regular f) (t : ℝ) : f t = f 1 * t := by
  have zero : f 0 = 0 := by
    have e := h.add 0 0
    rw [zero_add] at e
    linarith
  let g : ℝ →+ ℝ := ⟨⟨f,zero⟩,h.add⟩
  have ht : f (t * 1) = t * f 1 := map_real_smul g h.cont t 1
  rw [mul_one,mul_comm t] at ht
  exact ht

theorem regular_iff (f : ℝ → ℝ) :
    Regular f ↔ ∃ p : ℝ, 0 < p ∧ ∀ t, f t = p*t := by
  constructor
  · intro h
    exact ⟨f 1,h.unit,linear h⟩
  · rintro ⟨p,hp,e⟩
    rw [show f = fun t => p*t from funext e]
    exact ⟨mul_add p,continuous_const.mul continuous_id,by simpa⟩

variable {I : Type*} {E : I → I → (ℝ → ℝ) → Prop} {N : I → ℝ}

def RegularEdges (E : I → I → (ℝ → ℝ) → Prop) : Prop :=
  ∀ i j f, E i j f → Regular f

def ratios (E : I → I → (ℝ → ℝ) → Prop) (i j : I) (p : ℝ) : Prop :=
  ∃ f, E i j f ∧ p = f 1

def Matches (E : I → I → (ℝ → ℝ) → Prop) (N : I → ℝ) : Prop :=
  (∀ i, 0 < N i) ∧ ∀ i j f, E i j f → ∀ t, f t = N j / N i * t

theorem positive (h : RegularEdges E) : Positive (ratios E) := by
  rintro i j _ ⟨f,e,rfl⟩
  exact (h i j f e).unit

theorem fit (h : Matches E N) : Fits (ratios E) N := by
  refine ⟨h.1,?_⟩
  rintro i j _ ⟨f,e,rfl⟩
  simpa only [mul_one] using h.2 i j f e 1

theorem matches_iff (h : RegularEdges E) : Matches E N ↔ Fits (ratios E) N := by
  refine ⟨fit,fun m => ⟨m.1,?_⟩⟩
  intro i j f e t
  rw [linear (h i j f e),m.2 i j _ ⟨f,e,rfl⟩]

theorem normalized_iff (b : I) (h : RegularEdges E) (conn : Connected (ratios E)) :
    Closed (ratios E) ↔ ∃! N : I → ℝ, Matches E N ∧ N b = 1 := by
  simp only [matches_iff h]
  exact TransportRates.normalized_iff b (positive h) conn

/-- Weak connectivity uses the algebraic inverses of equations. -/
theorem weak_normalized_iff (b : I) (h : RegularEdges E)
    (conn : Connected (Reversible (ratios E))) :
    Closed (Reversible (ratios E)) ↔ ∃! N : I → ℝ, Matches E N ∧ N b = 1 := by
  simp only [matches_iff h]
  exact TransportRates.weak_normalized_iff b (positive h) conn

/-- A new response is compatible iff it agrees with the path prediction
on all signed intervals. No regularity is assumed of the new function. -/
theorem held_out {i j : I} {p : ℝ} (h : Matches E N)
    (path : Walk (Reversible (ratios E)) i j p) (g : ℝ → ℝ) :
    (∃ M, Matches (fun a b f => E a b f ∨ (a = i ∧ b = j ∧ f = g)) M) ↔
      ∀ t, g t = p * t := by
  constructor
  · rintro ⟨M,hm,links⟩ t
    have old : Matches E M := ⟨hm,fun _ _ _ e => links _ _ _ (.inl e)⟩
    rw [links i j g (.inr ⟨rfl,rfl,rfl⟩),telescope (reversible_fits.mpr (fit old)) path]
  · intro pred
    refine ⟨N,h.1,?_⟩
    rintro a b f (e | ⟨rfl,rfl,rfl⟩) t
    · exact h.2 a b f e t
    · rw [pred,telescope (reversible_fits.mpr (fit h)) path]

open Operational

/-- Test only realizable, forward joint transitions. The edge set
need not contain all pairs. -/
def Observed (E : I → I → (ℝ → ℝ) → Prop) {b : I} (r : Profile b) : Prop :=
  ∀ i j f, E i j f → ∀ x y, coupled r x y →
    f (interval (x i) (y i)) = interval (x j) (y j)

theorem observed_iff {b : I} (r : Profile b) (h : RegularEdges E) :
    Observed E r ↔ Matches E r.rate := by
  constructor
  · intro m
    apply (matches_iff h).mpr
    refine ⟨r.pos,?_⟩
    rintro i j _ ⟨f,e,rfl⟩
    let x : I → State := fun _ => (0,0)
    have d := div_pos one_pos (r.pos i)
    have eq := m i j f e x _ ⟨_,d.le,rfl⟩
    rw [reading,reading,mul_div_cancel₀ _ (r.pos i).ne',← mul_div_assoc,mul_one] at eq
    exact eq
  · rintro m i j f e x _ ⟨d,_,rfl⟩
    rw [reading,reading,m.2 i j f e]
    field_simp [(r.pos i).ne']

/-- The cycle test is equivalent to unique realization by normalized,
calibrated clocks satisfying the original operational laws. -/
theorem operational_iff (b : I) (h : RegularEdges E)
    (conn : Connected (Reversible (ratios E))) :
    Closed (Reversible (ratios E)) ↔ ∃! r : Profile b, Observed E r := by
  constructor
  · intro test
    obtain ⟨N,⟨m,hb⟩,uniq⟩ := (weak_normalized_iff b h conn).mp test
    refine ⟨⟨N,m.1,hb⟩,(observed_iff _ h).mpr m,?_⟩
    rintro ⟨M,pos,u⟩ hm
    have e : M = N := uniq M ⟨(observed_iff _ h).mp hm,u⟩
    subst M
    rfl
  · rintro ⟨r,hr,_⟩
    exact closed_of_fit (reversible_fits.mpr (fit ((observed_iff r h).mp hr)))

end
end IntervalLink
