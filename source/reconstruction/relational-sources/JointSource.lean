import RateBalance
import Radiation
import StaticTides

/-!
Comparison between a stationary graph hypothesis and the continuum static
lapse equation. The source is prescribed independently of the clock.
Graph weights and the choice to model the Laplacian by link differences
are extra inputs. There is no general claim that a mesh converges.
-/
noncomputable section
namespace JointSource
open RateBalance Radiation

def traceAt (J : StaticTides.Jet) (H : StaticTides.Tensor) :=
  ∑ i, ∑ j, J.inv i j * H i j

def lap (J : StaticTides.Jet) := traceAt J (StaticTides.covHess J)

/-- The static frame of the survey must coincide with the orthonormal time
axis used to describe the total stress and Ricci tensor. -/
theorem contracted {J : StaticTides.Jet} {R T : MaxwellStress.Form} {κ Λ : ℝ}
    (same : traceAt J (StaticTides.tide J) = R 0 0)
    (field : balance R T κ Λ) :
    lap J = (κ * active T - Λ) * J.N := by
  rw [← Radiation.time field,← same]
  simp only [lap,traceAt,StaticTides.tidal_formula,← mul_div_assoc,Finset.sum_mul,
    div_mul_cancel₀ _ J.pos.ne']

variable {I : Type*} [Fintype I] (G : Links I)
variable {ρ q p x y : I → ℝ} {κ : ℝ} {T : I → MaxwellStress.Form}

def load (κ : ℝ) (T : I → MaxwellStress.Form) := fun i => κ * active (T i)

theorem well_posed (hk : 0 < κ) (ht : ∀ i, 0 ≤ active (T i)) :
    ∃! n, Solves G (load κ T) n ∧ (∀ i, 0 < n i) ∧ n ≤ 1 := by
  have pos : 0 ≤ load κ T := fun i => mul_nonneg hk.le (ht i)
  obtain ⟨n,hn,u⟩ := RateBalance.exists_unique G pos
  exact ⟨n,⟨hn,bounds G pos hn⟩,fun v hv => u v hv.1⟩

/-- At a cell of equal rates the local load cannot have increased and
no outgoing positive edge can lead to a strictly slower cell. -/
theorem equal_cell (hp : 0 ≤ p) (le : p ≤ q)
    (hx : Solves G q x) (hy : Solves G p y) {i : I} (eq : x i = y i) :
    p i = q i ∧ ∀ j, 0 < G.w i j → x j = y j := by
  have low := (bounds G (hp.trans le) hx).1 i
  have order := slows G hp le hx hy
  have z : (q i - p i)*x i + ∑ j, G.w i j * (y j - x j) = 0 := by
    have e := (congrFun hx i).trans (congrFun hy i).symm
    rw [row,row,←eq] at e
    have w : (∑ j, G.w i j * (y j - x j)) =
        (∑ j, G.w i j * (x i - x j)) - ∑ j, G.w i j * (x i - y j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [w]
    linarith
  have a : 0 ≤ (q i - p i)*x i := mul_nonneg (sub_nonneg.mpr (le i)) low.le
  have g (j : I) (_ : j ∈ Finset.univ) : 0 ≤ G.w i j * (y j - x j) :=
    mul_nonneg (G.nonneg i j) (sub_nonneg.mpr (order j))
  have b := Finset.sum_nonneg g
  constructor
  · have e : (q i - p i)*x i = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right low.ne')).symm
  · intro j w
    by_contra h
    have lt := lt_of_le_of_ne (order j) h
    have pos := Finset.sum_pos' g ⟨j,Finset.mem_univ _,mul_pos w (sub_pos.mpr lt)⟩
    linarith

def Edge (i j : I) := 0 < G.w i j

theorem upstream (hp : 0 ≤ p) (le : p ≤ q)
    (hx : Solves G q x) (hy : Solves G p y) {i j : I}
    (path : Relation.ReflTransGen (Edge G) i j) (hot : p j < q j) :
    x i < y i := by
  apply lt_of_le_of_ne (slows G hp le hx hy i)
  intro e
  have eq : x j = y j := by
    clear hot
    induction path with
    | refl => exact e
    | tail _ link ih => exact (equal_cell G hp le hx hy ih).2 _ link
  exact hot.ne (equal_cell G hp le hx hy eq).1

def photons (ρ : I → ℝ) := fun i => bath (ρ i)
def grains (ρ : I → ℝ) := fun i => dust (ρ i)

omit [Fintype I] in
theorem sources (hr : 0 ≤ ρ) (hk : 0 < κ) :
    0 ≤ load κ (grains ρ) ∧ load κ (grains ρ) ≤ load κ (photons ρ) ∧
    ∀ i, 0 < ρ i → load κ (grains ρ) i < load κ (photons ρ) i := by
  have a (i : I) : load κ (grains ρ) i = κ * (ρ i/2) := by
    rw [load,grains,(matter _).2.2.1]
  have b (i : I) : load κ (photons ρ) i = κ * ρ i := by
    rw [load,photons,(matter _).2.1]
  refine ⟨fun i => ?_,fun i => ?_,fun i hi => ?_⟩
  · rw [a]
    exact mul_nonneg hk.le (div_nonneg (hr i) (by norm_num))
  · rw [a,b]
    exact mul_le_mul_of_nonneg_left (half_le_self (hr i)) hk.le
  · rw [a,b]
    exact mul_lt_mul_of_pos_left (half_lt_self hi) hk

/-- Strict at every positive-density cell, also upstream of such a cell.
A comparison of two prescribed matter inputs at the same density. It
does not assert static realizability of freely falling dust. -/
theorem slower (hr : 0 ≤ ρ) (hk : 0 < κ)
    (hx : Solves G (load κ (photons ρ)) x) (hy : Solves G (load κ (grains ρ)) y) :
    x ≤ y ∧ ∀ i j, Relation.ReflTransGen (Edge G) i j → 0 < ρ j → x i < y i := by
  obtain ⟨hp,le,hot⟩ := sources hr hk
  exact ⟨slows G hp le hx hy, fun _ j path hj => upstream G hp le hx hy path (hot j hj)⟩

theorem distinct (hr : 0 ≤ ρ) (hk : 0 < κ) (nonzero : ∃ i, 0 < ρ i)
    (hx : Solves G (load κ (photons ρ)) x) (hy : Solves G (load κ (grains ρ)) y) :
    x ≠ y := by
  obtain ⟨i,hi⟩ := nonzero
  exact fun eq => ((slower G hr hk hx hy).2 i i .refl hi).ne (congrFun eq i)

/-- The clamped graph operator with sign chosen to approximate a
positive spatial Laplacian convention Δ = div grad. -/
def stencil (u : I → ℝ) (i : I) :=
  G.b i * (1 - u i) + ∑ j, G.w i j * (u j - u i)

/-- Zero cosmological constant. The same positive gain is inserted in
the continuum and the graph. Their link is tested by a residual,
without asserting any consistency property of the proposed stencil. -/
theorem residual (J : I → StaticTides.Jet) (R : I → MaxwellStress.Form)
    (same : ∀ i, traceAt (J i) (StaticTides.tide (J i)) = R i 0 0)
    (field : ∀ i, balance (R i) (T i) κ 0) (i : I) :
    let n := fun i => (J i).N
    op G (load κ T) n i - G.b i = lap (J i) - stencil G n i := by
  intro n
  rw [row,contracted (same i) (field i),stencil,load]
  have w : (∑ j, G.w i j * (n j - n i)) = -(∑ j, G.w i j * (n i - n j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [w]
  dsimp only [n]
  ring

/-- A computable componentwise stability factor even at nodes with
vanishing loads and no direct link to the environment. -/
theorem barrier (hq : 0 ≤ q) :
    ∃! z, op G q z = 1 ∧ 0 ≤ z := by
  obtain ⟨z,h⟩ := (bijective G hq).2 1
  exact ⟨z,⟨h,minimum G hq (by rw [h]; exact zero_le_one)⟩,
    fun _ e => (bijective G hq).1 (e.1.trans h.symm)⟩

theorem stability (hq : 0 ≤ q) (hx : Solves G q x)
    {z : I → ℝ} (hz : op G q z = 1) {ε : ℝ}
    (test : ∀ i, |op G q y i - G.b i| ≤ ε) :
    ∀ i, |y i - x i| ≤ ε * z i := by
  have above : y ≤ x + ε • z := by
    apply compare G hq
    rw [map_add,map_smul,hz,show op G q x = _ from hx]
    intro i
    simpa [add_comm] using sub_le_iff_le_add.mp (abs_le.mp (test i)).2
  have below : x - ε • z ≤ y := by
    apply compare G hq
    rw [map_sub,map_smul,hz,show op G q x = _ from hx]
    intro i
    have th := (abs_le.mp (test i)).1
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    linarith
  intro i
  have u := above i
  have l := below i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at u l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A continuum error claim requires a separate stencil-error bound.
No convergence as the set of sites changes is assumed. -/
theorem conditional_error (hk : 0 < κ) (ht : ∀ i, 0 ≤ active (T i))
    (J : I → StaticTides.Jet) (R : I → MaxwellStress.Form)
    (same : ∀ i, traceAt (J i) (StaticTides.tide (J i)) = R i 0 0)
    (field : ∀ i, balance (R i) (T i) κ 0)
    (hx : Solves G (load κ T) x) {ε : ℝ}
    (test : ∀ i, |lap (J i) - stencil G (fun j => (J j).N) i| ≤ ε) :
    ∃ z, op G (load κ T) z = 1 ∧ 0 ≤ z ∧ ∀ i, |(J i).N - x i| ≤ ε * z i := by
  have hq : 0 ≤ load κ T := fun i => mul_nonneg hk.le (ht i)
  obtain ⟨z,⟨e,nonneg⟩,_⟩ := barrier G hq
  refine ⟨z,e,nonneg,stability G (y := fun j => (J j).N) hq hx e ?_⟩
  intro i
  rw [residual G J R same field]
  exact test i

end JointSource
