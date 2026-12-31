import ExchangeSpan

/-!
Parallel composition and positive transport (Sections 2.3 and 6.6).

Two independent unit budgets have left and right compartments. In the first,
energy moves between field and spin. In the second it moves either inside the
static sector or between spin and the static sector. These are two different
assignments of ports to sectors. Neither the local accounts nor their product
use the gravitational weights. They are operational examples, with no claim
of realizing the dynamics of the field and the shell in one spacetime.
-/
noncomputable section
namespace CompositionLimits
open DimensionModels
variable {X Y Z : Type*}

/-- Sum all additive readings, keep both local step constraints and count
increases of the joint register. A cancellation can hide a local detection. -/
def parallel (a : Account X) (b : Account Y) : Account (X × Y) where
  step u v := a.step u.1 v.1 ∧ b.step u.2 v.2
  energy u := a.energy u.1 + b.energy u.2
  source u := a.source u.1 + b.source u.2
  observer u := a.observer u.1 + b.observer u.2
  memory u := a.memory u.1 + b.memory u.2
  detected u v := (a.step u.1 v.1 ∧ b.step u.2 v.2) ∧
    a.memory u.1 + b.memory u.2 ≠ a.memory v.1 + b.memory v.2
  tick u v := (a.step u.1 v.1 ∧ b.step u.2 v.2) ∧
    a.memory u.1 + b.memory u.2 < a.memory v.1 + b.memory v.2

theorem parallel_laws {a : Account X} {b : Account Y} (ha : Laws a) (hb : Laws b) :
    Laws (parallel a b) := by
  have conserve : ∀ u v, (parallel a b).step u v →
      (parallel a b).energy u = (parallel a b).energy v :=
    fun _ _ h => congrArg₂ (· + ·) (ha.conservation _ _ h.1) (hb.conservation _ _ h.2)
  refine ⟨fun u v h => ⟨h.1,conserve u v h.1,h.2⟩,
    fun _ => add_pos (ha.positive _) (hb.positive _),?_,conserve,
    fun _ _ h => ⟨h.1,h.2.ne⟩⟩
  intro u
  obtain ⟨s,o,e⟩ := ha.shares u.1
  obtain ⟨t,p,f⟩ := hb.shares u.2
  refine ⟨add_nonneg s t,add_nonneg o p,?_⟩
  simp only [parallel]
  linarith

theorem rebracket (a : Account X) (b : Account Y) (c : Account Z)
    (u v : (X × Y) × Z) :
    let l := parallel (parallel a b) c
    let r := parallel a (parallel b c)
    let e := Equiv.prodAssoc X Y Z
    l.energy u = r.energy (e u) ∧ l.source u = r.source (e u) ∧
    l.observer u = r.observer (e u) ∧ l.memory u = r.memory (e u) ∧
    (l.step u v ↔ r.step (e u) (e v)) ∧ (l.detected u v ↔ r.detected (e u) (e v)) ∧
    (l.tick u v ↔ r.tick (e u) (e v)) := by
  simp [parallel,add_assoc,and_assoc]

theorem increments (a : Account X) (b : Account Y) (u v : X × Y) :
    a.memory v.1 - a.memory u.1 + (b.memory v.2 - b.memory u.2) =
      (parallel a b).memory v - (parallel a b).memory u := by
  exact sub_add_sub_comm _ _ _ _

abbrev Cell := Set.Icc (0:ℝ) 1
abbrev State := Cell × Cell

def cell : Account Cell where
  step _ _ := True
  energy _ := 1
  source x := 1 - x.val
  observer x := x.val
  memory x := x.val
  detected x y := x.val ≠ y.val
  tick x y := x.val < y.val

theorem cell_laws : Laws cell := by
  exact ⟨fun _ _ h => ⟨trivial,rfl,h⟩,fun _ => one_pos,
    fun x => ⟨sub_nonneg.mpr x.property.2,x.property.1,sub_add_cancel _ _⟩,
    fun _ _ _ => rfl,fun _ _ h => ne_of_lt h⟩

def book := parallel cell cell
theorem laws : Laws book := parallel_laws cell_laws cell_laws

def flipCell (x : Cell) : Cell :=
  ⟨1-x.val,sub_nonneg.mpr x.property.2,sub_le_self _ x.property.1⟩
def first (u : State) : State := (flipCell u.1,u.2)
def second (u : State) : State := (u.1,flipCell u.2)

theorem reversible (u : State) :
    book.step u (first u) ∧ book.step u (second u) ∧
    first (first u) = u ∧ second (second u) = u ∧ first (second u) = second (first u) := by
  have h (x : Cell) : flipCell (flipCell x) = x := Subtype.ext (sub_sub_cancel _ _)
  exact ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,Prod.ext (h _) rfl,Prod.ext rfl (h _),rfl⟩

abbrev Row := Fin 3 → ℝ
def left (u : State) : Row := ![1-u.1.val,u.1.val,0]
def right (link : Bool) (u : State) : Row :=
  if link then ![0,1-u.2.val,u.2.val] else ![0,0,1]
def sector (link : Bool) (u : State) : Row := left u + right link u
def delta (link : Bool) (u v : State) : Row := sector link v - sector link u

/-- Apply the product plan of Section 6.6 to each of the two unit
budgets separately. The resulting plan forbids direct links 0 to 2. -/
def plan (link : Bool) (u v : State) (i j : Fin 3) : ℝ :=
  left u i * left v j + right link u i * right link v j

theorem portions (link : Bool) (u : State) :
    (∀ i, 0 ≤ left u i ∧ 0 ≤ right link u i) ∧
    ∑ i, left u i = 1 ∧ ∑ i, right link u i = 1 := by
  have x := u.1.property
  have y := u.2.property
  constructor
  · intro i
    cases link <;> fin_cases i <;> simp [left,right] <;> grind
  · cases link <;> simp [left,right,Fin.sum_univ_succ]

theorem transport (link : Bool) (u v : State) :
    (∀ i j, 0 ≤ plan link u v i j) ∧
    (∀ i, ∑ j, plan link u v i j = sector link u i) ∧
    (∀ j, ∑ i, plan link u v i j = sector link v j) ∧
    (∀ i j, plan link u v i j = plan link v u j i) ∧
    plan link u v 0 2 = 0 ∧ plan link u v 2 0 = 0 := by
  obtain ⟨hu,a,b⟩ := portions link u
  obtain ⟨hv,c,d⟩ := portions link v
  refine ⟨fun i j => add_nonneg (mul_nonneg (hu i).1 (hv j).1)
    (mul_nonneg (hu i).2 (hv j).2),?_,?_,?_,?_⟩
  · intro i
    simp [plan,sector,Finset.sum_add_distrib,← Finset.mul_sum,c,d]
  · intro j
    simp [plan,sector,Finset.sum_add_distrib,← Finset.sum_mul,a,b]
  · intro i j
    simp only [plan,mul_comm]
  · cases link <;> simp [plan,left,right]

theorem conserves (link : Bool) (u v : State) :
    ExchangeSpan.total (sector link u) = book.energy u ∧
    ExchangeSpan.total (delta link u v) = 0 := by
  have two (w : State) : ExchangeSpan.total (sector link w) = 2 := by
    obtain ⟨_,a,b⟩ := portions link w
    change ∑ i, (left w i + right link w i) = 2
    rw [Finset.sum_add_distrib,a,b,one_add_one_eq_two]
  rw [delta,map_sub,two,two]
  norm_num [book,parallel,cell]

def base : State := (⟨0,le_rfl,zero_le_one⟩,⟨0,le_rfl,zero_le_one⟩)

theorem active :
    book.tick base (first base) ∧ book.tick base (second base) ∧
    book.tick (first base) (second (first base)) ∧
    cell.tick base.1 (first base).1 ∧ cell.tick base.2 (second base).2 := by
  norm_num [book,parallel,cell,first,second,flipCell,base]

theorem isolated (u v : State) :
    delta false u v 2 = 0 ∧
    (∀ i, i ≠ 2 → plan false u v i 2 = 0 ∧ plan false u v 2 i = 0) := by
  refine ⟨by simp [delta,sector,left,right],?_⟩
  intro i h
  fin_cases i <;> simp_all [plan,left,right]

theorem two_modes :
    delta false base (first base) = ![-1,1,0] ∧
    delta true base (first base) = ![-1,1,0] ∧
    delta true (first base) (second (first base)) = ![0,-1,1] ∧
    plan true (first base) (second (first base)) 1 2 = 1 := by
  simp [delta,sector,plan,first,second,flipCell,base,left,right]
  funext i
  fin_cases i
  norm_num

def records (link : Bool) : Set Row :=
  {x | ∃ u v, book.step u v ∧ delta link u v = x}

theorem balanced (link : Bool) (x : Row) (hx : x ∈ records link) :
    ExchangeSpan.total x = 0 := by
  obtain ⟨u,v,_,rfl⟩ := hx
  exact (conserves link u v).2

/-- Two recorded ticks already span the entire zero-total plane. -/
theorem full_span :
    Submodule.span ℝ (records true) = LinearMap.ker ExchangeSpan.total := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun x h => LinearMap.mem_ker.mpr (balanced true x h))
  intro x hx
  have h : x 0 + (x 1 + x 2) = 0 := by
    simpa [ExchangeSpan.total,Fin.sum_univ_succ] using LinearMap.mem_ker.mp hx
  have a : ![(-1:ℝ),1,0] ∈ records true :=
    ⟨base,first base,active.1.1,two_modes.2.1⟩
  have b : ![(0:ℝ),-1,1] ∈ records true :=
    ⟨first base,second (first base),active.2.2.1.1,two_modes.2.2.1⟩
  have split : x = (-x 0) • ![(-1:ℝ),1,0] + x 2 • ![(0:ℝ),-1,1] := by
    funext i
    fin_cases i <;> simp
    linarith
  exact split.symm ▸ (Submodule.add_mem (Submodule.span ℝ (records true))
    (Submodule.smul_mem _ (-x 0) (Submodule.subset_span a))
    (Submodule.smul_mem _ (x 2) (Submodule.subset_span b)))

/-- The end-to-end transfer is in the span exactly when the second cell
crosses the sector boundary, despite both cells admitting ticks in either case. -/
theorem crossing_iff (link : Bool) :
    ExchangeSpan.unit (0 : Fin 3) - ExchangeSpan.unit 2 ∈
      Submodule.span ℝ (records link) ↔ link = true := by
  cases link
  · have cut : Submodule.span ℝ (records false) ≤
        LinearMap.ker (LinearMap.proj 2 : Row →ₗ[ℝ] ℝ) := by
      apply Submodule.span_le.mpr
      rintro x ⟨u,v,_,rfl⟩
      exact LinearMap.mem_ker.mpr (isolated u v).1
    constructor
    · intro h
      have e := LinearMap.mem_ker.mp (cut h)
      norm_num [ExchangeSpan.unit,Pi.single_apply] at e
    · simp
  · rw [full_span,LinearMap.mem_ker,map_sub,ExchangeSpan.total_unit,
      ExchangeSpan.total_unit,sub_self]
    simp

def weight (p b k : ℝ) : Row →ₗ[ℝ] ℝ :=
  p • LinearMap.proj 0 + b • LinearMap.proj 1 + k • LinearMap.proj 2

theorem discrepancy (p b k : ℝ) :
    |k - p| ≤ |weight p b k (delta true base (first base))| +
      |weight p b k (delta true (first base) (second (first base)))| := by
  rw [two_modes.2.1,two_modes.2.2.1]
  simpa [weight,sub_eq_neg_add,add_comm] using abs_sub_le k b p

theorem weighted (link : Bool) (p b k : ℝ) :
    (∀ x ∈ records link, weight p b k x = 0) ↔ b = p ∧ (link = true → k = p) := by
  constructor
  · intro h
    have fst : ![(-1:ℝ),1,0] ∈ records link := by
      refine ⟨base,first base,active.1.1,?_⟩
      cases link
      · exact two_modes.1
      · exact two_modes.2.1
    have e := h _ fst
    simp [weight] at e
    refine ⟨by linarith,?_⟩
    rintro rfl
    have f := h _ ⟨first base,second (first base),active.2.2.1.1,two_modes.2.2.1⟩
    simp [weight] at f
    linarith
  · rintro ⟨rfl,h⟩ x hx
    have s := balanced link x hx
    simp [ExchangeSpan.total,Fin.sum_univ_succ] at s
    simp [weight]
    cases link
    · obtain ⟨u,v,_,eq⟩ := hx
      have zero : x 2 = 0 := eq ▸ (isolated u v).1
      rw [zero,mul_zero,add_zero,← mul_add]
      rw [zero,add_zero] at s
      rw [s,mul_zero]
    · rw [h rfl,← mul_add,← mul_add,add_assoc,s,mul_zero]

/-- Same underlying composition, steps and registers. The allowed sector
labels distinguish two hypotheses. With an isolated static sector the
weighted balance can hold for unequal coefficients. With the bridge active
even the existence of a middle weight requires agreement. The coefficients
come from separately prepared model runs. A joint physical flow remains open. -/
theorem separation :
    ∃ d : ThreeRoutes.Design, ∃ ok : ThreeRoutes.Allowed d 1,
      ∃ ol : ThreeRoutes.Allowed d 2,
      ThreeRoutes.gain d = 1 ∧ ThreeRoutes.Contrast d ok ol ∧
      Laws book ∧
      ExchangeSpan.Compatible (records false) (weight (ThreeRoutes.gain d) 1 2) ∧
      ¬ ∃ b : ℝ, ∀ x ∈ records true, weight (ThreeRoutes.gain d) b 2 x = 0 := by
  obtain ⟨d,_,_,_,p,ok,ol,h⟩ := ThreeRoutes.witness
  refine ⟨d,ok,ol,p,h,laws,⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [weight,ExchangeSpan.unit,Pi.single_apply,p]
  · exact (weighted _ _ _ _).mpr ⟨p.symm,by simp⟩
  · rintro ⟨b,hb⟩
    have e := ((weighted _ _ _ _).mp hb).2 rfl
    linarith

end CompositionLimits
