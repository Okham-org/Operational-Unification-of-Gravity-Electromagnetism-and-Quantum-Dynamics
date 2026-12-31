import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Synchronizing readings rather than just intervals.
    Edges may be missing, duplicated, directed and inhomogeneous.
    Backwards traversal is a use of the inverse equation. -/
noncomputable section
namespace ClockNetwork

structure Chart where
  rate : ℝ
  offset : ℝ
  pos : 0 < rate

def view (p : Chart) (t : ℝ) := p.rate * t + p.offset
def unit : Chart := ⟨1, 0, one_pos⟩
def comp (q p : Chart) : Chart :=
  ⟨q.rate * p.rate, q.rate * p.offset + q.offset, mul_pos q.pos p.pos⟩
def back (p : Chart) : Chart :=
  ⟨1/p.rate, -p.offset/p.rate, one_div_pos.mpr p.pos⟩

theorem unit_view (t : ℝ) : view unit t = t := by simp [view, unit]

theorem comp_view (q p : Chart) (t : ℝ) :
    view (comp q p) t = view q (view p t) := by
  simp only [comp, view]
  ring

theorem back_view (p : Chart) (t : ℝ) : view (back p) (view p t) = t := by
  simp only [view, back]
  field_simp [p.pos.ne']
  ring

theorem view_back (p : Chart) (t : ℝ) : view p (view (back p) t) = t := by
  simp only [view, back]
  field_simp [p.pos.ne']
  ring

theorem two_marks {p q : Chart} {s t : ℝ} (hst : s ≠ t)
    (hs : view p s = view q s) (ht : view p t = view q t) : p = q := by
  unfold view at hs ht
  have eq : (p.rate-q.rate)*(s-t) = 0 := by linarith
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hst))
  have ho : p.offset = q.offset := by rw [hr] at hs; exact add_left_cancel hs
  cases p
  cases q
  congr

theorem ext {p q : Chart} (h : ∀ t, view p t = view q t) : p = q :=
  two_marks zero_ne_one (h 0) (h 1)

theorem oriented (p : Chart) : StrictMono (view p) := by
  intro s t h
  exact add_lt_add_left (mul_lt_mul_of_pos_left h p.pos) _

variable {I : Type*}
def Event (E : I → I → Chart → Prop) (x : I → ℝ) :=
  ∀ i j p, E i j p → x j = view p (x i)
def Rates (E : I → I → Chart → Prop) (N : I → ℝ) :=
  (∀ i, 0 < N i) ∧ ∀ i j p, E i j p → N j = p.rate * N i
def Fits (E : I → I → Chart → Prop) (C : I → Chart) :=
  ∀ t : ℝ, Event E (fun i => view (C i) t)

inductive Walk (E : I → I → Chart → Prop) : I → I → Chart → Prop where
  | here (i) : Walk E i i unit
  | edge {i j p} : E i j p → Walk E i j p
  | reverse {i j p} : Walk E i j p → Walk E j i (back p)
  | append {i j k p q} : Walk E i j p → Walk E j k q → Walk E i k (comp q p)

def Connected (E : I → I → Chart → Prop) (b : I) := ∀ j, ∃ p, Walk E b j p
def ClosedAt (E : I → I → Chart → Prop) (b : I) := ∀ p, Walk E b b p → p = unit

variable {E : I → I → Chart → Prop} {b i j : I} {p q : Chart}
  {C D : I → Chart} {x y : I → ℝ}

theorem travel (hx : Event E x) (h : Walk E i j p) : x j = view p (x i) := by
  induction h with
  | here => exact (unit_view _).symm
  | edge he => exact hx _ _ _ he
  | reverse _ ih => rw [ih, back_view]
  | append _ _ u v => rw [v, u, comp_view]

theorem necessary (h : Fits E C) (i : I) : ClosedAt E i := by
  intro p walk
  apply ext
  intro t
  have eq := travel (h (view (back (C i)) t)) walk
  rw [view_back] at eq
  exact eq.symm.trans (unit_view t).symm

theorem same_path (loops : ClosedAt E b) (h : Walk E b i p) (k : Walk E b i q) :
    p = q := by
  have eq := loops _ (h.append k.reverse)
  apply ext
  intro t
  have v := congrArg (fun z => view z t) eq
  rw [comp_view, unit_view] at v
  exact (view_back q (view p t)).symm.trans (congrArg (view q) v)

theorem calibrated (conn : Connected E b) (loops : ClosedAt E b) :
    ∃! C, Fits E C ∧ C b = unit := by
  choose F walk using conn
  refine ⟨F, ⟨?_, loops _ (walk b)⟩, ?_⟩
  · intro t i j p h
    change view (F j) t = view p (view (F i) t)
    rw [same_path loops (walk j) ((walk i).append (.edge h)), comp_view]
  · rintro G ⟨fit, base⟩
    funext j
    apply ext
    intro t
    have h := travel (fit t) (walk j)
    rwa [base, unit_view] at h

theorem fits_iff (conn : Connected E b) : (∃ C, Fits E C) ↔ ClosedAt E b := by
  constructor
  · rintro ⟨C,h⟩
    exact necessary h b
  · intro loops
    obtain ⟨C, h, _⟩ := calibrated conn loops
    exact ⟨C,h.1⟩

theorem two_events (conn : Connected E b) :
    (∃ C, Fits E C) ↔ ∃ x y, Event E x ∧ Event E y ∧ x b ≠ y b := by
  constructor
  · rintro ⟨C,fit⟩
    exact ⟨_,_,fit 0,fit 1,(oriented (C b)).injective.ne zero_ne_one⟩
  · rintro ⟨x,y,hx,hy,hxy⟩
    apply (fits_iff conn).mpr
    intro p walk
    exact two_marks hxy ((travel hx walk).symm.trans (unit_view _).symm)
      ((travel hy walk).symm.trans (unit_view _).symm)

theorem change_base (h : Fits E C) (a : Chart) :
    Fits E (fun i => comp (C i) a) := by
  intro t i j p edge
  dsimp only
  rw [comp_view, comp_view]
  exact h _ _ _ _ edge

theorem gauge (conn : Connected E b) (h : Fits E C) (k : Fits E D) :
    ∃! a : Chart, ∀ i, D i = comp (C i) a := by
  refine ⟨comp (back (C b)) (D b), ?_, ?_⟩
  · intro i
    obtain ⟨p, path⟩ := conn i
    apply ext
    intro t
    rw [comp_view, comp_view]
    have w := travel (h (view (back (C b)) (view (D b) t))) path
    rw [view_back] at w
    exact (travel (k t) path).trans w.symm
  · intro a ha
    apply ext
    intro t
    rw [comp_view, ha b, comp_view, back_view]

theorem rates_event :
    (∃ C, Fits E C) ↔ (∃ N, Rates E N) ∧ ∃ x, Event E x := by
  constructor
  · rintro ⟨C, h⟩
    refine ⟨⟨fun i => (C i).rate, fun i => (C i).pos, ?_⟩, ⟨_, h 0⟩⟩
    intro i j p e
    have he : C j = comp p (C i) := by
      apply ext
      intro t
      rw [comp_view]
      exact h t i j p e
    change (C j).rate = p.rate * (C i).rate
    rw [he]
    rfl
  · rintro ⟨⟨N,hn⟩,⟨x,hx⟩⟩
    refine ⟨fun i => ⟨N i,x i,hn.1 i⟩,?_⟩
    intro t i j p h
    simp only [view, hn.2 i j p h, hx i j p h]
    ring


/-- With compatible rates, dividing the observed offset by the destination
    rate converts it to a difference of potentials, not a raw additive delay. -/
theorem offset_potential {N : I → ℝ} (h : Rates E N) :
    (∃ C, Fits E C) ↔
      ∃ z : I → ℝ, ∀ i j p, E i j p → p.offset / N j = z j - z i := by
  rw [rates_event, and_iff_right ⟨N,h⟩]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x i/N i, ?_⟩
    intro i j p e
    dsimp only
    rw [hx i j p e,h.2 i j p e, view]
    field_simp [p.pos.ne', (h.1 i).ne']
    ring
  · rintro ⟨z,hz⟩
    refine ⟨fun i => N i * z i,?_⟩
    intro i j p e
    have eq := (div_eq_iff (h.1 j).ne').mp (hz i j p e)
    dsimp only
    rw [view,eq,h.2 i j p e]
    ring

/-- Returning two different marks at the base is an exact test. -/
theorem two_returns (conn : Connected E b) (s t : ℝ) (hst : s ≠ t) :
    (∃ C, Fits E C) ↔
      ∀ p, Walk E b b p → view p s = s ∧ view p t = t := by
  rw [fits_iff conn]
  constructor
  · intro test p w
    rw [test p w,unit_view,unit_view]
    exact ⟨rfl,rfl⟩
  · intro test p w
    obtain ⟨hs,ht⟩ := test p w
    exact two_marks hst (hs.trans (unit_view _).symm) (ht.trans (unit_view _).symm)

/-- Four directed comparisons with the last label freely chosen. -/
inductive Site where
  | A | B | C | D
open Site
inductive Square (z : Chart) : Site → Site → Chart → Prop where
  | ab : Square z A B unit
  | bc : Square z B Site.C unit
  | cd : Square z Site.C Site.D unit
  | da : Square z Site.D A z

def color : Site → Bool
  | A | Site.C => false
  | B | Site.D => true

def adjacent (z : Chart) (i j : Site) :=
  ∃ p, Square z i j p ∨ Square z j i p

theorem alternate (z : Chart) {i j : Site} (e : adjacent z i j) :
    color i = !(color j) := by
  rcases e with ⟨p,h|h⟩ <;> cases h <;> rfl

theorem triangle_free (z : Chart) (i j k : Site)
    (a : adjacent z i j) (b : adjacent z j k) : ¬ adjacent z k i := by
  intro c
  have h := alternate z a
  rw [alternate z b, alternate z c] at h
  cases h' : color i <;> simp [h'] at h

theorem square_connected (z : Chart) : Connected (Square z) A := by
  intro i
  cases i with
  | A => exact ⟨_,.here A⟩
  | B => exact ⟨_,.edge .ab⟩
  | C => exact ⟨_,.append (.edge .ab) (.edge .bc)⟩
  | D => exact ⟨_,.reverse (.edge .da)⟩

theorem square_event (z : Chart) (x : Site → ℝ) (h : Event (Square z) x) :
    x A = view z (x A) := by
  have a := h _ _ _ .ab
  have b := h _ _ _ .bc
  have c := h _ _ _ .cd
  have d := h _ _ _ .da
  rwa [c,b,a,unit_view,unit_view,unit_view] at d

def shift (d : ℝ) : Chart := ⟨1,d,one_pos⟩

theorem square_offset (d : ℝ) :
    Rates (Square (shift d)) (fun _ => 1) ∧
    ((∃ F, Fits (Square (shift d)) F) ↔ d = 0) := by
  constructor
  · refine ⟨fun _ => one_pos,?_⟩
    intro i j p e
    cases e <;> simp [unit, shift]
  · constructor
    · rintro ⟨F, fit⟩
      have h := square_event _ _ (fit 0)
      simp [view,shift] at h
      exact h
    · rintro rfl
      refine ⟨fun _ => unit,?_⟩
      intro t i j p e
      cases e <;> simp [unit,view,shift]

def double : Chart := ⟨2,0,by norm_num⟩

theorem one_mark_blind :
    Event (Square double) (fun _ => 0) ∧ ¬ ∃ F, Fits (Square double) F := by
  constructor
  · intro i j p e
    cases e <;> simp [double,unit,view]
  · intro fit
    obtain ⟨x,y,hx,hy,hxy⟩ := (two_events (square_connected double)).mp fit
    have h := square_event _ _ hx
    have k := square_event _ _ hy
    simp only [double,view] at h k
    exact hxy (by linarith)


/- A scalar signal parameter. The rate profile is already known, and
   both offset coefficients are expressed in reference time units. -/
def channel (N : I → ℝ) (pos : ∀ i, 0 < N i) (i j : I) (d k c : ℝ) : Chart :=
  ⟨N j/N i, N j*(d + k*c), div_pos (pos j) (pos i)⟩

def network (R : I → I → ℝ → ℝ → Prop)
    (N : I → ℝ) (pos : ∀ i, 0 < N i) (c : ℝ) (i j : I) (p : Chart) :=
  ∃ d k, R i j d k ∧ p = channel N pos i j d k c

def Possible (R : I → I → ℝ → ℝ → Prop) (c : ℝ) :=
  ∃ z : I → ℝ, ∀ i j d k, R i j d k → d + k*c = z j - z i

inductive Route (R : I → I → ℝ → ℝ → Prop) : I → I → ℝ → ℝ → Prop where
  | here (i : I) : Route R i i 0 0
  | edge {i j : I} {d k : ℝ} : R i j d k → Route R i j d k
  | reverse {i j : I} {d k : ℝ} : Route R i j d k → Route R j i (-d) (-k)
  | append {i j l : I} {d k a u : ℝ} : Route R i j d k → Route R j l a u →
      Route R i l (d+a) (k+u)

def Spans (R : I → I → ℝ → ℝ → Prop) (b : I) :=
  ∀ i, ∃ d k, Route R b i d k

variable {R : I → I → ℝ → ℝ → Prop} {c D₀ K₀ : ℝ}

theorem parameter_bridge (N : I → ℝ) (pos : ∀ i, 0 < N i) :
    (∃ F, Fits (network R N pos c) F) ↔ Possible R c := by
  have hr : Rates (network R N pos c) N := by
    refine ⟨pos, ?_⟩
    rintro i j p ⟨d,k,_,rfl⟩
    exact (div_mul_cancel₀ _ (pos i).ne').symm
  rw [offset_potential hr]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,fun i j d k h => ?_⟩
    have e := hz i j _ ⟨d,k,h,rfl⟩
    simpa only [channel,mul_div_cancel_left₀ _ (pos j).ne'] using e
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rintro i j p ⟨d,k,h,rfl⟩
    simp only [channel,mul_div_cancel_left₀ _ (pos j).ne',hz i j d k h]

theorem route_sum {z : I → ℝ}
    (h : ∀ i j d k, R i j d k → d + k*c = z j - z i)
    (p : Route R i j D₀ K₀) : D₀ + K₀*c = z j - z i := by
  induction p with
  | here => ring
  | edge he => exact h _ _ _ _ he
  | reverse _ ih => linear_combination -ih
  | append _ _ u v => linear_combination u + v

theorem signal_iff (conn : Spans R b) :
    Possible R c ↔ ∀ d k, Route R b b d k → d + k*c = 0 := by
  constructor
  · rintro ⟨z,hz⟩ d k w
    rw [route_sum hz w,sub_self]
  · intro test
    choose d k paths using conn
    refine ⟨fun i => d i + k i * c,?_⟩
    intro i j a u e
    dsimp only
    have h := test _ _ (((paths i).append (.edge e)).append (paths j).reverse)
    linear_combination h

/-- One sensitive loop fixes a candidate. All other loops must agree. -/
theorem sensitive (conn : Spans R b) (ref : Route R b b D₀ K₀) (hk : K₀ ≠ 0) :
    Possible R c ↔ c = -D₀/K₀ ∧ ∀ d k, Route R b b d k → d*K₀ = k*D₀ := by
  rw [signal_iff conn]
  constructor
  · intro h
    have eq := h _ _ ref
    refine ⟨(eq_div_iff hk).mpr (by linarith), ?_⟩
    intro d k p
    linear_combination K₀ * (h _ _ p) - k * eq
  · rintro ⟨rfl,h⟩ d k p
    field_simp [hk]
    linear_combination h d k p

theorem insensitive (conn : Spans R b)
    (flat : ∀ d k, Route R b b d k → k = 0) :
    Possible R c ↔ ∀ d k, Route R b b d k → d = 0 := by
  rw [signal_iff conn]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro k
  apply forall_congr'
  intro h
  simp [flat d k h]

theorem origin_freedom (scale : ∃ f : I → ℝ, ∀ i j d k, R i j d k → k = f j - f i)
    (fit : Possible R c) (other : ℝ) : Possible R other := by
  obtain ⟨f,hf⟩ := scale
  obtain ⟨z,h⟩ := fit
  refine ⟨fun i => z i + (other-c)*f i,?_⟩
  intro i j d k e
  dsimp only
  linear_combination h i j d k e + (other-c) * hf i j d k e


/-- If two different coefficients fit the data, the sensitivity is
    entirely a change of origins. This implication needs no connectivity. -/
theorem hidden_iff (fit : Possible R c) :
    (∃ other : ℝ, other ≠ c ∧ Possible R other) ↔
      ∃ f : I → ℝ, ∀ i j d k, R i j d k → k = f j - f i := by
  constructor
  · rintro ⟨u,hu,w,hw⟩
    obtain ⟨z,hz⟩ := fit
    refine ⟨fun i => (w i - z i)/(u-c), ?_⟩
    intro i j d k e
    dsimp only
    rw [← sub_div, eq_div_iff (sub_ne_zero.mpr hu)]
    linear_combination hw i j d k e - hz i j d k e
  · intro h
    exact ⟨c+1,by linarith,origin_freedom h fit _⟩

theorem identifiable_iff (conn : Spans R b) (fit : Possible R c) :
    (∀ v, Possible R v → v = c) ↔ ∃ d k, Route R b b d k ∧ k ≠ 0 := by
  constructor
  · intro h
    by_contra! hf
    have d := (insensitive conn hf).mp fit
    have bad := h (c+1) ((insensitive conn hf).mpr d)
    linarith
  · rintro ⟨d,k,path,ne⟩ v hv
    exact ((sensitive conn path ne).mp hv).1.trans
      ((sensitive conn path ne).mp fit).1.symm


/-- Conditional example. H and G are the normalized elapsed readings on
    two directed links. L and M are separately calibrated path lengths.
    There are no further delays. v is the stipulated common signal speed. -/
def RoundTrip (H G L M v : ℝ) :=
  ∃ z : ℝ, H = z + L/v ∧ G = -z + M/v

theorem travel_pair {H G L M v : ℝ} (hv : 0 < v) :
    RoundTrip H G L M v ↔ (H+G)*v = L+M := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    field_simp [hv.ne']
    ring
  · intro h
    refine ⟨H-L/v,by ring,?_⟩
    field_simp [hv.ne']
    linear_combination h

theorem speed_readout {H G L M v : ℝ} (hv : 0 < v) (length : 0 < L+M) :
    RoundTrip H G L M v ↔ 0 < H+G ∧ v = (L+M)/(H+G) := by
  rw [travel_pair hv]
  constructor
  · intro h
    have pos : 0 < H+G := by
      by_contra! hle
      exact (mul_nonpos_of_nonpos_of_nonneg hle hv.le).not_gt (h.symm ▸ length)
    exact ⟨pos,(eq_div_iff pos.ne').mpr ((mul_comm _ _).trans h)⟩
  · rintro ⟨p,h⟩
    exact (mul_comm _ _).trans ((eq_div_iff p.ne').mp h)

theorem length_freedom {H G L M v : ℝ} (hv : 0 < v) {a : ℝ} (ha : 0 < a) :
    RoundTrip H G (a*L) (a*M) (a*v) ↔ RoundTrip H G L M v := by
  rw [travel_pair (mul_pos ha hv), travel_pair hv]
  rw [← mul_add, mul_left_comm (H+G) a v]
  exact mul_right_inj' ha.ne'

end ClockNetwork
