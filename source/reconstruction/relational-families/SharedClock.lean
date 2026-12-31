import Experiments
import ShareWitness
import ClockRecovery
import FreeStationary

/-!
Two independently parametrized experiments use one calibrated correspondence
x = b and one unknown gain. Their clock is an observation interface, not a
claim that the two systems dynamically source each other.
-/
noncomputable section
namespace SharedClock
open Real Set Filter Experiments
open GravityFlow (Path b)
open PhysicalPairs (Trial)
open MagneticPair (record)
open scoped Topology

structure Bench where
  B : ℝ
  pos : 0 < B
  κ : ℝ
  m : ℝ
  g : ℝ
  l : ℝ
  γ : Path
  ε : ℝ
  path : Trial κ m g l γ ε
  c : ℝ
  gain : 0 < c

abbrev Four := ℝ × ℝ × ℝ × ℝ
abbrev Data := Four × ℝ
variable (p : Bench)

def memory (s : ℝ) := record.memory (ShareWitness.state p.B p.pos s)
def share (s : ℝ) := record.observer (ShareWitness.state p.B p.pos s)
def dial (t : ℝ) := ClockRecovery.clock p.c p.γ t
def fields (t : ℝ) := ClockRecovery.readings p.c p.γ t

/-- Only responses, clock values and their known normalizations enter
    the readout. Neither a parameter nor a private time is output. -/
def bench : Experiment (ℝ × ℝ) ℝ Data where
  allowed u := u.1 ∈ Icc 0 (π/2/p.B) ∧ u.2 ∈ Ioo 0 p.ε ∧
    memory p u.1 = b p.γ u.2
  clock u := dial p u.2
  value u := (fields p u.2, share p u.1 / (dial p u.2)^2)

def slope : Four := (-(2*p.m)/p.c, 2*p.g/p.c, p.l/p.c, 24*p.κ*p.m*p.g/p.c)
def leading : Data := (slope p, (p.B/p.c)^2/2)

theorem normalized {s t : ℝ} (e : memory p s = b p.γ t) (h : 0 < dial p t) :
    share p s / (dial p t)^2 = (p.B/p.c)^2/2 := by
  have H : share p s = (p.B*memory p s)^2/2 := ShareWitness.reading _ _ s
  rw [H,e]
  unfold dial ClockRecovery.clock at *
  have nz := p.gain.ne'
  have nz' : b p.γ t ≠ 0 := right_ne_zero_of_mul h.ne'
  field_simp

theorem single {a : ℝ} (ha : 0 < a) {v w : Data}
    (hv : answers (bench p) a v) (hw : answers (bench p) a w) : v = w := by
  obtain ⟨⟨s,t⟩,⟨_,ht,e⟩,r,rfl⟩ := hv
  obtain ⟨⟨z,u⟩,⟨_,hu,f⟩,k,rfl⟩ := hw
  change dial p t = a at r
  change dial p u = a at k
  have sub : Ioo (0:ℝ) p.ε ⊆ Ioo (-p.ε) p.ε :=
    Ioo_subset_Ioo (neg_nonpos.mpr p.path.sol.positive.le) le_rfl
  have eq : t = u := (ClockRecovery.increasing p.path p.gain).injOn (sub ht) (sub hu)
    (r.trans k.symm)
  change (fields p t,share p s / (dial p t)^2) = (fields p u,share p z / (dial p u)^2)
  rw [normalized p e (r.symm ▸ ha),normalized p f (k.symm ▸ ha),eq]

theorem scale_event {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0:ℝ), P x) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), P (a/p.c) := by
  obtain ⟨r,hr,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r*p.c,mul_pos hr p.gain,?_⟩
  exact fun _ ha => sub ⟨div_pos ha.1 p.gain,(div_lt_iff₀ p.gain).mpr ha.2⟩

/-- Positive requests sufficiently near zero are actually attained.
    The limit is taken in the common clock, not in either private time. -/
theorem attained {U : Set Data} (hU : U ∈ 𝓝 (leading p)) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ y ∈ U, answers (bench p) a y := by
  have conv : Tendsto (fun t => (fields p t,(p.B/p.c)^2/2)) (𝓝[>] 0) (𝓝 (leading p)) :=
    (show Tendsto (fields p) (𝓝[>] 0) (𝓝 (slope p)) from
      ClockRecovery.slopes p.path p.gain).prodMk_nhds tendsto_const_nhds
  have hit := PhysicalPairs.reaches p.path (P := fun t => (fields p t,(p.B/p.c)^2/2) ∈ U)
    (conv.eventually (eventually_mem_set.mpr hU))
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (1/p.B) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨_,one_div_pos.mpr p.pos,Subset.rfl⟩
  filter_upwards [scale_event p hit,scale_event p small,self_mem_nhdsWithin] with a hv hx ha
  obtain ⟨t,ht,bt,v⟩ := hv
  obtain ⟨s,hs,_,eq,_⟩ := ShareWitness.hit p.B p.pos _ hx.1 hx.2.le
  have e : memory p s = b p.γ t := eq.trans bt.symm
  have d : dial p t = a := by
    unfold dial ClockRecovery.clock
    rw [bt,mul_div_cancel₀ _ p.gain.ne']
  exact ⟨_,v,(s,t),⟨hs,ht,e⟩,d,Prod.ext rfl (normalized p e (d.symm ▸ ha))⟩

def Agree (q : Bench) :=
  ∀ᶠ a in 𝓝[>] (0:ℝ), answers (bench p) a = answers (bench q) a

variable {p} {q : Bench}

theorem same_leading (h : Agree p q) : leading p = leading q := by
  by_contra ne
  obtain ⟨U,V,hu,hv,sep⟩ := t2_separation_nhds ne
  obtain ⟨a,ha,eq,⟨x,hx,ax⟩,⟨y,hy,ay⟩⟩ :=
    ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
      (h.and ((attained p hu).and (attained q hv)))).exists
  rw [eq] at ax
  exact Set.disjoint_left.mp sep hx ((single q ha ax ay).symm ▸ hy)

theorem calibration (h : leading p = leading q) (ne : p.κ*p.m*p.g ≠ 0) :
    p.c = q.c ∧ p.κ = q.κ ∧ p.m = q.m ∧ p.g = q.g ∧ p.l = q.l ∧ p.B = q.B := by
  have f : slope p = slope q := congrArg Prod.fst h
  have eq : (p.B/p.c)^2/2 = (q.B/q.c)^2/2 := congrArg Prod.snd h
  have obs : Tendsto (fields p) (𝓝[>] 0) (𝓝 (slope q)) :=
    f ▸ (show Tendsto (fields p) (𝓝[>] 0) (𝓝 (slope p)) from
      ClockRecovery.slopes p.path p.gain)
  obtain ⟨c,k,m,g,l⟩ := ClockRecovery.identify p.path p.gain obs ne q.path q.gain
    (ClockRecovery.slopes q.path q.gain)
  have r := (pow_left_inj₀ (div_pos p.pos p.gain).le (div_pos q.pos q.gain).le
    (by decide : (2:ℕ) ≠ 0)).mp (by linarith)
  rw [c] at r
  exact ⟨c,k,m,g,l,(div_left_inj₀ q.gain.ne').mp r⟩

theorem identify (h : Agree p q) (ne : p.κ*p.m*p.g ≠ 0) :
    p.c = q.c ∧ p.κ = q.κ ∧ p.m = q.m ∧ p.g = q.g ∧ p.l = q.l ∧ p.B = q.B :=
  calibration (same_leading h) ne

theorem profile_identifies
    (h : CommonRecord.profile (atlas bench) ⟨p,none⟩ =
      CommonRecord.profile (atlas bench) ⟨q,none⟩) (ne : p.κ*p.m*p.g ≠ 0) :
    p.c = q.c ∧ p.κ = q.κ ∧ p.m = q.m ∧ p.g = q.g ∧ p.l = q.l ∧ p.B = q.B :=
  identify (Eventually.of_forall (congrFun ((same_iff bench p q).mp h))) ne

end SharedClock
