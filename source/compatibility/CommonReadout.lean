import EventTime
import ClockNetwork
import PhaseSolve
import InternalScan

/- Known event correspondences, with no restriction to affine conversions.
   Strict order is required only on the observed range. -/
noncomputable section
namespace CommonReadout
open Filter
open scoped Topology
variable {E I : Type*}

def Aligned (T x : E → ℝ) :=
  ∃ f : Set.range T → ℝ, StrictMono f ∧ ∀ e, x e = f (Set.rangeFactorization T e)

theorem aligned_iff (T x : E → ℝ) :
    Aligned T x ↔ ∀ u v, T u ≤ T v ↔ x u ≤ x v := by
  constructor
  · rintro ⟨f,h,e⟩ u v
    rw [e u, e v]
    exact (h.le_iff_le (a:=Set.rangeFactorization T u) (b:=Set.rangeFactorization T v)).symm
  · intro h
    choose g hg using fun r : Set.range T => r.property
    refine ⟨fun r => x (g r),?_,?_⟩
    · intro u v l
      apply lt_of_not_ge
      rw [← h,hg,hg]
      exact not_le.mpr l
    · intro u
      apply le_antisymm
      · rw [← h,hg];exact le_rfl
      · rw [← h,hg];exact le_rfl

theorem shared_iff (r : I) (x : I → E → ℝ) :
    (∃ T, ∀ i, Aligned T (x i)) ↔
      ∀ i u v, x r u ≤ x r v ↔ x i u ≤ x i v := by
  constructor
  · rintro ⟨T,h⟩ i u v
    exact ((aligned_iff _ _ |>.mp (h r)) u v).symm.trans ((aligned_iff _ _ |>.mp (h i)) u v)
  · exact fun h => ⟨x r,fun i => (aligned_iff _ _).mpr (h i)⟩

theorem freedom {T U x : E → ℝ} (p : Aligned T x) (q : Aligned U x) :
    Aligned T U := (aligned_iff _ _).mpr (fun u v =>
    ((aligned_iff _ _ |>.mp p) u v).trans ((aligned_iff _ _ |>.mp q) u v).symm)

theorem nonlinear :
    Aligned (fun t : ℝ => t) (fun t => t^3) ∧ ¬ ∃ a b : ℝ, ∀ t : ℝ, t^3 = a*t+b := by
  constructor
  · apply (aligned_iff _ _).mpr
    intro u v
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.symm
  · rintro ⟨a,b,h⟩
    linarith [h 0,h 1,h 2]

-- The pairing with events is additional input, even when both clocks run.
theorem arbitrary_parameters {κ m g Q L ρ n d R J : ℝ}
    (hq : 1/2 < Q) (hr : 1/2 < R)
    (hl : L^2=2*κ*(9+Q^2)) (hj : J^2=2*ρ*(9+R^2)) :
    ∃ γ δ : GravityFlow.Path, PhaseResponse.Run γ Q L κ m g ∧
      PhaseResponse.Run δ R J ρ n d ∧
      ∃ I : Set ℝ, I ∈ 𝓝 (0:ℝ) ∧
        Aligned (fun t : I => PhaseResponse.clock γ t) (fun t => PhaseResponse.clock δ t) := by
  have hp : 0 < Q := by linarith
  have ht : 0 < R := by linarith
  obtain ⟨γ,h⟩ := PhaseResponse.experiment κ m g Q L (by rwa [abs_of_pos hp]) hl
  obtain ⟨δ,k⟩ := PhaseResponse.experiment ρ n d R J (by rwa [abs_of_pos ht]) hj
  refine ⟨γ,δ,h,k,?_⟩
  have u := (CoupledAnchor.data h.1 hl m g).2.2.1
  have v := (CoupledAnchor.data k.1 hj n d).2.2.1
  obtain ⟨S,hs,rs,_⟩ := h.2.2
  obtain ⟨T,ht',rt,_⟩ := k.2.2
  have a := rs.2.2.1 (u.symm ▸ hp)
  have b := rt.2.2.1 (v.symm ▸ ht)
  refine ⟨S ∩ T,inter_mem hs ht',(aligned_iff _ _).mpr ?_⟩
  intro x y
  exact (a.le_iff_le x.property.1 y.property.1).trans (b.le_iff_le x.property.2 y.property.2).symm

-- Compare the two reconstructions on the SAME solutions. The field-and-spin
-- scan may have undergone a nonlinear parameter change; the four phase
-- recordings are in a common unknown affine calibration.
open PhaseResponse PhaseSolve
theorem cross {Q L κ m g a s : ℝ} {φ : InternalScan.Signal} {pp np pn nn : GravityFlow.Path}
    (h : Run pp Q L κ m g) (i : Run np (-Q) L κ m g)
    (j : Run pn Q (-L) κ m g) (k : Run nn (-Q) (-L) κ m g)
    (hq : 0 < Q) (hl : L ≠ 0) (hm : m ≠ 0) (hg : g ≠ 0)
    (ha : 0 < a) (hs : 0 < s) (hφ : InternalScan.Regular φ) (b₁ b₂ b₃ b₄ : ℝ) :
    let t := measure (report pp a s b₁) (report np a s b₂) (report pn a s b₃) (report nn a s b₄)
    let v := InternalScan.observe pp φ
    gravity t = InternalScan.recoverK v ∧ ratio t = v.U ∧
      mass t = InternalScan.recoverQ v * v.U ∧ interaction t = InternalScan.recoverQ v * v.Z ∧
      v.D = 24 * gravity t * mass t * v.Z := by
  intro t v
  have ht : t = model Q L m g a s := measured h i j k a s b₁ b₂ b₃ b₄
  obtain ⟨_,_,_,m',g',_,κ'⟩ := solve hs ha hq hl hm hg h.2.1
  have r := (reduced hs ha hq hl hm hg h.2.1).1
  obtain ⟨h0,con,I,hi,joint,dyn⟩ := h
  have P : InternalScan.Run pp Q L κ m g :=
    ⟨h0,hq.ne',con,eventually_of_mem hi (fun _ e => (dyn _ e).1),I,hi,joint⟩
  obtain ⟨_,mu,gu,_,ku,du⟩ := InternalScan.recover P hφ hq
  have hu : v.U = m/Q := by dsimp only [v];rw [InternalScan.readings P hφ];rfl
  rw [ht,κ',m',g',r]
  exact ⟨ku.symm,hu.symm,mu.symm,gu.symm,by rw [← ku,← mu];exact du⟩

-- An actual event record must meet both the ordinal and network constraints.
open ClockNetwork
theorem network_iff {G : I → I → Chart → Prop} {r : I}
    (conn : Connected G r) (W S : E → E → Prop) (x : E → I → ℝ)
    (active : ∃ e f, S e f) :
    (∃ (T : E → ℝ) (C : I → Chart), EventTime.Marks W S T ∧ Fits G C ∧
      ∀ e i, x e i = view (C i) (T e)) ↔
    (∀ e, Event G (x e)) ∧ EventTime.Marks W S (fun e => x e r) := by
  constructor
  · rintro ⟨T,C,ord,fit,h⟩
    refine ⟨?_,?_,?_⟩
    · intro e i j p ij
      rw [h,h]
      exact fit (T e) i j p ij
    · intro e f w
      dsimp only
      rw [h,h]
      exact (oriented _).monotone (ord.1 e f w)
    · intro e f s
      dsimp only
      rw [h,h]
      exact oriented _ (ord.2 e f s)
  · rintro ⟨h,ord⟩
    obtain ⟨e,f,lt⟩ := active
    obtain ⟨D,d⟩ := (two_events conn).mpr ⟨_,_,h e,h f,(ord.2 e f lt).ne⟩
    obtain ⟨C,⟨fit,base⟩,_⟩ := calibrated conn (necessary d r)
    refine ⟨_,C,ord,fit,?_⟩
    intro z i
    obtain ⟨p,hp⟩ := conn i
    have H := travel (fit (x z r)) hp
    rw [base,unit_view] at H
    exact (travel (h z) hp).trans H.symm

-- Exact transcription of the central ratios printed by BACON (Nature 2021).
-- The order of the fractions is fixed here. This checks rates, not offsets.
def ay : ℝ := 2162887127516663703 / 10^18
def ys : ℝ := 12075070393433378482 / 10^19
def ast : ℝ := 2611701431781463025 / 10^18

theorem triangle {u v w : ℝ} (a : 0 < u) (b : 0 < v) :
    (∃ A Y S : ℝ, 0 < A ∧ 0 < Y ∧ 0 < S ∧ A = u*Y ∧ Y = v*S ∧ A = w*S) ↔ u*v=w := by
  constructor
  · rintro ⟨_,_,S,_,_,hp,h,i,j⟩
    rw [i,← mul_assoc] at h
    exact mul_right_cancel₀ hp.ne' (h.symm.trans j)
  · rintro rfl
    exact ⟨u*v,v,1,mul_pos a b,b,one_pos,rfl,(mul_one _).symm,(mul_one _).symm⟩

theorem printed_data :
    6/10^19 < 1-ay*ys/ast ∧ 1-ay*ys/ast < 61/10^20 ∧
    ay*ys ≠ ast ∧ |ay*ys-ast| < 21/10^18 := by
  norm_num [ay,ys,ast,abs_lt]

end CommonReadout
