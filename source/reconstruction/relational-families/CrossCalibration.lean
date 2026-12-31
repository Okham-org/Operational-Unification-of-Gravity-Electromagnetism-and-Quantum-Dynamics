import SharedClock
import FormComposition
import Selection

/-!
Relative orientation changes the magnetic pullback while the spinor
plane is held fixed. The two real periods can calibrate a separate
experiment using the same positive magnetic coefficient. All links
between experiments and the real period probes are additional data.
-/
noncomputable section
namespace CrossCalibration
open FormComposition Relational SharedClock ActionInterval Set

def projected (d B h U N : ℝ) (x v : Plane) (r u : ℝ) :=
  MagneticPair.L B (d*x.1) N (d*v.1,v.2) +
  SectorSelection.quantumFamily (spin x r) U h N (spin v u)

theorem pullback (d B h U N : ℝ) (x v : Plane) (r u : ℝ) :
    projected d B h U N x v r u - projected d 0 0 U N x v r u = omega (d*B) h x v := by
  unfold projected SectorSelection.quantumFamily MagneticPair.L omega
  rw [spin_kinetic]
  ring

def period (s d B h : ℝ) := sumCost (edge (omega (d*B) h)) (0,0) (square s)

/-- Two simultaneous orientations, measured in the same real action units. -/
theorem split (s B h : ℝ) (hs : s ≠ 0) :
    (period s 1 B h - period s (-1) B h) / (2*s^2) = B ∧
    -(period s 1 B h + period s (-1) B h) / (4*s^2) = h := by
  unfold period
  rw [square_period,square_period]
  constructor <;> field_simp <;> ring

/-- Two distinct relative projections are necessary and sufficient for
    this pair of probes to identify both coefficients on the whole plane. -/
theorem rank (s d e : ℝ) (hs : s ≠ 0) :
    Function.Injective (fun x : ℝ × ℝ =>
      (period s d x.1 x.2,period s e x.1 x.2)) ↔ d ≠ e := by
  constructor
  · intro inj eq
    subst e
    have H := @inj (0,0) (2,d) (by simp [period,square_period,mul_comm])
    norm_num at H
  · intro ne
    rintro ⟨B,h⟩ ⟨C,k⟩ H
    simp only [period,square_period,Prod.mk.injEq,mul_left_inj' (pow_ne_zero 2 hs)] at H
    have eq : B = C := mul_left_cancel₀ (sub_ne_zero.mpr ne) (by
      linear_combination H.1 - H.2)
    exact Prod.ext eq (by dsimp; rw [eq] at H; linarith [H.1])

/-- Only three field slopes and the mechanical response are retained.
    In particular there is no curvature input in this data. -/
def reduced (p : Bench) :=
  ((SharedClock.slope p).1,(SharedClock.slope p).2.1,(SharedClock.slope p).2.2.1,(leading p).2)

def observations (s d e : ℝ) (p : Bench) (h : ℝ) :=
  ((period s d p.B h,period s e p.B h), reduced p)

variable {s d e h k : ℝ} {p q : Bench}

theorem identify (hs : s ≠ 0) (de : d ≠ e)
    (test : observations s d e p h = observations s d e q k) :
    p.B = q.B ∧ h = k ∧ p.c = q.c ∧ p.m = q.m ∧ p.g = q.g ∧ p.l = q.l ∧ p.κ = q.κ := by
  have pair : (p.B,h) = (q.B,k) := (rank s d e hs).mpr de (congrArg Prod.fst test)
  have B := (Prod.mk.inj pair).1
  have eq : reduced p = reduced q := congrArg Prod.snd test
  simp only [reduced,leading,SharedClock.slope,Prod.mk.injEq] at eq
  obtain ⟨M,G,L,R⟩ := eq
  have ratio := (pow_left_inj₀ (div_pos p.pos p.gain).le (div_pos q.pos q.gain).le
    (by decide : (2:ℕ) ≠ 0)).mp (by linarith)
  rw [B] at ratio
  have c : p.c = q.c := (mul_left_cancel₀ q.pos.ne' ((div_eq_div_iff p.gain.ne' q.gain.ne').mp ratio)).symm
  rw [c,div_left_inj₀ q.gain.ne'] at M G L
  have ka := (PhysicalPairs.admissible _ _ _ _).mp ⟨_,_,p.path⟩
  have kb := (PhysicalPairs.admissible _ _ _ _).mp ⟨_,_,q.path⟩
  exact ⟨B,(Prod.mk.inj pair).2,c,by linarith,by linarith,L,by rw [L] at ka; linarith⟩

/-- The inferred curvature slope is an extra prediction for the chosen
    preparation. The auxiliary phase parameter h does not replace the
    normalized phase coefficient of Selection.Candidate. -/
theorem predicts (hs : s ≠ 0) (de : d ≠ e)
    (test : observations s d e p h = observations s d e q k)
    (C : Selection.Candidate p.m p.g) (D : Selection.Candidate q.m q.g) :
    (SharedClock.slope p).2.2.2 = (SharedClock.slope q).2.2.2 ∧
    (∀ N j, 0 < N → 0 < j.r → Selection.density C p.κ N j = Selection.density D q.κ N j) ∧
    MagneticPair.L p.B = MagneticPair.L q.B := by
  obtain ⟨B,_,c,m,g,_,a⟩ := identify hs de test
  refine ⟨by simp only [SharedClock.slope,a,g,m,c],?_,congrArg MagneticPair.L B⟩
  intro N j hn hr
  rw [Selection.determined C _ _ _ hn hr,Selection.determined D _ _ _ hn hr,a,m,g]

/-- Joint stationarity of the sum of the two test actions. No extra
force is inferred from their observational correspondence. -/
theorem stationary (p : Bench) (C : Selection.Candidate p.m p.g)
    (u v : Mechanics.Test) (a : v.a = u.a) (b : v.b = u.b)
    {i j : ℝ} (Y : ℝ → Jet) (sub : uIcc i j ⊆ Ioo (-p.ε) p.ε)
    (hy : ∀ t ∈ uIcc i j, Kinematic Y t) (hi : fixed (Y i)) (hj : fixed (Y j)) :
    HasDerivAt (fun z =>
      MagneticPair.jointPath p.B (ShareWitness.first p.B p.pos) (ShareWitness.second p.B p.pos) u v z +
      Selection.testAction C p.κ p.γ Y i j z) 0 0 := by
  have dh := Selection.stationary C (fun t ht => p.path.sol.flow t (sub ht))
    (fun t ht => p.path.sol.radius t (sub ht)) hy hi hj
  simpa only [zero_add] using (ShareWitness.stationary p.B p.pos u v a b).fun_add dh


/-- Genuine admissible trials with the same reduced data and one common
period. For m = 0 even their curvature slopes coincide. A second
orientation still separates them. Only leading responses are compared. -/
theorem hidden_family (m : ℝ) :
    ∃ p q : Bench, p.m = m ∧ p.c ≠ q.c ∧
      reduced p = reduced q ∧ period 1 1 p.B 1 = period 1 1 q.B (3/2) ∧
      period 1 (-1) p.B 1 ≠ period 1 (-1) q.B (3/2) ∧
      (SharedClock.slope p).2.2.2 = 168*m/5 ∧
      (SharedClock.slope q).2.2.2 = 8*(168*m/5) := by
  obtain ⟨γ,ε,hp⟩ := (PhysicalPairs.admissible (1/5) m 7 2).mpr (by norm_num)
  obtain ⟨δ,η,hq⟩ := (PhysicalPairs.admissible (4/5) (2*m) 14 4).mpr (by norm_num)
  let a : Bench := ⟨1,one_pos,1/5,m,7,2,γ,ε,hp,1,one_pos⟩
  let b : Bench := ⟨2,by norm_num,4/5,2*m,14,4,δ,η,hq,2,by norm_num⟩
  refine ⟨a,b,?_⟩
  norm_num [a,b,reduced,SharedClock.slope,leading,period,square_period]
  constructor <;> ring_nf
  trivial

end CrossCalibration
