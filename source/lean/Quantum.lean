import Hopf
import Principios.Records
import Modelos

/-!
# Equal mixtures on the Bloch sphere

The experiment supplies a probability on each pure state. A further
operational hypothesis is that two unlabelled, equiprobable preparations
with the same mean Bloch vector yield the same average probability.
Only pairs of pure states are compared. No probability is assumed on
interior points. No continuity, axial symmetry or affine formula is imposed.

The proof first determines the change in response under each coordinate
reflection. Boundedness rules out unbounded solutions of a midpoint
equation. Calibration at the two poles then determines the axis.
-/

namespace QuantumStudy
noncomputable section

abbrev Response := ℝ → ℝ → ℝ → ℝ

def sphere (x y z : ℝ) : Prop := x^2 + y^2 + z^2 = 1

def bounded (f : Response) : Prop :=
  ∀ ⦃x y z : ℝ⦄, sphere x y z → 0 ≤ f x y z ∧ f x y z ≤ 1

/-- Sums avoid the common factor 1/2 on both sides. -/
def pairs (f : Response) : Prop :=
  ∀ ⦃x y z a b c u v w i j k : ℝ⦄,
    sphere x y z → sphere a b c → sphere u v w → sphere i j k →
    x + a = u + i → y + b = v + j → z + c = w + k →
    f x y z + f a b c = f u v w + f i j k

variable {f : Response} {x y z t : ℝ}

theorem height_bound (h : sphere x y z) : |z| ≤ 1 := by
  unfold sphere at h
  have hz : z^2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

def radius (t : ℝ) : ℝ := Real.sqrt (1 - t^2)

theorem radius_point (ht : |t| ≤ 1) : sphere (radius t) 0 t := by
  have h := abs_le.mp ht
  have h' : 0 ≤ 1 - t^2 := by nlinarith [h.1, h.2]
  unfold sphere radius
  rw [Real.sq_sqrt h']
  ring

def change (f : Response) (t : ℝ) : ℝ :=
  f (radius t) 0 t - f (radius t) 0 (-t)

theorem change_odd (f : Response) (t : ℝ) : change f (-t) = -change f t := by
  simp only [change, radius, neg_sq, neg_neg]
  ring

theorem change_bound (hb : bounded f) (ht : |t| ≤ 1) : |change f t| ≤ 1 := by
  have h := radius_point ht
  have h' : sphere (radius t) 0 (-t) := by simpa [sphere] using h
  unfold change
  exact abs_le.mpr ⟨by linarith [(hb h).1,(hb h').2], by linarith [(hb h).2,(hb h').1]⟩

/-- Equal vertical chords yield equal differences in response. -/
theorem vertical (hp : pairs f) (h : sphere x y z) :
    f x y z - f x y (-z) = change f z := by
  have h' : sphere x y (-z) := by simpa [sphere] using h
  have k := radius_point (height_bound h)
  have k' : sphere (radius z) 0 (-z) := by simpa [sphere] using k
  unfold change
  linarith [hp h k' h' k rfl rfl (by ring)]

/-- A chord with one pole as endpoint has the same midpoint as a
horizontal chord. Compare this construction above and below the equator. -/
theorem endpoint_midpoint (hp : pairs f) {s b : ℝ}
    (hs : |s| ≤ 1) (hb : b^2 = 1) :
    change f s + change f b = 2 * change f ((s + b) / 2) := by
  let c := radius s / 2
  let m := (s + b) / 2
  let d := Real.sqrt (1 - c^2 - m^2)
  have p := radius_point hs
  have q : sphere 0 0 b := by simp [sphere, hb]
  have ok : 0 ≤ 1 - c^2 - m^2 := by
    unfold c m
    unfold sphere at p
    nlinarith [sq_nonneg (s-b), sq_nonneg (radius s)]
  have r : sphere c d m := by
    unfold sphere d
    rw [Real.sq_sqrt ok]
    ring
  have u : sphere c (-d) m := by simpa [sphere] using r
  have p' : sphere (radius s) 0 (-s) := by simpa [sphere] using p
  have q' : sphere 0 0 (-b) := by simpa [sphere] using q
  have r' : sphere c d (-m) := by simpa [sphere] using r
  have u' : sphere c (-d) (-m) := by simpa [sphere] using u
  have xeq : radius s + 0 = c + c := by unfold c; ring
  have h₁ := hp p q r u xeq (by ring) (by unfold m; ring)
  have h₂ := hp p' q' r' u' xeq (by ring) (by unfold m; ring)
  change change f s + change f b = 2 * change f m
  linarith only [h₁,h₂,vertical hp p,vertical hp q,vertical hp r,vertical hp u]

/-- At each step select a pole so the extrapolated point stays in [-1,1].
The deviation from a linear response doubles at that new point. -/
theorem extrapolate (hp : pairs f) (ht : |t| ≤ 1) :
    ∃ s : ℝ, |s| ≤ 1 ∧ change f s - s * change f 1 =
      2 * (change f t - t * change f 1) := by
  rcases abs_le.mp ht with ⟨lo,hi⟩
  rcases le_total 0 t with h|h
  · have hs : |2*t-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨_,hs,?_⟩
    have e := endpoint_midpoint hp hs (b:=1) (by norm_num)
    rw [show (2*t-1+1)/2 = t by ring] at e
    linarith
  · have hs : |2*t+1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨_,hs,?_⟩
    have e := endpoint_midpoint hp hs (b:=-1) (by norm_num)
    rw [show (2*t+1+ -1)/2 = t by ring, change_odd] at e
    linarith

theorem linear_change (hb : bounded f) (hp : pairs f) (ht : |t| ≤ 1) :
    change f t = t * change f 1 := by
  have bound : ∀ (n : ℕ) (u : ℝ), |u| ≤ 1 →
      ((n : ℝ)+1) * |change f u - u * change f 1| ≤ 2 := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have prod : |u * change f 1| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul hu (change_bound hb (t:=1) (by norm_num))
          (abs_nonneg _) zero_le_one
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith [abs_sub (change f u) (u * change f 1),change_bound hb hu]
    | succ n ih =>
      intro u hu
      obtain ⟨s,hs,e⟩ := extrapolate hp hu
      have h := ih s hs
      rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
      rw [Nat.cast_succ]
      nlinarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
        (abs_nonneg (change f u - u * change f 1))]
  by_contra h
  have pos := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / |change f t - t * change f 1|)
  linarith [bound n t ht, (div_lt_iff₀ pos).mp hn]

/-- Exchanging coordinates transports the experiment to each axis.
This only reindexes the function. No symmetry of its values is assumed. -/
def alongX (f : Response) : Response := fun u v w => f w v u

def alongY (f : Response) : Response := fun u v w => f u w v

theorem swapX (h : sphere x y z) : sphere z y x := by
  unfold sphere at *
  linarith

theorem swapY (h : sphere x y z) : sphere x z y := by
  unfold sphere at *
  linarith

theorem boundedX (hb : bounded f) : bounded (alongX f) :=
  fun _ _ _ h => hb (swapX h)

theorem boundedY (hb : bounded f) : bounded (alongY f) :=
  fun _ _ _ h => hb (swapY h)

theorem pairsX (hp : pairs f) : pairs (alongX f) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ a b c d X Y Z
  exact hp (swapX a) (swapX b) (swapX c) (swapX d) Z Y X

theorem pairsY (hp : pairs f) : pairs (alongY f) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ a b c d X Y Z
  exact hp (swapY a) (swapY b) (swapY c) (swapY d) X Z Y

theorem antipodal (hp : pairs f) (h : sphere x y z) :
    f x y z + f (-x) (-y) (-z) = f 0 0 1 + f 0 0 (-1) :=
  hp h (by simpa [sphere] using h) (by norm_num [sphere]) (by norm_num [sphere])
    (by ring) (by ring) (by ring)

/-- Every bounded response respecting equiprobable pairs is affine on
the whole sphere. The constants are uniquely determined by the axis values. -/
theorem affine_formula (hb : bounded f) (hp : pairs f) (h : sphere x y z) :
    2 * f x y z = f 0 0 1 + f 0 0 (-1) +
      x * change (alongX f) 1 + y * change (alongY f) 1 + z * change f 1 := by
  have h₁ := swapX h
  have h₂ : sphere (-x) z y := swapY (by simpa [sphere] using h)
  have h₃ : sphere (-x) (-y) z := by simpa [sphere] using h
  have e₁ := (vertical (pairsX hp) h₁).trans
    (linear_change (boundedX hb) (pairsX hp) (height_bound h₁))
  have e₂ := (vertical (pairsY hp) h₂).trans
    (linear_change (boundedY hb) (pairsY hp) (height_bound h₂))
  have e₃ := (vertical hp h₃).trans (linear_change hb hp (height_bound h₃))
  simp only [alongX,alongY] at e₁ e₂ ⊢
  linarith only [e₁,e₂,e₃,antipodal hp h]

/-- A direct converse. Only values on pure states enter this statement. -/
theorem pairs_iff_affine (hb : bounded f) :
    pairs f ↔ ∃ a b c d : ℝ, ∀ ⦃x y z : ℝ⦄, sphere x y z →
      f x y z = a + b*x + c*y + d*z := by
  constructor
  · intro hp
    refine ⟨(f 0 0 1 + f 0 0 (-1))/2, change (alongX f) 1 / 2,
      change (alongY f) 1 / 2, change f 1 / 2, ?_⟩
    intro x y z h
    linarith only [affine_formula hb hp h]
  · rintro ⟨a,b,c,d,e⟩ x y z u v w i j k l m n p q r s X Y Z
    rw [e p,e q,e r,e s]
    linarith only [congrArg (fun t => b*t) X,congrArg (fun t => c*t) Y,
      congrArg (fun t => d*t) Z]

/-- A nonzero horizontal coefficient would exceed the allowed maximum
near the north pole. The test height is chosen algebraically. -/
theorem no_tilt {a : ℝ} (ha : |a| ≤ 1) (test : ∀ t u : ℝ, t^2 + u^2 = 1 →
    t*a + u ≤ 1) : a = 0 := by
  have ht : |a/2| ≤ 1 := by
    rcases abs_le.mp ha with ⟨lo,hi⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have circle : (a/2)^2 + (radius (a/2))^2 = 1 := by
    have e := radius_point ht
    unfold sphere at e
    linarith
  have he := test _ _ circle
  have pos : 0 ≤ radius (a/2) := Real.sqrt_nonneg _
  have small : radius (a/2) ≤ 1 := by nlinarith [sq_nonneg (a/2)]
  have nonpos : a^2 ≤ 0 := by
    nlinarith only [circle,he,mul_nonneg pos (sub_nonneg.mpr small)]
  nlinarith

/-- A sharp calibrated detector on a fixed axis. The result uses pair
sufficiency as an extra assumption about the preparation protocol. -/
theorem calibrated (hb : bounded f) (hp : pairs f)
    (north : f 0 0 1 = 1) (south : f 0 0 (-1) = 0)
    (h : sphere x y z) : f x y z = (1 + z) / 2 := by
  have slope : change f 1 = 1 := by simp [change,radius,north,south]
  have A : change (alongX f) 1 = 0 := by
    apply no_tilt (change_bound (boundedX hb) (by norm_num))
    intro t u e
    have q : sphere t 0 u := by simpa [sphere] using e
    have r := affine_formula hb hp q
    rw [north,south,slope] at r
    linarith [(hb q).2]
  have B : change (alongY f) 1 = 0 := by
    apply no_tilt (change_bound (boundedY hb) (by norm_num))
    intro t u e
    have q : sphere 0 t u := by simpa [sphere] using e
    have r := affine_formula hb hp q
    rw [north,south,slope] at r
    linarith [(hb q).2]
  have eq := affine_formula hb hp h
  rw [A,B,north,south,slope] at eq
  linarith

theorem hopf_point {u v : ℂ} (h : Hopf.Unidad u v) :
    sphere (Hopf.H u v).1.re (Hopf.H u v).1.im (Hopf.H u v).2 := by
  have e := Hopf.esfera h
  rw [Complex.normSq_apply] at e
  simpa only [sphere,pow_two] using e

/-- For a normalized spinor, the measured probability is the squared
modulus of the first amplitude in the selected basis. -/
theorem born (hb : bounded f) (hp : pairs f)
    (north : f 0 0 1 = 1) (south : f 0 0 (-1) = 0)
    {u v : ℂ} (h : Hopf.Unidad u v) :
    f (Hopf.H u v).1.re (Hopf.H u v).1.im (Hopf.H u v).2 = Complex.normSq u := by
  rw [calibrated hb hp north south (hopf_point h)]
  change (1 + (Complex.normSq u - Complex.normSq v)) / 2 = _
  unfold Hopf.Unidad at h
  linarith

/-- The probability range, indistinguishability of equal mixtures and
pole calibration together are exactly equivalent to the Born formula
for all normalized pairs. The reverse direction uses surjectivity of Hopf. -/
theorem born_iff (g : Response) :
    (∀ ⦃u v : ℂ⦄, Hopf.Unidad u v →
      g (Hopf.H u v).1.re (Hopf.H u v).1.im (Hopf.H u v).2 = Complex.normSq u) ↔
      bounded g ∧ pairs g ∧ g 0 0 1 = 1 ∧ g 0 0 (-1) = 0 := by
  constructor
  · intro h
    have form : ∀ ⦃a b c : ℝ⦄, sphere a b c → g a b c = (1 + c) / 2 := by
      intro a b c hp
      let p : ℂ := ⟨a,b⟩
      have hq : Complex.normSq p + c^2 = 1 := by
        simpa [p,Complex.normSq_apply,pow_two,sphere] using hp
      obtain ⟨u,v,huv,e⟩ := Hopf.sobreyectiva p c hq
      have r := h huv
      rw [e] at r
      change g a b c = Complex.normSq u at r
      have zval : Complex.normSq u - Complex.normSq v = c := congrArg Prod.snd e
      unfold Hopf.Unidad at huv
      linarith
    have hb : bounded g := by
      intro a b c q
      rw [form q]
      rcases abs_le.mp (height_bound q) with ⟨lo,hi⟩
      constructor <;> linarith
    refine ⟨hb,(pairs_iff_affine hb).mpr ?_,?_,?_⟩
    · refine ⟨1/2,0,0,1/2,?_⟩
      intro a b c q
      rw [form q]
      ring
    · rw [form (a:=0) (b:=0) (c:=1) (by norm_num [sphere])]
      norm_num
    · rw [form (a:=0) (b:=0) (c:=-1) (by norm_num [sphere])]
      norm_num
  · rintro ⟨hb,hp,n,s⟩ _ _ huv
    exact born hb hp n s huv

/-- This smooth probability is calibrated at both poles and respects
outcome reversal. It fails the equal-mixture condition. -/
def cubic : Response := fun _ _ z => (1 + z^3) / 2

theorem cubic_bounded : bounded cubic := by
  intro x y z h
  rcases abs_le.mp (height_bound h) with ⟨hl,hu⟩
  have lower : 0 ≤ (1+z) * (z^2-z+1) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (z - 1/2)])
  have upper : 0 ≤ (1-z) * (z^2+z+1) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (z + 1/2)])
  unfold cubic
  constructor <;> linarith

theorem calibration_insufficient :
    cubic 0 0 1 = 1 ∧ cubic 0 0 (-1) = 0 ∧
    (∀ x y z, cubic x y (-z) = 1 - cubic x y z) ∧
    cubic (radius (1/2)) 0 (1/2) = 9/16 ∧ ¬ pairs cubic := by
  have north : cubic 0 0 1 = 1 := by norm_num [cubic]
  have south : cubic 0 0 (-1) = 0 := by norm_num [cubic]
  refine ⟨north,south,fun x y z => by unfold cubic; ring,by norm_num [cubic],?_⟩
  intro hp
  have h := calibrated cubic_bounded hp north south
    (radius_point (t:=1/2) (by norm_num))
  norm_num [cubic] at h

/-- A concrete witness. The north pole and a point on the equator
have the same mean vector as two points halfway up the sphere.
The cubic response assigns the two preparations different averages. -/
theorem cubic_witness :
    ∃ d : ℝ, sphere 0 0 1 ∧ sphere 1 0 0 ∧ sphere (1/2) d (1/2) ∧
      sphere (1/2) (-d) (1/2) ∧
      ((0:ℝ), (0:ℝ), (1:ℝ)) + (1,0,0) = (1/2,d,1/2) + (1/2,-d,1/2) ∧
      (cubic 0 0 1 + cubic 1 0 0)/2 = 3/4 ∧
      (cubic (1/2) d (1/2) + cubic (1/2) (-d) (1/2))/2 = 9/16 := by
  refine ⟨Real.sqrt (1/2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [sphere, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2), cubic, Prod.ext_iff]

/-!
## Exact comparison with the operational assumptions

A preparation code is the mean of two Bloch vectors. Sufficient access
to that code is an additional physical restriction on the detector.
The ordinary energy and memory rules alone allow either response.
-/

open DimensionModels

abbrev PureState := {r : ℝ × ℝ × ℝ // sphere r.1 r.2.1 r.2.2}

def value (g : Response) (s : PureState) := g s.val.1 s.val.2.1 s.val.2.2

def meanVector (p : PureState × PureState) : ℝ × ℝ × ℝ :=
  ((p.1.val.1 + p.2.val.1) / 2, (p.1.val.2.1 + p.2.val.2.1) / 2,
    (p.1.val.2.2 + p.2.val.2.2) / 2)

def meanResponse (g : Response) (p : PureState × PureState) :=
  (value g p.1 + value g p.2)/2

/-- The extra premise is precisely the readout condition of Principle VII
for one particular choice of the record and of the observable. -/
theorem pairs_iff_readout (g : Response) :
    pairs g ↔ ∃! L : Set.range meanVector → ℝ, ∀ p : PureState × PureState,
      meanResponse g p = L (Set.rangeFactorization meanVector p) := by
  rw [Principios.rangeReadout_iff]
  constructor
  · intro hp p q eq
    simp only [meanVector, Prod.mk.injEq] at eq
    unfold meanResponse value
    have e := hp p.1.property p.2.property q.1.property q.2.property
      (by linarith [eq.1]) (by linarith [eq.2.1]) (by linarith [eq.2.2])
    rw [e]
  · intro h x y z a b c u v w i j k A B C D X Y Z
    let p : PureState × PureState := (⟨(x,y,z),A⟩, ⟨(a,b,c),B⟩)
    let q : PureState × PureState := (⟨(u,v,w),C⟩, ⟨(i,j,k),D⟩)
    have e := h p q (by simp [p,q,meanVector,X,Y,Z])
    simp only [p,q,meanResponse,value] at e
    linarith

abbrev Stage := Set.Icc (0:ℝ) 1
abbrev ReadingState := PureState × Stage

/-- The pointer encodes a proposed probability as a share of energy.
This deterministic construction concerns recorded numbers. It makes
no claim about the frequencies of repeated physical measurements. -/
def pointer (g : Response) (s : ReadingState) : ℝ :=
  s.2.val * (1 + value g s.1)

def detector (g : Response) : Account ReadingState where
  step := fun s t => s.1 = t.1 ∧ s.2.val ≤ t.2.val
  energy := fun _ => 2
  source := fun s => 2 - pointer g s
  observer := pointer g
  memory := pointer g
  detected := fun s t => s.1 = t.1 ∧ s.2.val < t.2.val
  tick := fun s t => s.1 = t.1 ∧ s.2.val < t.2.val

theorem detector_laws (hb : bounded f) : Laws (detector f) := by
  constructor
  · intro s t h
    refine ⟨⟨h.1,h.2.le⟩,rfl,ne_of_lt ?_⟩
    change pointer f s < pointer f t
    have lo : 0 ≤ value f t.1 := (hb t.1.property).1
    unfold pointer
    rw [h.1]
    exact mul_lt_mul_of_pos_right h.2 (by linarith)
  · intro s
    exact (by norm_num : (0:ℝ) < 2)
  · intro s
    have hv : 0 ≤ value f s.1 ∧ value f s.1 ≤ 1 := hb s.1.property
    have low : 0 ≤ pointer f s :=
      mul_nonneg s.2.property.1 (by linarith [hv.1])
    have high : pointer f s ≤ 2 := by
      unfold pointer
      nlinarith [s.2.property.1,s.2.property.2,hv.2]
    exact ⟨sub_nonneg.mpr high,low,sub_add_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => h

def start (u : PureState) : ReadingState := (u,⟨0,by norm_num⟩)
def finish (u : PureState) : ReadingState := (u,⟨1,by norm_num⟩)

theorem pointer_readout (g : Response) (u : PureState) :
    (detector g).tick (start u) (finish u) ∧
    (detector g).memory (start u) = 0 ∧
    (detector g).memory (finish u) - 1 = value g u ∧
    Continuous (fun t : Stage => (detector g).memory (u,t)) := by
  refine ⟨⟨rfl,zero_lt_one⟩,?_,?_,?_⟩
  · simp [detector, pointer, start]
  · simp [detector, pointer, finish]
  · change Continuous (fun t : Stage => t.val * (1 + value g u))
    exact continuous_subtypeVal.mul (continuous_const (y := 1 + value g u))

def axial : Response := fun _ _ z => (1 + z) / 2

theorem axial_bounded : bounded axial := by
  intro x y z h
  rcases abs_le.mp (height_bound h) with ⟨lo,hi⟩
  unfold axial
  constructor <;> linarith

theorem axial_pairs : pairs axial := by
  intro x y z a b c u v w i j k _ _ _ _ _ _ Z
  unfold axial
  linarith

/-- Both instruments satisfy exactly the same operational laws with
the same budget, states, allowed steps and ticks. Their pole readings
agree, but only the first instrument admits the mean-vector readout. -/
theorem operational_alternatives :
    Laws (detector axial) ∧ Laws (detector cubic) ∧
    (detector axial).energy = (detector cubic).energy ∧
    (detector axial).step = (detector cubic).step ∧
    (detector axial).tick = (detector cubic).tick ∧
    axial 0 0 1 = cubic 0 0 1 ∧ axial 0 0 (-1) = cubic 0 0 (-1) ∧
    pairs axial ∧ ¬ pairs cubic ∧
    ∃ u : PureState, (detector axial).tick (start u) (finish u) ∧
      (detector axial).memory (finish u) - 1 = 3/4 ∧
      (detector cubic).memory (finish u) - 1 = 9/16 := by
  let u : PureState := ⟨(radius (1/2), 0, 1/2),radius_point (by norm_num)⟩
  refine ⟨detector_laws axial_bounded, detector_laws cubic_bounded,
    rfl,rfl,rfl,by norm_num [axial,cubic],by norm_num [axial,cubic],
    axial_pairs,calibration_insufficient.2.2.2.2,
    u,(pointer_readout axial u).1,?_,?_⟩
  · rw [(pointer_readout axial u).2.2.1]
    norm_num [u,value,axial]
  · rw [(pointer_readout cubic u).2.2.1]
    norm_num [u,value,cubic]

end
end QuantumStudy
