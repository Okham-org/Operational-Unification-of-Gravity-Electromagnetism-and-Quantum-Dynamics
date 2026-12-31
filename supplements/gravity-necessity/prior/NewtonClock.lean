import Exterior
import Mathlib.Tactic.LinearCombination

/-! A calibrated Schwarzschild measurement. The metric and its SI mass
    conversion are inputs. No reduced FLRW parameter is identified with G. -/
noncomputable section
namespace NewtonClock
open Filter
open scoped Topology

-- a and b are areal radii, a < b. d is the *squared* outer/inner
-- rate ratio minus one. The metric length is denoted by m.
def reading (a b m : ℝ) := (Exterior.N m b / Exterior.N m a)^2 - 1
def invert (a b d : ℝ) := a*b*d / (2*(b-a+b*d))
def geo (c G M : ℝ) := G*M/c^2
def estimate (c M a b d : ℝ) := c^2 * invert a b d / M

variable {a b m n d c G M J P : ℝ}

theorem finite_signal (hm : 0 < m) (ha : 2*m < a) (hb : a < b) :
    reading a b m = 2*m*(b-a)/(b*(a-2*m)) := by
  obtain ⟨pa,fa,_⟩ := Exterior.domain hm ha
  obtain ⟨pb,fb,_⟩ := Exterior.domain hm (ha.trans hb)
  have D := sub_pos.mpr ha
  rw [reading,div_pow,Exterior.N,Exterior.N,Real.sq_sqrt fa.le,Real.sq_sqrt fb.le,
    show 1 - 2*m/a = (a-2*m)/a by field_simp]
  field_simp
  ring

theorem signal_pos (hm : 0 < m) (ha : 2*m < a) (hb : a < b) :
    0 < reading a b m := by
  rw [finite_signal hm ha hb]
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr hb))
    (mul_pos ((Exterior.domain hm ha).1.trans hb) (sub_pos.mpr ha))

theorem inverse (hm : 0 < m) (ha : 2*m < a) (hb : a < b) :
    invert a b (reading a b m) = m := by
  have pb := ((Exterior.domain hm ha).1.trans hb)
  have D := sub_pos.mpr ha
  have pos := add_pos (sub_pos.mpr hb) (mul_pos pb (signal_pos hm ha hb))
  apply (div_eq_iff (show 2*(b-a+b*reading a b m) ≠ 0 by positivity)).mpr
  rw [finite_signal hm ha hb]
  field_simp
  ring

-- Every positive squared contrast gives an exterior length, uniquely.
theorem realizes (ha : 0 < a) (hb : a < b) (hd : 0 < d) :
    0 < invert a b d ∧ 2 * invert a b d < a ∧ reading a b (invert a b d) = d := by
  have pb := ha.trans hb
  have e := sub_pos.mpr hb
  have p := add_pos e (mul_pos pb hd)
  have pm : 0 < invert a b d := by unfold invert; positivity
  have sub : a-2*invert a b d = a*(b-a)/(b-a+b*d) := by
    unfold invert
    field_simp
    ring
  have lt : 2 * invert a b d < a :=
    sub_pos.mp (sub.symm ▸ div_pos (mul_pos ha e) p)
  refine ⟨pm,lt,?_⟩
  rw [finite_signal pm lt hb, sub]
  unfold invert
  field_simp

theorem unique_length (ha : 0 < a) (hb : a < b) :
    (∃! m : ℝ, 0 < m ∧ 2*m < a ∧ reading a b m = d) ↔ 0 < d := by
  constructor
  · rintro ⟨m,⟨hm,ext,rfl⟩,_⟩
    exact signal_pos hm ext hb
  · intro hd
    refine ⟨invert a b d,realizes ha hb hd,?_⟩
    rintro m ⟨hm,ext,rfl⟩
    exact (inverse hm ext hb).symm

theorem calibration (hc : 0 < c) (hG : 0 < G) (hM : 0 < M)
    (ha : 2*geo c G M < a) (hb : a < b) :
    estimate c M a b (reading a b (geo c G M)) = G := by
  have h : 0 < geo c G M := by unfold geo; positivity
  rw [estimate,inverse h ha hb,geo]
  field_simp

theorem observed_iff (hc : 0 < c) (hm : 0 < geo c G M) (hn : 0 < geo c J P)
    (ha : 2 * geo c G M < a) (he : 2 * geo c J P < a) (hb : a < b) :
    reading a b (geo c G M) = reading a b (geo c J P) ↔ G*M=J*P := by
  constructor
  · intro eq
    have H := congrArg (invert a b) eq
    rw [inverse hm ha hb,inverse hn he hb,geo,geo] at H
    exact (div_left_inj₀ (pow_ne_zero 2 hc.ne')).mp H
  · intro E
    rw [geo,geo,E]

-- All observations in the same exterior survive reciprocal changes of
-- gravitational strength and mass, including all clock pairs and local tides.
theorem ambiguity (G M c a b : ℝ) (hp : 0 < P) :
    geo c (P*G) (M/P) = geo c G M ∧
    reading a b (geo c (P*G) (M/P)) = reading a b (geo c G M) := by
  have h : P * G * (M/P) = G*M := by field_simp
  simp only [geo,h,and_self]

theorem length_freedom (a b m : ℝ) (hp : 0 < P) :
    reading (P*a) (P*b) (P*m) = reading a b m := by
  have h : ∀ t : ℝ, Exterior.N (P*m) (P*t) = Exterior.N m t := by
    intro t
    rw [Exterior.N,Exterior.N,show 2*(P*m) = P*(2*m) by ring,mul_div_mul_left _ _ hp.ne']
  rw [reading,reading,h,h]

-- The differential test of sections 16.6 and 16.22 uses proper radial
-- distance, not the station label or the areal coordinate as derivative.
theorem local_calibration (hc : 0 < c) (hM : 0 < M) (hG : 0 < G)
    {R : ℝ → ℝ} (ha : 2*geo c G M < R 0)
    (h : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt R (Exterior.N (geo c G M) (R z)) z) :
    let N := Exterior.lapse (geo c G M) R
    let A := deriv N 0 / N 0
    let K := deriv (deriv N) 0 / N 0
    Exterior.radius A K = R 0 ∧ c^2*Exterior.length A K/M = G := by
  have hm : 0 < geo c G M := by unfold geo; positivity
  obtain ⟨u,v⟩ := Exterior.readings hm ha h
  dsimp only
  rw [u,v,(Exterior.inverse hm ha).2.2]
  refine ⟨(Exterior.inverse hm ha).2.1,?_⟩
  unfold geo
  field_simp


-- Before and after a net energy transfer measured at infinity. The unknown
-- absolute mass is eliminated. The two static runs may use different radii.
def ledger (c G E m n : ℝ) :=
  ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧ m=geo c G X ∧ n=geo c G Y ∧ E=(Y-X)*c^2

theorem ledger_iff {E : ℝ} (hc : 0 < c) (hG : 0 < G) (hm : 0 < m) (hn : 0 < n) :
    ledger c G E m n ↔ c^4*(n-m) = G*E := by
  constructor
  · rintro ⟨X,Y,_,_,rfl,rfl,rfl⟩
    unfold geo
    field_simp
  · intro h
    refine ⟨m*c^2/G,n*c^2/G,by positivity,by positivity,?_,?_,?_⟩
    · unfold geo;field_simp
    · unfold geo;field_simp
    · apply mul_left_cancel₀ hG.ne'
      rw [← h]
      field_simp

theorem transfer {E a' b' : ℝ} (hc : 0 < c) (hG : 0 < G) (hE : E ≠ 0)
    (hm : 0 < m) (hn : 0 < n) (ha : 2*m < a) (hb : a < b)
    (hi : 2*n < a') (hj : a' < b') :
    ledger c G E m n ↔
      c^4 * (invert a' b' (reading a' b' n) - invert a b (reading a b m)) / E = G := by
  rw [ledger_iff hc hG hm hn,inverse hm ha hb,inverse hn hi hj,div_eq_iff hE]

theorem closed_source (hc : 0 < c) (hG : 0 < G) (hm : 0 < m) (hn : 0 < n) :
    ledger c G 0 m n ↔ m=n := by
  rw [ledger_iff hc hG hm hn,mul_zero,mul_eq_zero,sub_eq_zero]
  simp only [pow_ne_zero 4 hc.ne', false_or, eq_comm]

-- A collection of exterior surveys and independent energy changes. No
-- absolute mass required. One nonzero energy transfer fixes the common G.
theorem network {I : Type*} (o : I) (E H : I → ℝ) (ho : E o ≠ 0) :
    (∃! g : ℝ, 0 < g ∧ ∀ i, H i = g*E i) ↔
      0 < H o / E o ∧ ∀ i, H i * E o = H o * E i := by
  constructor
  · rintro ⟨g,⟨hg,h⟩,_⟩
    rw [h o,mul_div_cancel_right₀ _ ho]
    exact ⟨hg,fun i => by rw [h i];ring⟩
  · rintro ⟨hp,h⟩
    refine ⟨H o / E o,⟨hp,?_⟩,?_⟩
    · intro i
      rw [div_mul_eq_mul_div,eq_div_iff ho,h i]
    · rintro g ⟨_,hg⟩
      rw [hg o,mul_div_cancel_right₀ _ ho]

-- How errors in the squared contrast propagate if distances and mass are exact.
theorem relative_error {x y : ℝ} (ha : 0 < a) (hb : a < b)
    (hx : 0 < x) (hy : 0 ≤ y) :
    invert a b y / invert a b x - 1 = ((b-a)/(b-a+b*y))*((y-x)/x) := by
  have p := ha.trans hb
  have e := sub_pos.mpr hb
  have f := add_pos e (mul_pos p hx)
  have g := add_pos_of_pos_of_nonneg e (mul_nonneg p.le hy)
  unfold invert
  field_simp
  ring


-- Static thin shell with flat interior. The junction law is an extra
-- assumption. Unlike M above, P denotes local proper mass of the shell.
-- h = G P / c². Select the ordinary branch 0 < h < R.
def shell (R h : ℝ) := h - h^2/(2*R)

theorem binding {R h : ℝ} (hh : 0 < h) (hr : h < R) :
    0 < shell R h ∧ 2*shell R h < R ∧
    2*shell R h/(1+Exterior.N (shell R h) R) = h := by
  have p := hh.trans hr
  have q : 0 < 1-h/R := sub_pos.mpr ((div_lt_one p).mpr hr)
  have f : 1-2*shell R h/R = (1-h/R)^2 := by unfold shell;field_simp;ring
  have e : Exterior.N (shell R h) R = 1-h/R := by
    rw [Exterior.N,f,Real.sqrt_sq q.le]
  have lt : 2*shell R h < R := (div_lt_one p).mp
    (sub_pos.mp (f.symm ▸ pow_pos q 2))
  have pos : 0 < shell R h := by
    unfold shell
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : 0 < 2*R)]
    nlinarith
  refine ⟨pos,lt,?_⟩
  rw [e,div_eq_iff (by positivity : 1+(1-h/R) ≠ 0)]
  unfold shell
  field_simp
  ring

theorem proper_mass {R : ℝ} (hc : 0 < c) (hG : 0 < G) (hp : 0 < P)
    (hr : geo c G P < R) (ha : R ≤ a) (hb : a < b) :
    let d := reading a b (shell R (geo c G P))
    let l := invert a b d
    c^2 * (2*l/(1+Exterior.N l R))/P = G := by
  have pg : 0 < geo c G P := by unfold geo; positivity
  obtain ⟨hm,ext,recover⟩ := binding pg hr
  dsimp only
  rw [inverse hm (ext.trans_le ha) hb, recover, geo]
  field_simp
end NewtonClock
