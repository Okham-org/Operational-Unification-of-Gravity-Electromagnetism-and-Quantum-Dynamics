import Flux
import Exchange

/-! A surface balance at every load. W=F is squared lapse.
L = sqrt(B/W) is the radial factor for affinely parametrized null rays, B = W L².
charge is twice the geometrized Komar mass in the static ansatz.
The charge's independence from r is a physical assumption. Independence
from E is NOT assumed. No law of dilation or vacuum equation is used. -/
noncomputable section
namespace Komar
open Filter Set ResponseLaw
open scoped Topology
abbrev Family := ℝ → ℝ → ℝ
def charge (F L : Family) (E r : ℝ) :=
  L E r * (r^2 * deriv (F E) r)

structure Setup (R : ℝ) (F L : Family) : Prop where
  radius : 0 ≤ R
  base : ∀ r > R, F 0 r = 1
  bounded : ∀ r > R, ∃ M, ∀ e, inside 1 e → |F e r| ≤ M
  redistribution : ∀ r > R, test (fun e => F e r) 1 0
  regular : ∀ r > R, DifferentiableAt ℝ (F 1) r
  far : Tendsto (F 1) atTop (𝓝 1)
  empty : ∀ r > R, Tendsto (fun e => L e r) (𝓝[>] 0) (𝓝 1)
  asymptotic : ∀ e ∈ Ioc (0:ℝ) 1, Tendsto (L e) atTop (𝓝 1)
  conserved : ∀ e ∈ Ioc (0:ℝ) 1, ∀ r > R, ∀ s > R, charge F L e r = charge F L e s
  signal : ∃ t > R, deriv (F 1) t ≠ 0

variable {F L : Family} {R r s e : ℝ}

theorem Setup.affine (h : Setup R F L) (hr : R < r) (he : inside 1 e) :
    F e r = 1 + e*(F 1 r - 1) := by
  obtain ⟨_,b⟩ := h.bounded r hr
  obtain ⟨k,eq,_⟩ := (affine_iff zero_lt_one b).mp (h.redistribution r hr)
  have f := eq e he
  have g := eq 1 ⟨zero_le_one,le_rfl⟩
  rw [h.base r hr] at f g
  simp only [mul_one] at g
  rw [g]
  linarith

theorem Setup.jet (h : Setup R F L) (hr : R < r) (he : inside 1 e) :
    deriv (F e) r = e*deriv (F 1) r := by
  have eq : F e =ᶠ[𝓝 r] fun s => 1 + e*(F 1 s - 1) :=
    eventually_of_mem (lt_mem_nhds hr) fun _ hs => h.affine hs he
  rw [eq.deriv_eq]
  exact ((((h.regular r hr).hasDerivAt.sub_const 1).const_mul e).const_add 1).deriv

theorem Setup.paired (h : Setup R F L) (hr : R < r) (hs : R < s) (he : e ∈ Ioc (0:ℝ) 1) :
    L e r * (r^2 * deriv (F 1) r) = L e s * (s^2 * deriv (F 1) s) := by
  have p := h.conserved e he r hr s hs
  unfold charge at p
  have a : inside 1 e := ⟨he.1.le,he.2⟩
  rw [h.jet hr a, h.jet hs a] at p
  apply mul_left_cancel₀ he.1.ne'
  linear_combination p

/-- Only the empty-limit response of L is used to cancel it. -/
theorem Setup.weak (h : Setup R F L) (hr : R < r) (hs : R < s) :
    r^2 * deriv (F 1) r = s^2 * deriv (F 1) s := by
  have a := (h.empty r hr).mul_const (r^2 * deriv (F 1) r)
  have b := (h.empty s hs).mul_const (s^2 * deriv (F 1) s)
  have p : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  have eq := tendsto_nhds_unique (a.congr' (p.mono fun _ he => h.paired hr hs he)) b
  simpa only [one_mul] using eq

theorem Setup.flat_ratio (h : Setup R F L) (hr : R < r) (he : e ∈ Ioc (0:ℝ) 1) :
    L e r = 1 := by
  obtain ⟨t,ht,dt⟩ := h.signal
  have p := h.radius.trans_lt ht
  have ne : r^2 * deriv (F 1) r ≠ 0 := by
    rw [h.weak hr ht]
    exact mul_ne_zero (by positivity) dt
  have const : (fun _ : ℝ => L e r) =ᶠ[atTop] L e := by
    filter_upwards [eventually_gt_atTop R] with s hs
    have eq := h.paired hr hs he
    rw [← h.weak hr hs] at eq
    exact mul_right_cancel₀ ne eq
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' const) (h.asymptotic e he)

/-- A single J appears in every profile and every measured charge. -/
theorem rigidity (h : Setup R F L) :
    ∃ J : ℝ, J ≠ 0 ∧ ∀ e ∈ Ioc (0:ℝ) 1, Shell.Exterior R (F e) ∧
      ∀ r > R, F e r = 1 - J*e/r ∧ L e r = 1 ∧ charge F L e r = J*e := by
  obtain ⟨t,ht,dt⟩ := h.signal
  have tp := h.radius.trans_lt ht
  let J := t^2 * deriv (F 1) t
  have steady : Flux.Steady R J (F 1) (fun _ a g => 1*a*g) := by
    refine ⟨h.radius,h.regular,fun _ _ => Flux.linear zero_lt_one,?_⟩
    intro r hr
    rw [one_mul]
    exact h.weak hr ht
  obtain ⟨c,hc⟩ := steady.profile 1 (by intros;ring)
  have lim : Tendsto (fun r : ℝ => c - J/1/r) atTop (𝓝 c) := by
    have f : Tendsto (fun r : ℝ => J/1/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x:=c)).sub f
  have c1 : c = 1 := tendsto_nhds_unique (lim.congr'
    ((eventually_gt_atTop R).mono fun r hr => (hc r hr).symm)) h.far
  refine ⟨J,mul_ne_zero (by positivity) dt,?_⟩
  intro e he
  have eh : inside 1 e := ⟨he.1.le, he.2⟩
  have w : ∀ r > R, F e r = 1 - J*e/r := by
    intro r hr
    rw [h.affine hr eh,hc r hr,c1]
    ring
  constructor
  · apply (Shell.classification h.radius).mpr
    exact ⟨1,-(J*e),fun r hr => by rw [w r hr,neg_div,sub_eq_add_neg]⟩
  · intro r hr
    refine ⟨w r hr,h.flat_ratio hr he,?_⟩
    rw [charge,h.flat_ratio hr he,one_mul,h.jet hr eh]
    calc
      _ = r^2 * deriv (F 1) r * e := by ring
      _ = _ := by rw [h.weak hr ht]


/-- Both null signs saturate, in the component convention of Rigidity.
The ratio in Rigidity is B/W, hence the square of our L. -/
theorem joint (h : Setup R F L) (he : e ∈ Ioc (0:ℝ) 1) :
    Shell.Exterior R (F e) ∧ ∀ r > R, 0 < F e r →
      Rigidity.radial r (F e r) (deriv (F e) r) (L e r ^ 2)
        (deriv (fun t => L e t ^ 2) r) = 0 ∧
      Rigidity.tangential r (F e r) (deriv (F e) r) (deriv (deriv (F e)) r)
        (L e r ^ 2) (deriv (fun t => L e t ^ 2) r) = 0 := by
  obtain ⟨j,_,g⟩ := rigidity h
  obtain ⟨hs,hp⟩ := g e he
  refine ⟨hs,?_⟩
  intro r hr hw
  have pos := h.radius.trans_lt hr
  have der : ∀ s > R, deriv (F e) s = j*e/s^2 := by
    intro s hsr
    have eq : F e =ᶠ[𝓝 s] fun t => 1 - j*e/t :=
      eventually_of_mem (lt_mem_nhds hsr) fun t ht => (hp t ht).1
    rw [eq.deriv_eq]
    exact (((hasDerivAt_const s (j*e)).fun_div (hasDerivAt_id' s)
      (h.radius.trans_lt hsr).ne').const_sub 1).congr_deriv (by ring) |>.deriv
  have dd : deriv (deriv (F e)) r = -2*j*e/r^3 := by
    have eq : deriv (F e) =ᶠ[𝓝 r] fun t => j*e/t^2 :=
      eventually_of_mem (lt_mem_nhds hr) fun t ht => der t ht
    rw [eq.deriv_eq]
    refine (((hasDerivAt_const r (j*e)).fun_div ((hasDerivAt_id' r).fun_pow 2)
      (by positivity)).congr_deriv ?_).deriv
    field_simp
    ring
  have el : (fun t => L e t ^ 2) =ᶠ[𝓝 r] (fun _ => 1) :=
    eventually_of_mem (lt_mem_nhds hr) fun t ht => by dsimp; rw [h.flat_ratio ht he,one_pow]
  rw [el.deriv_eq,deriv_const,h.flat_ratio hr he,one_pow,dd,der r hr]
  have w := (hp r hr).1
  unfold Rigidity.radial Rigidity.tangential
  constructor
  · dsimp
    field_simp
    ring
  · dsimp
    field_simp
    rw [w]
    field_simp
    ring

end Komar
