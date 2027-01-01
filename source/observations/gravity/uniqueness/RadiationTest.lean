import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Common curvature histories. Units c=1. x=1/a>0, q=3H²,
R=4q-xq', U=f(R)/κ*, F=f_R(R)/κ*. Primes on histories are d/dx.
We take the flat metric f(R) constraint as input. We do not vary an action. -/
noncomputable section
namespace RadiationTest
open Set

variable {l h : ℝ} {R Q P : ℝ → ℝ}

theorem flat {f : ℝ → ℝ} (hf : ∀ x ∈ Icc l h, HasDerivAt f 0 x) :
    ∀ x ∈ Icc l h, f x = f l := by
  intro x hx
  rcases hx.1.eq_or_lt with e | e
  · rw [e]
  have sub : Icc l x ⊆ Icc l h := Icc_subset_Icc_right hx.2
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) e
    (fun y hy => (hf y (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf y (sub (Ioo_subset_Icc_self hy)))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz.symm).resolve_right (sub_ne_zero.mpr e.ne'))

/-- Equal curvature histories force a radiation-like difference of the
two expansion records. No matter equation is used here. -/
theorem kinematic {q₁ q₂ d₁ d₂ : ℝ → ℝ} (hl : 0 < l)
    (h₁ : ∀ x ∈ Icc l h, HasDerivAt q₁ (d₁ x) x)
    (h₂ : ∀ x ∈ Icc l h, HasDerivAt q₂ (d₂ x) x)
    (matchR : ∀ x ∈ Icc l h, 4*q₂ x - x*d₂ x = 4*q₁ x - x*d₁ x) :
    ∀ x ∈ Icc l h, q₂ x - q₁ x = ((q₂ l - q₁ l)/l^4)*x^4 := by
  have H : ∀ x ∈ Icc l h, HasDerivAt (fun z => (q₂ z - q₁ z)/z^4) 0 x := by
    intro x hx
    have xp := hl.trans_le hx.1
    apply (((h₂ x hx).fun_sub (h₁ x hx)).div ((hasDerivAt_id' x).fun_pow 4)
      (by dsimp; positivity)).congr_deriv
    dsimp
    field_simp
    linear_combination - (matchR x hx)
  intro x hx
  have xp := hl.trans_le hx.1
  exact (div_eq_iff (by positivity : x^4 ≠ 0)).mp (flat H x hx)

def fits (x r u f v q ρ : ℝ) : Prop :=
  u - r*f + 2*q*(f-x*v) = 2*ρ

theorem separate {x r u f v q₁ q₂ ρ₁ ρ₂ b : ℝ}
    (h₁ : fits x r u f v q₁ ρ₁) (h₂ : fits x r u f v q₂ ρ₂)
    (diff : q₂ ≠ q₁) (gap : ρ₂ - ρ₁ = b*(q₂ - q₁)) :
    f-x*v = b ∧ u-r*f = 2*(ρ₁-b*q₁) := by
  unfold fits at *
  have val : f-x*v = b := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (q₂-q₁)*(f-x*v-b) = 0 by
      linear_combination (h₂-h₁)/2 + gap)).resolve_left (sub_ne_zero.mpr diff)
  rw [val] at h₁
  exact ⟨val, by linarith⟩

theorem calibrate {j k x : ℝ} (hj : j ≠ 0) (hx : 0 < x)
    (hq : Q x = j*x^4) (hp : P x = k*x^4) :
    Q x ≠ 0 ∧ P x = (k/j)*Q x := by
  rw [hq,hp]
  exact ⟨mul_ne_zero hj (by positivity), by field_simp⟩

structure Pair (l h b : ℝ) (R U F V S : ℝ → ℝ) : Prop where
  positive : 0 < l
  width : l < h
  derivF : ∀ x ∈ Icc l h, HasDerivAt F (V x) x
  chain : ∀ x ∈ Icc l h, ∃ d, HasDerivAt R d x ∧ HasDerivAt U (F x*d) x
  readings : ∀ x ∈ Icc l h, ∃ q₁ q₂ ρ₁ ρ₂,
    fits x (R x) (U x) (F x) (V x) q₁ ρ₁ ∧ fits x (R x) (U x) (F x) (V x) q₂ ρ₂ ∧
    q₂ ≠ q₁ ∧ ρ₂-ρ₁ = b*(q₂-q₁) ∧ S x = ρ₁-b*q₁

variable {U F V S : ℝ → ℝ} {b : ℝ}

theorem identify (p : Pair l h b R U F V S) :
    ∃ D : ℝ, ∀ x ∈ Icc l h, F x = b+D*x ∧ V x = D ∧ U x-R x*F x = 2*S x := by
  have eq : ∀ x ∈ Icc l h, F x - x*V x = b ∧ U x-R x*F x = 2*S x := by
    intro x hx
    obtain ⟨_,_,_,_,a,c,d,g,s⟩ := p.readings x hx
    rw [s]
    exact separate a c d g
  have slope : ∀ x ∈ Icc l h, HasDerivAt (fun y => (F y-b)/y) 0 x := by
    intro x hx
    have xp := p.positive.trans_le hx.1
    apply (((p.derivF x hx).sub_const b).div (hasDerivAt_id' x) xp.ne').congr_deriv
    apply div_eq_zero_iff.mpr
    left
    linarith [(eq x hx).1]
  refine ⟨(F l-b)/l, ?_⟩
  intro x hx
  have xp := p.positive.trans_le hx.1
  have e : (F x-b)/x = (F l-b)/l := flat slope x hx
  have a := (div_eq_iff xp.ne').mp e
  refine ⟨by linarith, mul_left_cancel₀ xp.ne' ?_, (eq x hx).2⟩
  linarith [(eq x hx).1]

theorem residual (p : Pair l h b R U F V S) {x : ℝ} (hx : x ∈ Icc l h) :
    HasDerivAt (fun z => U z - R z * F z) (-R x * V x) x := by
  obtain ⟨d,r,u⟩ := p.chain x hx
  exact (u.fun_sub (r.fun_mul (p.derivF x hx))).congr_deriv (by ring)

theorem contrast (p : Pair l h b R U F V S) :
    ∃ z ∈ Ioo l h, -R z * V z * (h-l) = 2*(S h-S l) := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (fun x => U x - R x*F x)
    (fun x => -R x*V x) p.width
    (fun x hx => (residual p hx).continuousAt.continuousWithinAt)
    (fun x hx => residual p (Ioo_subset_Icc_self hx))
  obtain ⟨_,H⟩ := identify p
  have a := (H l (left_mem_Icc.mpr p.width.le)).2.2
  have c := (H h (right_mem_Icc.mpr p.width.le)).2.2
  refine ⟨z,hz,?_⟩
  have bnd := (eq_div_iff (sub_ne_zero.mpr p.width.ne')).mp e
  linarith

theorem select (p : Pair l h b R U F V S)
    (reg : ∀ x ∈ Ioo l h, R x ≠ 0) (test : S h = S l) :
    ∀ x ∈ Icc l h, F x = b ∧ U x = b*R x + 2*S l ∧ S x = S l := by
  obtain ⟨D,H⟩ := identify p
  obtain ⟨z,hz,e⟩ := contrast p
  rw [test, (H z (Ioo_subset_Icc_self hz)).2.1, sub_self, mul_zero] at e
  have zd := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (sub_ne_zero.mpr p.width.ne'))).resolve_left (neg_ne_zero.mpr (reg z hz))
  have C : ∀ x ∈ Icc l h, HasDerivAt (fun y => U y - R y * F y) 0 x := by
    intro x hx
    have a := residual p hx
    rwa [(H x hx).2.1, zd, mul_zero] at a
  intro x hx
  obtain ⟨hf,_,hs⟩ := H x hx
  rw [zd,zero_mul,add_zero] at hf
  have c := flat C x hx
  change U x-R x*F x = U l-R l*F l at c
  rw [hs,(H l (left_mem_Icc.mpr p.width.le)).2.2] at c
  rw [hf] at hs
  exact ⟨hf, by linarith, by linarith⟩

/-- Only the endpoint contrast is allowed error. All other equations remain exact. -/
theorem bound (p : Pair l h b R U F V S) {r ε : ℝ} (hr : 0 < r)
    (reg : ∀ x ∈ Ioo l h, r ≤ |R x|) (test : |S h - S l| ≤ ε) :
    ∀ x ∈ Icc l h, |V x| ≤ 2*ε / (r*(h-l)) := by
  obtain ⟨D,H⟩ := identify p
  obtain ⟨z,hz,e⟩ := contrast p
  have hp := sub_pos.mpr p.width
  have a := congrArg abs e
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    (H z (Ioo_subset_Icc_self hz)).2.1] at a
  intro x hx
  rw [(H x hx).2.1,le_div_iff₀ (mul_pos hr hp)]
  calc
    _ = r * |D| * (h-l) := by ring
    _ ≤ |R z| * |D| * (h-l) := by gcongr; exact reg z hz
    _ ≤ _ := by rw [a]; linarith


/-- Assemble the comparison starting with R(x), measured q and density
histories. Only the radiation increment, not a Friedmann relation with a
specified G, is assumed in the source contrast. -/
theorem of_histories {q₁ q₂ d₁ d₂ ρ₁ ρ₂ : ℝ → ℝ} {k : ℝ}
    (hl : 0 < l) (width : l < h)
    (h₁ : ∀ x ∈ Icc l h, HasDerivAt q₁ (d₁ x) x)
    (h₂ : ∀ x ∈ Icc l h, HasDerivAt q₂ (d₂ x) x)
    (r₁ : ∀ x ∈ Icc l h, 4*q₁ x - x*d₁ x = R x)
    (r₂ : ∀ x ∈ Icc l h, 4*q₂ x - x*d₂ x = R x)
    (rad : ∀ x ∈ Icc l h, ρ₂ x - ρ₁ x = k*x^4)
    (distinct : q₂ l ≠ q₁ l)
    (df : ∀ x ∈ Icc l h, HasDerivAt F (V x) x)
    (chain : ∀ x ∈ Icc l h, ∃ d, HasDerivAt R d x ∧ HasDerivAt U (F x*d) x)
    (data₁ : ∀ x ∈ Icc l h, fits x (R x) (U x) (F x) (V x) (q₁ x) (ρ₁ x))
    (data₂ : ∀ x ∈ Icc l h, fits x (R x) (U x) (F x) (V x) (q₂ x) (ρ₂ x)) :
    let b := k / ((q₂ l - q₁ l)/l^4)
    Pair l h b R U F V (fun x => ρ₁ x - b*q₁ x) := by
  refine ⟨hl,width,df,chain,?_⟩
  intro x hx
  have kin := kinematic hl h₁ h₂ (fun z hz => (r₂ z hz).trans (r₁ z hz).symm) x hx
  have ne := div_ne_zero (sub_ne_zero.mpr distinct) (pow_ne_zero 4 hl.ne')
  obtain ⟨nz,gap⟩ := calibrate (Q:=fun y => q₂ y - q₁ y) (P:=fun y => ρ₂ y - ρ₁ y)
    ne (hl.trans_le hx.1) kin (rad x hx)
  exact ⟨_,_,_,_,data₁ x hx,data₂ x hx,sub_ne_zero.mp nz,gap,rfl⟩

/-- A pressure measurement and conservation can replace the endpoint test.
Here V = dF/dx and R=4q-xq'. The residual is local. -/
theorem pressure {x r q d ρ p m b v : ℝ}
    (curv : r = 4*q-x*d) (conserv : x*m = 3*(ρ+p))
    (slope : 2*(m-b*d) = -r*v) :
    x*r*v = 2*(b*(4*q-r) - 3*(ρ+p)) := by
  linear_combination x*slope - 2*conserv + 2*b*curv

/-- At one interior point the pressure condition selects the same branch.
S must be obtained from a differentiable baseline density and q history. -/
theorem pressure_select (p : Pair l h b R U F V S)
    {x q d ρ w m : ℝ} (hx : x ∈ Ioo l h) (hr : R x ≠ 0)
    (curv : R x = 4*q-x*d) (conserv : x*m = 3*(ρ+w))
    (ds : HasDerivAt S (m-b*d) x)
    (test : b*(4*q-R x) = 3*(ρ+w)) :
    ∀ t ∈ Icc l h, F t = b ∧ U t = b*R t + 2*S l := by
  obtain ⟨D,H⟩ := identify p
  have hx' := Ioo_subset_Icc_self hx
  have d2 : HasDerivAt (fun y => U y - R y*F y) (2*(m-b*d)) x := by
    apply (ds.const_mul 2).congr_of_eventuallyEq
    exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx)
      (fun z hz => (H z (Ioo_subset_Icc_self hz)).2.2)
  have e := pressure curv conserv (d2.unique (residual p hx'))
  rw [test,sub_self,mul_zero,(H x hx').2.1] at e
  have xd := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (p.positive.trans hx.1).ne' hr)
  have C : ∀ y ∈ Icc l h, HasDerivAt (fun z => U z - R z * F z) 0 y := by
    intro y hy
    have a := residual p hy
    rwa [(H y hy).2.1, xd, mul_zero] at a
  intro t ht
  have hf := (H t ht).1
  rw [xd,zero_mul,add_zero] at hf
  have c := flat C t ht
  change U t-R t*F t = U l-R l*F l at c
  rw [hf,(H l (left_mem_Icc.mpr p.width.le)).2.2] at c
  exact ⟨hf,by linarith⟩

/-- The extra single-valuedness requirement is automatic for one metric
law f(R). Repeated curvature at two distinct scales removes the free term
even if the repeated value is zero. -/
theorem recurrent (p : Pair l h b R U F V S)
    {x y : ℝ} (hx : x ∈ Icc l h) (hy : y ∈ Icc l h) (hne : x ≠ y)
    (single : ∃ f : ℝ → ℝ, ∀ t ∈ Icc l h, F t = f (R t))
    (revisit : R x = R y) :
    ∀ t ∈ Icc l h, F t = b ∧ U t = b*R t + 2*S l := by
  obtain ⟨f,law⟩ := single
  obtain ⟨D,H⟩ := identify p
  have same : F x = F y := by rw [law x hx,law y hy,revisit]
  rw [(H x hx).1,(H y hy).1] at same
  have zd := (mul_eq_zero.mp (show D*(x-y) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr hne)
  have C : ∀ t ∈ Icc l h, HasDerivAt (fun z => U z - R z * F z) 0 t := by
    intro t ht
    have a := residual p ht
    rwa [(H t ht).2.1, zd, mul_zero] at a
  intro t ht
  have hf := (H t ht).1
  rw [zd,zero_mul,add_zero] at hf
  have c := flat C t ht
  change U t-R t*F t = U l-R l*F l at c
  rw [hf,(H l (left_mem_Icc.mpr p.width.le)).2.2] at c
  exact ⟨hf,by linarith⟩
end RadiationTest
