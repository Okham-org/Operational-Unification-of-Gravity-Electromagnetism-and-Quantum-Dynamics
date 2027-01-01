import ContactRates

/- Consistency checks. Only in this file do we choose a power-law entropy
as a witness, after deriving the laws for unknown entropy functions. -/
noncomputable section
namespace WorkRates.Witness
open Real Filter Topology

variable {a b w r x d t : ℝ}

theorem slope (hx : 0 < x) (d : ℝ) :
    HasDerivAt (fun y : ℝ => y^d) (d * (x^d/x)) x := by
  rw [← Real.rpow_sub_one hx.ne']
  exact Real.hasDerivAt_rpow_const (.inl hx.ne')

theorem adiabatic (hx : 0 < x) (hw : 0 < w) :
    HasDerivAt (work (fun y : ℝ => y ^ (1 / (1 + w))) x (w*x)) 0 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have he := (t.const_mul (-(w*x))).const_add x
  have hv := t.const_add 1
  have hz := he.fun_div hv (by simp)
  have hs := (slope hx (1 / (1+w))).comp_of_eq 0 hz (by simp)
  apply (hv.fun_mul hs).congr_deriv
  simp only [Function.comp_apply, mul_zero, add_zero, div_one, mul_one, one_mul, one_pow]
  field_simp
  ring

theorem law (ha : 0 < a) (ord : a ≤ b) (hw : 0 < w) :
    Law (fun y : ℝ => y ^ (1 / (1+w))) w a b := by
  refine ⟨hw, ha, ord, ?_, ?_, ?_⟩
  · exact fun _ hx => (slope (ha.trans_le hx.1) _).differentiableAt
  · intro x hx
    have hh := ha.trans_le hx.1
    rw [(slope hh _).deriv]
    positivity
  · exact fun _ hx => adiabatic (ha.trans_le hx.1) hw

theorem tangent (hx : 0 < x) (ht : 0 < x+t) (hd : 0 < d) (hd' : d ≤ 1) :
    (x+t)^d ≤ x^d + d*(x^d/x)*t := by
  have ge : -1 ≤ t/x := (le_div_iff₀ hx).mpr (by linarith)
  have h := rpow_one_add_le_one_add_mul_self ge hd.le hd'
  have eq : x+t = x*(1+t/x) := by field_simp
  calc
    _ = x^d * (1+t/x)^d := by rw [← Real.mul_rpow hx.le (by linarith), ← eq]
    _ ≤ x^d * (1+d*(t/x)) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le _)
    _ = _ := by ring

/-- Here the price is the ratio of entropy slopes. The weighted exchange
is actually at a local maximum, a stronger test than stationarity. -/
theorem stable (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hd' : d ≤ 1)
    (price : d*(a^d/a) = r*(d*(b^d/b))) :
    IsLocalMax (EntropyLink.path (fun y => y^d) (fun y => y^d) a b r) 0 := by
  have posA : ∀ᶠ z : ℝ in 𝓝 0, 0 < a + z :=
    (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by simpa using ha : 0 < a+(0:ℝ)))
  have posB : ∀ᶠ z : ℝ in 𝓝 0, 0 < b + -(r*z) := by
    have h : ContinuousAt (fun z : ℝ => b + -(r*z)) 0 := by fun_prop
    exact h.eventually (lt_mem_nhds (by simpa using hb : 0 < b + -(r*0)))
  apply (posA.and posB).mono
  intro t h
  change a + t > 0 ∧ b + -(r * t) > 0 at h
  have q := add_le_add (tangent ha h.1 hd hd') (tangent hb h.2 hd hd')
  simp only [EntropyLink.path, mul_zero, add_zero, neg_zero, sub_eq_add_neg]
  rw [price] at q
  linarith

def probe (_hr : 0 < r) : Carrier r 1 r where
  f := AddMonoidHom.id ℝ
  g := AddMonoidHom.id ℝ
  cont_f := continuous_id
  cont_g := continuous_id
  common := rfl
  nonzero := one_ne_zero
  ν := 1
  μ := r
  freq := one_pos
  cycles := by simp
  energy := by simp

/-- At every positive pair of ordered densities, EVERY positive w has a
model of the assumptions used for finite_law. They do not select w. -/
theorem exists_model (ha : 0 < a) (ord : a ≤ b) (hw : 0 < w) :
    ∃ (σ : ℝ → ℝ) (r : ℝ), Law σ w a b ∧ 0 < r ∧
      IsLocalMax (EntropyLink.path σ σ a b r) 0 ∧ Nonempty (Carrier r 1 r) := by
  let d := 1/(1+w)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity : 0 < 1+w)).mpr (by linarith)
  have hb := ha.trans_le ord
  let r := d*(a^d/a) / (d*(b^d/b))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨_, r, law ha ord hw, hr, stable ha hb hd hd' ?_, ⟨probe hr⟩⟩
  exact (div_mul_cancel₀ _ (by positivity)).symm

#print axioms slope
#print axioms adiabatic
#print axioms law
#print axioms tangent
#print axioms stable
#print axioms exists_model
end WorkRates.Witness
