import FieldCalibration
import ActionDensity

/- A periodic *axial* mode, with an independent count of equally weighted
   constituents for the state action coefficient of one sector. Families
   are separate matched experiments, not coherent sums of fields. -/
noncomputable section
namespace ModeCell

variable {L c ħ σ k V T I G χ q uB b : ℝ} {m n : ℕ}

/-- A full turn of the transverse frame, not merely a repeated intensity. -/
def closes (k L : ℝ) :=
  ∀ θ : ℝ, Real.cos (θ+k*L) = Real.cos θ ∧ Real.sin (θ+k*L) = Real.sin θ

theorem winding (hk : 0 < k) (hl : 0 < L) :
    closes k L ↔ ∃! m : ℕ, 0 < m ∧ k*L = (m:ℝ)*(2*Real.pi) := by
  constructor
  · intro h
    have e : Real.cos (k*L) = 1 := by simpa using (h 0).1
    obtain ⟨z,hz⟩ := (Real.cos_eq_one_iff _).mp e
    have hp : (0:ℝ) < (z:ℝ) := by
      by_contra! hle
      have hh := mul_nonpos_of_nonpos_of_nonneg hle (show 0 ≤ 2*Real.pi by positivity)
      rw [hz] at hh
      exact (mul_pos hk hl).not_ge hh
    have p : 0 < z := by exact_mod_cast hp
    have x : (z.toNat : ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg p.le
    refine ⟨z.toNat,⟨by omega,by rw [x,hz]⟩,?_⟩
    rintro n ⟨_,hn⟩
    have v : (n : ℝ) = (z.toNat : ℝ) := by
      apply mul_right_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
      rw [x,hz,hn]
    exact_mod_cast v
  · rintro ⟨m,⟨_,hm⟩,_⟩ θ
    rw [hm]
    exact ⟨Real.cos_add_nat_mul_two_pi θ m,Real.sin_add_nat_mul_two_pi θ m⟩

/-- Dimensionless strength at the axial length L. -/
def alpha (c ħ G L : ℝ) := G*ħ/(c^3*L^2)

/-- The dimensionless number read before a count is supplied. -/
def Y (σ χ q : ℝ) (m : ℕ) := σ*χ*(m:ℝ)/(4*q)

/-- For arbitrary positive dimensionless cell volume ν = k³ V. -/
theorem shape {ν : ℝ} (hc : 0 < c) (hk : 0 < k) (hv : 0 < V)
    (hν : ν = k^3*V) (ht : q = c*k*T)
    (hi : I = ActionDensity.weight ħ T V n) :
    I = ħ*(n:ℝ)*q*k^2/(c*ν) := by
  rw [hi,ActionDensity.weight,hν,ht]
  field_simp

theorem axial_volume (hv : V = σ*L^3) (hm : k*L = (m:ℝ)*(2*Real.pi)) :
    k^3*V = σ*((m:ℝ)*(2*Real.pi))^3 := by
  rw [hv,← hm]
  ring

theorem normalization (hc : 0 < c) (hl : 0 < L) (hs : 0 < σ)
    (hm : 0 < m) (hv : V = σ*L^3) (hw : k*L = (m:ℝ)*(2*Real.pi))
    (ht : q = c*k*T) (hi : I = ActionDensity.weight ħ T V n) :
    I = ħ*(n:ℝ)*q/(2*Real.pi*c*σ*(m:ℝ)*L^2) := by
  rw [hi,ActionDensity.weight,hv,ht]
  field_simp
  linear_combination -T*ħ*(n:ℝ)*hw

theorem identified (hc : 0 < c) (hl : 0 < L) (hs : 0 < σ)
    (hm : 0 < m) (hq : 0 < q)
    (hi : I = ħ*(n:ℝ)*q/(2*Real.pi*c*σ*(m:ℝ)*L^2)) :
    NewtonBridge.fit c G I χ ↔ Y σ χ q m = alpha c ħ G L * (n:ℝ) := by
  rw [hi,NewtonBridge.fit,Y,alpha]
  field_simp
  constructor <;> intro e <;> linarith only [e]

theorem magnetic (_hc : 0 < c) (hl : 0 < L) (hs : 0 < σ)
    (_hm : 0 < m) (hw : k*L = (m:ℝ)*(2*Real.pi))
    (hi : I = ħ*(n:ℝ)*q/(2*Real.pi*c*σ*(m:ℝ)*L^2)) :
    uB = I*(c^2*k^2)/2 ↔ uB*L^4 = Real.pi*ħ*c*m*n*q/σ := by
  have hk : k = (m:ℝ)*(2*Real.pi)/L := (eq_div_iff hl.ne').mpr hw
  rw [hk,hi]
  field_simp

theorem absolute_length {R : ℝ} (hl : 0 < L) (hr : 0 < R) (hb : 0 < uB) :
    uB*L^4 = uB*R^4 ↔ L = R := by
  rw [mul_right_inj' hb.ne',pow_left_inj₀ hl.le hr.le (by norm_num : 4 ≠ 0)]

theorem estimate (hc : 0 < c) (hl : 0 < L) (hh : 0 < ħ)
    (hn : 0 < n) (hq : 0 < q) :
    Y σ χ q m = alpha c ħ G L * (n:ℝ) ↔
      G = c^3*L^2*σ*χ*m/(4*ħ*n*q) := by
  rw [Y,alpha]
  field_simp
  constructor <;> intro e <;> linarith only [e]


/-- A certified unit increase in the action count determines the strength,
    even between different axial modes in the same cell. -/
theorem step {χ₂ q₂ : ℝ} {m₂ : ℕ}
    (one : Y σ χ q m = alpha c ħ G L*(n:ℝ))
    (two : Y σ χ₂ q₂ m₂ = alpha c ħ G L*↑(n+1 : ℕ)) :
    Y σ χ₂ q₂ m₂ - Y σ χ q m = alpha c ħ G L := by
  rw [two,one]
  push_cast
  ring

/-- All experiments must share one positive slope. -/
theorem family {ι : Type*} (o : ι) (N : ι → ℕ) (R : ι → ℝ)
    (hn : 0 < N o) (hr : 0 < R o) :
    (∃! a : ℝ, 0 < a ∧ ∀ i, R i = a * (N i : ℝ)) ↔
      ∀ i, R i * (N o : ℝ) = R o * (N i : ℝ) := by
  have p : (0:ℝ) < N o := by exact_mod_cast hn
  constructor
  · rintro ⟨a,⟨_,h⟩,_⟩ i
    rw [h i,h o]
    ring
  · intro h
    refine ⟨R o/(N o:ℝ),⟨by positivity,fun i => ?_⟩,?_⟩
    · rw [div_mul_eq_mul_div,eq_div_iff p.ne']
      exact h i
    · rintro a ⟨_,ha⟩
      exact (eq_div_iff p.ne').mpr (ha o).symm

/-- A product determined without a count, clock ratio or quantum postulate. -/
theorem magnetic_product (hw : k*L=(m:ℝ)*(2*Real.pi))
    (fit : NewtonBridge.fit c G I χ) (e : uB=I*(c^2*k^2)/2) :
    4*G*L^2*uB = Real.pi*c^4*χ*(m:ℝ)^2 := by
  have sq := congrArg (fun x : ℝ => x^2) hw
  unfold NewtonBridge.fit at fit
  rw [e]
  linear_combination 2*G*I*c^2*sq - Real.pi*c^2*(m:ℝ)^2*fit

/-- A field measurement and a unit count increment eliminate L and the
    initial count. Only the positive root is admissible for positive G. -/
theorem squared {δ : ℝ} (_hc : 0<c) (hl : 0<L) (hh : 0<ħ) (hb : 0<uB)
    (hδ : δ=alpha c ħ G L)
    (prod : 4*G*L^2*uB=Real.pi*c^4*χ*(m:ℝ)^2) :
    G^2=Real.pi*c^7*δ*χ*(m:ℝ)^2/(4*ħ*uB) := by
  rw [hδ,alpha]
  field_simp
  linear_combination G*prod

theorem same_length_test {v ψ : ℝ} {r : ℕ} (hg : 0 < G) (hl : 0 < L)
    (e : 4*G*L^2*uB=Real.pi*c^4*χ*(m:ℝ)^2)
    (f : 4*G*L^2*v=Real.pi*c^4*ψ*(r:ℝ)^2) :
    uB*ψ*(r:ℝ)^2 = v*χ*(m:ℝ)^2 := by
  apply mul_left_cancel₀ (show 4*G*L^2 ≠ 0 by positivity)
  linear_combination ψ*(r:ℝ)^2*e - χ*(m:ℝ)^2*f


/-- The two reduced equations, with I and k eliminated. -/
def compatible (c ħ σ L G χ q uB : ℝ) (m n : ℕ) :=
  Y σ χ q m = alpha c ħ G L*(n:ℝ) ∧ uB*L^4=Real.pi*ħ*c*m*n*q/σ

theorem compatible_iff (hc : 0 < c) (hl : 0 < L) (hs : 0 < σ)
    (hm : 0 < m) (hq : 0 < q)
    (hw : k*L = (m:ℝ)*(2*Real.pi))
    (hi : I = ħ*(n:ℝ)*q/(2*Real.pi*c*σ*(m:ℝ)*L^2)) :
    compatible c ħ σ L G χ q uB m n ↔
      NewtonBridge.fit c G I χ ∧ uB = I*(c^2*k^2)/2 := by
  rw [compatible,identified hc hl hs hm hq hi,magnetic hc hl hs hm hw hi]

/-- Joint dilation. Take s = 1 to keep the shape or s = 1/b⁴ to keep uB. -/
theorem dilation {s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (h : compatible c ħ σ L G χ q uB m n) :
    compatible c ħ (s*σ) (b*L) (s*b^2*G) χ q (uB/(s*b^4)) m n := by
  constructor
  · have ey : Y (s*σ) χ q m = s*Y σ χ q m := by unfold Y; ring
    have ea : alpha c ħ (s*b^2*G) (b*L) = s*alpha c ħ G L := by
      unfold alpha
      field_simp
    rw [ey,ea,h.1]
    ring
  · rw [mul_pow]
    calc
      _ = (uB*L^4)/s := by field_simp
      _ = _ := by rw [h.2]; ring

/-- Without independent counts, even an absolute field density leaves
    a discrete ambiguity in length and G at fixed shape. -/
theorem recount (d : ℕ) (hd : 0 < d)
    (h : compatible c ħ σ L G χ q uB m n) :
    compatible c ħ σ ((d:ℝ)*L) (G/(d:ℝ)^2) χ q uB m (d^4*n) := by
  constructor
  · rw [h.1,alpha,alpha]
    push_cast
    field_simp
  · rw [mul_pow,show uB*((d:ℝ)^4*L^4)=(d:ℝ)^4*(uB*L^4) by ring,h.2]
    push_cast
    ring

/-- Repeating the same mode in a larger periodic box is a change of
    bookkeeping. The count is extensive and the winding scales linearly. -/
theorem supercell (d : ℕ) (hd : 0 < d)
    (h : compatible c ħ σ L G χ q uB m n) :
    compatible c ħ σ ((d:ℝ)*L) G χ q uB (d*m) (d^3*n) := by
  constructor
  · have ey : Y σ χ q (d*m) = (d:ℝ)*Y σ χ q m := by
      unfold Y
      push_cast
      ring
    rw [ey,h.1,alpha,alpha]
    push_cast
    field_simp
  · rw [mul_pow,show uB*((d:ℝ)^4*L^4)=(d:ℝ)^4*(uB*L^4) by ring,h.2]
    push_cast
    ring

theorem wave_strength (hl : 0 < L) (hw : k*L=(m:ℝ)*(2*Real.pi)) :
    ((m:ℝ)*(2*Real.pi))^2*alpha c ħ G L = G*ħ*k^2/c^3 := by
  rw [← hw,alpha]
  field_simp

variable {o : LocalScale.Readings} {μ g d Q H δ : ℝ}

/-- The product ckT is a dimensionless reading. T = g/d is assumed. -/
theorem read_q (hc : 0 < c) (hk : 0 < k) (ht : 0 < T) (hq : Q ≠ 0)
    (r : LocalScale.Ratios o (c^2*k^2) μ g d Q H) (t : T = g/d) :
    Real.sqrt (LocalScale.X o * LocalScale.QT o ^ 2) = c*k*T := by
  have v : LocalScale.X o * LocalScale.QT o ^ 2 = (c*k*T)^2 := by
    rw [r.x,LocalScale.scale r hq,← t]
    field_simp
  rw [v,Real.sqrt_sq (by positivity)]

/-- A strength at the matter half-gap, independent of the bookkeeping
    convention for the spatial box. The gap itself must be identified. -/
theorem gap_strength (hc : 0 < c) (hk : 0 < k) (hl : 0 < L)
    (hh : 0 < ħ) (hq : Q ≠ 0)
    (r : LocalScale.Ratios o (c^2*k^2) μ g d Q H)
    (hw : k*L = (m:ℝ)*(2*Real.pi)) (hδ : δ = alpha c ħ G L) :
    G*(ħ*μ/c^2)^2/(ħ*c) =
      ((m:ℝ)*(2*Real.pi))^2*δ*LocalScale.U o^2/LocalScale.X o := by
  rw [hδ,wave_strength hl hw,r.x,r.u]
  field_simp

end ModeCell
