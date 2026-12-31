import PhysicalPairs

/-!
Inverse problem for the equatorial preparation with unknown clock gain.
Only the reading B = c b has unknown scale. The input velocity q₀ = 1,
r₀ = 1, the gauge and the oriented mode frame remain fixed in the model.
The scalar curvature is independently calibrated in those units. Its
slope cannot be supplied by inserting unknown parameters into the field
equation and treating the computed value as independent data.
-/
noncomputable section
namespace ClockRecovery
open GravityFlow (Path b u z scale)
open PhysicalPairs (Trial ricci admissible responses gravity_response)
open Set Filter
open scoped Topology

def clock (c : ℝ) (γ : Path) (t : ℝ) := c * b γ t

/-- All four numerators vanish on the initial slice. -/
def readings (c : ℝ) (γ : Path) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (u γ t / clock c γ t, z γ t / clock c γ t, (scale γ t - 1) / clock c γ t,
    ricci γ t / clock c γ t)

def Observed (c : ℝ) (γ : Path) (A Z L D : ℝ) : Prop :=
  Tendsto (readings c γ) (𝓝[>] 0) (𝓝 (A,Z,L,D))

variable {κ m g l ε c A Z L D : ℝ} {γ : Path}

theorem increasing (h : Trial κ m g l γ ε) (hc : 0 < c) :
    StrictMonoOn (clock c γ) (Ioo (-ε) ε) :=
  fun _ hs _ ht hst => mul_lt_mul_of_pos_left (h.clock hs ht hst) hc

theorem slopes (h : Trial κ m g l γ ε) (_hc : 0 < c) :
    Observed c γ (-(2*m)/c) (2*g/c) (l/c) (24*κ*m*g/c) := by
  have R := responses h
  have H := (R.fst_nhds.div_const c).prodMk_nhds
    ((R.snd_nhds.fst_nhds.div_const c).prodMk_nhds
      ((R.snd_nhds.snd_nhds.div_const c).prodMk_nhds ((gravity_response h).div_const c)))
  refine H.congr fun t => ?_
  simp only [PhysicalPairs.readings,readings,clock,div_div,mul_comm (b γ t) c]

theorem equations (h : Trial κ m g l γ ε) (hc : 0 < c) (obs : Observed c γ A Z L D) :
    A = -(2*m)/c ∧ Z = 2*g/c ∧ L = l/c ∧ D = 24*κ*m*g/c := by
  simpa using tendsto_nhds_unique obs (slopes h hc)

theorem inverse (h : Trial κ m g l γ ε) (hc : 0 < c) (obs : Observed c γ A Z L D) :
    m = -(A*c)/2 ∧ g = Z*c/2 ∧ l = L*c ∧ κ = (L*c)^2/20 := by
  obtain ⟨rfl,rfl,rfl,_⟩ := equations h hc obs
  have C := (admissible κ m g l).mp ⟨γ,ε,h⟩
  simp only [div_mul_cancel₀ _ hc.ne',C]
  refine ⟨?_,?_,trivial,?_⟩ <;> ring

theorem cubic (h : Trial κ m g l γ ε) (hc : 0 < c) (obs : Observed c γ A Z L D) :
    3*A*Z*L^2*c^3 = -10*D := by
  have hd := (equations h hc obs).2.2.2
  obtain ⟨hm,hg,_,hk⟩ := inverse h hc obs
  rw [hd,hm,hg,hk]
  field_simp
  ring

/-- With this gain, the compatibility equation suffices for existence of
a local solution of all the coupled equations, not just a set of numbers. -/
theorem realizable (A Z L D : ℝ) (hc : 0 < c) :
    (∃ κ m g l γ ε, Trial κ m g l γ ε ∧ Observed c γ A Z L D) ↔
      3*A*Z*L^2*c^3 = -10*D := by
  constructor
  · rintro ⟨_,_,_,_,_,_,h,obs⟩
    exact cubic h hc obs
  · intro eq
    obtain ⟨γ,ε,h⟩ := (admissible ((L*c)^2/20) (-(A*c)/2) (Z*c/2) (L*c)).mpr (by ring)
    refine ⟨_,_,_,_,γ,ε,h,?_⟩
    have H := slopes h hc
    have hd : 24 * ((L*c)^2/20) * (-(A*c)/2) * (Z*c/2) / c = D := by
      apply (div_eq_iff hc.ne').mpr
      linear_combination -c/10 * eq
    rw [hd,show -(2*(-(A*c)/2))/c = A by field_simp,
      show 2*(Z*c/2)/c = Z by field_simp,mul_div_cancel_right₀ _ hc.ne'] at H
    exact H

theorem gain_unique (h : Trial κ m g l γ ε) (hc : 0 < c)
    (obs : Observed c γ A Z L D) (hne : κ*m*g ≠ 0) :
    ∃! c' : ℝ, 0 < c' ∧ 3*A*Z*L^2*c'^3 = -10*D := by
  have H := cubic h hc obs
  have hd : D ≠ 0 := by
    rw [(equations h hc obs).2.2.2,show 24*κ*m*g = 24*(κ*m*g) by ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hne) hc.ne'
  have nz : 3*A*Z*L^2 ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at H
    exact hd (by linarith)
  refine ⟨c,⟨hc,H⟩,?_⟩
  rintro c' ⟨pos,eq⟩
  exact (pow_left_inj₀ pos.le hc.le (by decide : (3:ℕ) ≠ 0)).mp
    (mul_left_cancel₀ nz (eq.trans H.symm))

theorem identify {κ' m' g' l' ε' c' : ℝ} {γ' : Path}
    (h : Trial κ m g l γ ε) (hc : 0 < c) (obs : Observed c γ A Z L D)
    (hne : κ*m*g ≠ 0) (k : Trial κ' m' g' l' γ' ε')
    (hc' : 0 < c') (obs' : Observed c' γ' A Z L D) :
    c = c' ∧ κ = κ' ∧ m = m' ∧ g = g' ∧ l = l' := by
  have same := (gain_unique h hc obs hne).unique ⟨hc,cubic h hc obs⟩ ⟨hc',cubic k hc' obs'⟩
  subst c'
  obtain ⟨e,f,r,s⟩ := inverse h hc obs
  obtain ⟨e',f',r',s'⟩ := inverse k hc obs'
  exact ⟨rfl,s.trans s'.symm,e.trans e'.symm,f.trans f'.symm,r.trans r'.symm⟩

/-- At zero curvature slope, every positive gain fits if one fits.
This concerns these four initial slopes alone. -/
theorem singular (h : Trial κ m g l γ ε) (hc : 0 < c)
    (obs : Observed c γ A Z L 0) {c' : ℝ} (hc' : 0 < c') :
    ∃ κ' m' g' l' γ' ε', Trial κ' m' g' l' γ' ε' ∧ Observed c' γ' A Z L 0 := by
  have H := cubic h hc obs
  rw [mul_zero] at H
  have hz := (mul_eq_zero.mp H).resolve_right (pow_ne_zero _ hc.ne')
  exact (realizable A Z L 0 hc').mpr (by rw [hz,zero_mul,mul_zero])

theorem singular_pair :
    ∃ γ γ' ε ε', Trial (1/5) 0 7 2 γ ε ∧ Trial (4/5) 0 14 4 γ' ε' ∧
      Observed 1 γ 0 14 2 0 ∧ Observed 2 γ' 0 14 2 0 := by
  obtain ⟨γ,ε,h⟩ := (admissible (1/5) 0 7 2).mpr (by norm_num)
  obtain ⟨γ',ε',k⟩ := (admissible (4/5) 0 14 4).mpr (by norm_num)
  refine ⟨γ,γ',ε,ε',h,k,?_,?_⟩
  · convert slopes h zero_lt_one using 1 <;> norm_num
  · convert slopes k (by norm_num : (0:ℝ) < 2) using 1 <;> norm_num

/-- If the curvature reading is missing, any positive gain can reproduce
the other three slopes. When A, Z and L are nonzero these gains predict
different curvature slopes. -/
theorem without_curvature (A Z L : ℝ) (hc : 0 < c) :
    ∃ κ m g l γ ε, Trial κ m g l γ ε ∧
      Observed c γ A Z L (-(3*A*Z*L^2*c^3)/10) :=
  (realizable _ _ _ _ hc).mpr (by ring)

end ClockRecovery
