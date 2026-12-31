import NewtonBridge

/- Integer occupancy is a new postulate for a homogeneous sector at r = 1.
   The counted action is the extensive coefficient of the normalized state.
   The action integral along an arbitrary path need not be quantized. -/
noncomputable section
namespace ActionDensity

variable {c ħ G J I χ V W T U δ : ℝ} {n k : ℕ}

def weight (ħ T V : ℝ) (n : ℕ) := ħ * (n : ℝ) * T / V

def signal (c ħ χ T V : ℝ) := c^2 * χ * V / (8 * Real.pi * ħ * T)

/-- A fixed unit of action per constituent, together with additivity. -/
theorem extensive (A : ℕ → ℝ) (unit : A 1 = ħ)
    (join : ∀ i j, A (i+j) = A i + A j) (n : ℕ) :
    A n = ħ * (n : ℝ) := by
  induction n with
  | zero =>
    have h := join 0 0
    simp only [Nat.add_zero] at h
    simp only [Nat.cast_zero, mul_zero]
    linarith
  | succ n ih =>
    rw [join,ih,unit,Nat.cast_succ]
    ring

theorem density {ε : ℝ} (hv : 0 < V) (count : ε * V = ħ * (n : ℝ)) (T : ℝ) :
    ε * T = weight ħ T V n := by
  rw [weight,← count]
  field_simp

theorem joined (hv : 0 < V) (hw : 0 < W) (ħ T : ℝ) (n k : ℕ) :
    (V+W)*weight ħ T (V+W) (n+k) =
      V*weight ħ T V n + W*weight ħ T W k := by
  simp only [weight,Nat.cast_add]
  field_simp

theorem signal_iff (hh : 0 < ħ) (ht : 0 < T) (hv : 0 < V) :
    NewtonBridge.fit c G (weight ħ T V n) χ ↔ signal c ħ χ T V = G*(n : ℝ) := by
  rw [NewtonBridge.fit,weight,signal]
  field_simp

theorem counted (hh : 0 < ħ) (ht : 0 < T) (hv : 0 < V) (hn : 0 < n)
    (fit : NewtonBridge.fit c G (weight ħ T V n) χ) :
    G = signal c ħ χ T V / (n : ℝ) := by
  rw [(signal_iff hh ht hv).mp fit]
  field_simp

/-- A controlled single increment determines G even with unknown baseline
    and different kinetic weights in the two runs. -/
theorem single {ξ : ℝ} (hh : 0 < ħ) (ht : 0 < T) (hv : 0 < V) (hu : 0 < U) (hw : 0 < W)
    (first : NewtonBridge.fit c G (weight ħ T V n) χ)
    (second : NewtonBridge.fit c G (weight ħ U W (n+1)) ξ) :
    signal c ħ ξ U W - signal c ħ χ T V = G := by
  rw [(signal_iff hh hu hw).mp second,(signal_iff hh ht hv).mp first,Nat.cast_add,Nat.cast_one]
  ring

/-- In a common field normalization, count differences recover the
    inertial coefficient before any gravitational equation is used. -/
theorem difference (ht : 0 < T) (hv : 0 < V) (hu : 0 < U) (hw : 0 < W)
    (first : I = weight ħ T V n) (second : I = weight ħ U W (n+k)) :
    I * (W/U-V/T) = ħ*(k : ℝ) := by
  have a : I*(V/T)=ħ*(n:ℝ) := by rw [first,weight]; field_simp
  have b : I*(W/U)=ħ*((n+k:ℕ):ℝ) := by rw [second,weight]; field_simp
  rw [mul_sub,b,a,Nat.cast_add]
  ring

theorem infer (hh : 0 < ħ) (hi : 0 < I) (ht : 0 < T) (hv : 0 < V)
    (hu : 0 < U) (hw : 0 < W)
    (first : I = weight ħ T V n) (second : I = weight ħ U W (n+1)) :
    0 < W/U-V/T ∧ I = ħ / (W/U-V/T) ∧
    (NewtonBridge.fit c G I χ ↔ G = c^2*χ*(W/U-V/T)/(8*Real.pi*ħ)) := by
  have e := difference ht hv hu hw first second
  rw [Nat.cast_one,mul_one] at e
  have p : 0 < W/U-V/T := pos_of_mul_pos_right (e.symm ▸ hh) hi.le
  refine ⟨p,(eq_div_iff p.ne').mpr e,?_⟩
  have b : c^2*χ*(W/U-V/T)/(8*Real.pi*ħ) = NewtonBridge.estimate c I χ := by
    rw [← e,NewtonBridge.estimate]
    generalize W/U-V/T = x at p ⊢
    field_simp
  rw [b,NewtonBridge.calibrated hi]
  exact eq_comm

/-- Even when counts are fixed, dimensionless cell geometry alone permits
    a continuous choice of unit. -/
theorem rescale (hb : 0 < δ) (ht : 0 < T) (hv : 0 < V) (n : ℕ) (ħ c G χ : ℝ) :
    weight ħ (δ*T) (δ^3*V) n = weight ħ T V n / δ^2 ∧
    ((NewtonBridge.fit c (δ^2*G) (weight ħ (δ*T) (δ^3*V) n) χ) ↔
      NewtonBridge.fit c G (weight ħ T V n) χ) := by
  have e : weight ħ (δ*T) (δ^3*V) n = weight ħ T V n / δ^2 := by
    unfold weight
    field_simp
  refine ⟨e,?_⟩
  rw [e,NewtonBridge.fit,NewtonBridge.fit]
  field_simp

variable {ι : Type*} {Y : ι → ℝ} {N : ι → ℕ}

def fits (Y : ι → ℝ) (G : ℝ) (N : ι → ℕ) : Prop :=
  0 < G ∧ ∀ i, 0 < N i ∧ Y i = G * (N i : ℝ)

/-- Unknown counts can be multiplied together with a compensating change
    of the universal coupling. -/
theorem replicate (h : fits Y G N) (hk : 0 < k) :
    fits Y (G/(k:ℝ)) (fun i => k*N i) := by
  refine ⟨div_pos h.1 (by positivity),fun i => ⟨Nat.mul_pos hk (h.2 i).1,?_⟩⟩
  rw [(h.2 i).2,Nat.cast_mul]
  field_simp

theorem integer_sum (h : fits Y G N) (s : Finset ι) (z : ι → ℤ) :
    (∑ i ∈ s, (z i : ℝ)*Y i) = G * (↑(∑ i ∈ s, z i * (N i : ℤ)) : ℝ) := by
  rw [Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(h.2 i).2,Int.cast_mul,Int.cast_natCast]
  ring

/-- A finite signed combination of one witnesses primitive counts.
    All alternative couplings are then exactly G/k. -/
theorem primitive (h : fits Y G N) (s : Finset ι) (z : ι → ℤ)
    (prim : (∑ i ∈ s, z i * (N i : ℤ)) = 1) :
    (∃ M, fits Y J M) ↔ ∃ k : ℕ, 0 < k ∧ J = G / (k : ℝ) := by
  constructor
  · rintro ⟨M,p⟩
    let j := ∑ i ∈ s, z i * (M i : ℤ)
    have e : G = J * (j:ℝ) := by
      have u := integer_sum h s z
      rw [prim,Int.cast_one,mul_one] at u
      exact u.symm.trans (integer_sum p s z)
    have pj : (0:ℝ) < (j:ℝ) := pos_of_mul_pos_right (e ▸ h.1) p.1.le
    have ij : 0 < j := Int.cast_pos.mp pj
    have jn : (j.toNat:ℝ) = (j:ℝ) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg ij.le]
    refine ⟨j.toNat,Nat.cast_pos (α:=ℝ) |>.mp (by rwa [jn]),?_⟩
    rw [jn,e]
    field_simp
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,replicate h hk⟩

/-- A finite positive family fits exactly iff all ratios to one anchor
    can be written as positive integer ratios. -/
theorem commensurable [Fintype ι] (o : ι) (hy : ∀ i, 0 < Y i) :
    (∃ G N, fits Y G N) ↔
      ∀ i, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Y i*(q:ℝ) = Y o*(p:ℝ) := by
  classical
  constructor
  · rintro ⟨g,n,h⟩ i
    refine ⟨n i,n o,(h.2 i).1,(h.2 o).1,?_⟩
    rw [(h.2 i).2,(h.2 o).2]
    ring
  · intro h
    choose p q hp hq he using h
    let D := ∏ i, q i
    have hd : 0 < D := Finset.prod_pos fun i _ => hq i
    refine ⟨Y o/(D:ℝ),fun i => p i * (D/q i),div_pos (hy o) (by positivity),?_⟩
    intro i
    have e : q i * (D/q i) = D :=
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    have hj : 0 < D/q i := Nat.pos_of_ne_zero (fun hz => by
      rw [hz,mul_zero] at e
      exact hd.ne' e.symm)
    refine ⟨Nat.mul_pos (hp i) hj,?_⟩
    have ed : (q i:ℝ) * ((D/q i:ℕ):ℝ) = (D:ℝ) := by rw [← Nat.cast_mul,e]
    rw [Nat.cast_mul]
    field_simp
    rw [← ed,← mul_assoc,he i]

/-- Without an upper bound on the counts, every sufficiently small positive
    candidate is consistent to a fixed absolute tolerance on Y. -/
theorem finite_precision (hy : ∀ i, 0 < Y i) (hg : 0 < G) (hgδ : G ≤ δ) :
    ∃ M : ι → ℕ, ∀ i, 0 < M i ∧ Y i ≤ G*(M i:ℝ) ∧ G*(M i:ℝ) < Y i + δ := by
  refine ⟨fun i => ⌈Y i/G⌉₊,fun i => ?_⟩
  have p := div_pos (hy i) hg
  refine ⟨Nat.ceil_pos.mpr p,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hg).mp (Nat.le_ceil _)
  · have a := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one p.le) hg
    rw [mul_add,mul_div_cancel₀ _ hg.ne',mul_one] at a
    exact a.trans_le (add_le_add_right hgδ _)

end ActionDensity
