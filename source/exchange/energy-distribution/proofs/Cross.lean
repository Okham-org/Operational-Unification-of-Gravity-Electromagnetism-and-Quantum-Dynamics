import ExchangeSelection

/-!
Two preparations may have different mixing coefficients. Each coefficient
is common to all channels of its own preparation. The equilibrium vector q
is shared. No positivity or total-budget constraints on q are inferred here.
-/
noncomputable section
namespace Cross
open Set Selection

theorem forward {a x y q : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (hy : y = mix a x q) :
    1 ≤ 1/(1-a) ∧ q = x + 1/(1-a)*(y-x) := by
  have p := sub_pos.mpr ha.2
  constructor
  · rw [le_div_iff₀ p]
    linarith [ha.1]
  · rw [hy, mix]
    field_simp
    ring

theorem backward {t x y q : ℝ} (ht : 1 ≤ t) (hq : q = x + t*(y-x)) :
    1-1/t ∈ Ico (0:ℝ) 1 ∧ 1/(1-(1-1/t)) = t ∧ y = mix (1-1/t) x q := by
  have p : 0 < t := by linarith
  refine ⟨⟨sub_nonneg.mpr ((div_le_iff₀ p).mpr (by simpa)),
    sub_lt_self _ (div_pos one_pos p)⟩, ?_, ?_⟩
  · simp
  · rw [mix, hq]
    field_simp
    ring

variable {I : Type*}

def Fits (x y q : I → ℝ) : Prop :=
  ∃ a ∈ Ico (0:ℝ) 1, ∀ k, y k = mix a (x k) (q k)

def Ray (x y q : I → ℝ) (t : ℝ) : Prop :=
  ∀ k, q k = x k + t*(y k - x k)

theorem fits_iff {x y q : I → ℝ} :
    Fits x y q ↔ ∃ t, 1 ≤ t ∧ Ray x y q t := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨1/(1-a), (forward ha (x:=0) (q:=0) rfl).1,
      fun k => (forward ha (h k)).2⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨1-1/t, (backward ht (x:=0) (y:=0) rfl).1,
      fun k => (backward ht (h k)).2.2⟩

/-- d and e are second minus first initial values. -/
theorem cramer {u v r s d e t₁ t₂ : ℝ} (hd : u*s-v*r ≠ 0)
    (hi : t₁*u - t₂*r = d) (hj : t₁*v - t₂*s = e) :
    t₁ = (d*s-e*r)/(u*s-v*r) ∧ t₂ = (d*v-e*u)/(u*s-v*r) := by
  constructor <;> rw [eq_div_iff hd, ← hi, ← hj] <;> ring

def det (x y z w : I → ℝ) (i j : I) :=
  (y i-x i)*(w j-z j) - (y j-x j)*(w i-z i)

def first (x y z w : I → ℝ) (i j : I) :=
  ((z i-x i)*(w j-z j) - (z j-x j)*(w i-z i))/det x y z w i j

def second (x y z w : I → ℝ) (i j : I) :=
  ((z i-x i)*(y j-x j) - (z j-x j)*(y i-x i))/det x y z w i j

variable {x y z w q : I → ℝ} {i j : I}

theorem identify (hd : det x y z w i j ≠ 0) {t₁ t₂ : ℝ}
    (h : Ray x y q t₁) (g : Ray z w q t₂) :
    t₁ = first x y z w i j ∧ t₂ = second x y z w i j := by
  have e (k : I) : t₁*(y k-x k) - t₂*(w k-z k) = z k-x k := by
    linarith only [h k, g k]
  unfold det at hd
  exact cramer hd (e i) (e j)

/-- Two coordinates determine the candidate. Both lower bounds and every
remaining channel must still be checked for compatibility. -/
theorem common_iff (hd : det x y z w i j ≠ 0) :
    Fits x y q ∧ Fits z w q ↔
      1 ≤ first x y z w i j ∧ 1 ≤ second x y z w i j ∧
      Ray x y q (first x y z w i j) ∧ Ray z w q (second x y z w i j) := by
  rw [fits_iff, fits_iff]
  constructor
  · rintro ⟨⟨t,ht,h⟩,⟨u,hu,g⟩⟩
    obtain ⟨rfl,rfl⟩ := identify hd h g
    exact ⟨ht,hu,h,g⟩
  · rintro ⟨ht,hu,h,g⟩
    exact ⟨⟨_,ht,h⟩,⟨_,hu,g⟩⟩

theorem unique (hd : det x y z w i j ≠ 0) {q' : I → ℝ}
    (h : Fits x y q ∧ Fits z w q) (g : Fits x y q' ∧ Fits z w q') : q = q' := by
  funext k
  exact ((common_iff hd).mp h).2.2.1 k |>.trans (((common_iff hd).mp g).2.2.1 k).symm

theorem third (h : Fits x y q) (move : y i ≠ x i) (k : I) :
    q i ≠ x i ∧ y k = x k + (y i-x i)/(q i-x i)*(q k-x k) := by
  obtain ⟨a,_,ha⟩ := h
  have e (l : I) : y l - x l = (1-a)*(q l-x l) := by rw [ha, mix]; ring
  have ne : q i ≠ x i := by
    intro same
    apply move
    apply sub_eq_zero.mp
    rw [e, same, sub_self, mul_zero]
  refine ⟨ne, ?_⟩
  rw [e i, mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne), ← e k, add_sub_cancel]

/-- A direct decision criterion when the common equilibrium is unknown. -/
theorem exists_iff (hd : det x y z w i j ≠ 0) :
    (∃! p, Fits x y p ∧ Fits z w p) ↔
      1 ≤ first x y z w i j ∧ 1 ≤ second x y z w i j ∧
        ∀ k, x k + first x y z w i j * (y k-x k) =
          z k + second x y z w i j * (w k-z k) := by
  constructor
  · rintro ⟨p,h,_⟩
    obtain ⟨ht,hu,r,s⟩ := (common_iff hd).mp h
    exact ⟨ht,hu,fun k => (r k).symm.trans (s k)⟩
  · rintro ⟨ht,hu,e⟩
    let p (k : I) := x k + first x y z w i j * (y k-x k)
    have h : Fits x y p ∧ Fits z w p := (common_iff hd).mpr ⟨ht,hu,fun _ => rfl,e⟩
    exact ⟨p,h,fun _ g => unique hd g h⟩

end Cross
