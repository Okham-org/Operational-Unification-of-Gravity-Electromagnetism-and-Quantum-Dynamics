import Resolution

/-! Characterizing the scalar merger cost in one real symmetric screen.
Use coordinates x = a-d, y = 2b. Isotropy is equality on all circles.
The price of an equal-weight symmetric split is assumed independent of
its center. No regularity is postulated for the cost. -/
noncomputable section
namespace Cost
open ResponseLaw

abbrev Price := ℝ → ℝ → ℝ

def CenterFree (G : Price) : Prop :=
  ∀ x y u v : ℝ, G (x+u) (y+v) + G (x-u) (y-v) - 2*G x y =
    G u v + G (-u) (-v)

def Isotropic (G : Price) : Prop :=
  ∀ x y u v : ℝ, x^2+y^2 = u^2+v^2 → G x y = G u v

structure Rules (G : Price) : Prop where
  empty : G 0 0 = 0
  nonnegative : ∀ x y, 0 ≤ G x y
  isotropic : Isotropic G
  independent : CenterFree G

def axis (G : Price) (t : ℝ) := G (Real.sqrt t) 0

variable {G : Price} {s t H : ℝ}

theorem radial (g : Isotropic G) (x y : ℝ) : G x y = axis G (x^2 + y^2) := by
  apply g
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem addition (g : Rules G) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    axis G (s+t) = axis G s + axis G t := by
  have eq := g.independent (Real.sqrt s) 0 0 (Real.sqrt t)
  simp only [add_zero,zero_add,sub_zero,zero_sub,neg_zero] at eq
  have f (a b : ℝ) : G a b = axis G (a^2+b^2) := radial g.isotropic a b
  simp only [f, neg_sq, Real.sq_sqrt hs, Real.sq_sqrt ht, zero_pow (by decide : 2 ≠ 0),
    zero_add,add_zero] at eq
  linarith

theorem bounded (g : Rules G) {z : ℝ} (hz : inside H z) :
    |axis G z| ≤ axis G H := by
  have e := addition g hz.1 (sub_nonneg.mpr hz.2)
  rw [add_sub_cancel] at e
  have pos (u : ℝ) : 0 ≤ axis G u := g.nonnegative _ _
  rw [abs_of_nonneg (pos z),e]
  exact le_add_of_nonneg_right (pos _)

theorem split_test (g : Rules G) (H : ℝ) : test (axis G) H 0 := by
  intro x hx
  have e := addition g hx.1 hx.1
  rcases le_total (x+x) H with lo | hi
  · refine ⟨0,x+x,Or.inl rfl,⟨add_nonneg hx.1 hx.1,lo⟩,zero_add _,?_⟩
    have z : axis G 0 = 0 := by simpa [axis] using g.empty
    rw [z,zero_add,e,sub_self,abs_zero]
  · have u := sub_nonneg.mpr hi
    have b := addition g (hx.1.trans hx.2) u
    rw [add_sub_cancel] at b
    exact ⟨H,x+x-H,Or.inr rfl,⟨u,by linarith [hx.2]⟩,by ring,
      by rw [← b,← e,sub_self,abs_zero]⟩

theorem linear (g : Rules G) (ht : 0 ≤ t) :
    axis G t = axis G 1 * t := by
  have h : 0 < t+1 := by linarith
  obtain ⟨k,e,_⟩ := (affine_iff (B:=axis G) h (M:=axis G (t+1))
    (fun _ hz => bounded g hz)).mp (split_test g _)
  have f := e t ⟨ht,by linarith⟩
  have p := e 1 ⟨zero_le_one,by linarith⟩
  have z : axis G 0 = 0 := by simpa [axis] using g.empty
  rw [z,sub_zero,mul_one] at p
  rw [z,sub_zero] at f
  rw [p,f]

theorem unique (g : Rules G) :
    ∃! k : ℝ, 0 ≤ k ∧ ∀ x b, G x (2*b) = k * Resolution.shear x b := by
  refine ⟨2 * axis G 1,⟨mul_nonneg (by norm_num) (g.nonnegative _ _),?_⟩,?_⟩
  · intro x b
    rw [radial g.isotropic,linear g (by positivity)]
    unfold Resolution.shear
    ring
  · intro k hk
    have e := hk.2 1 0
    simp [Resolution.shear] at e
    unfold axis
    rw [Real.sqrt_one]
    linarith

theorem sufficient {k : ℝ} (hk : 0 ≤ k)
    (formula : ∀ x b, G x (2*b) = k * Resolution.shear x b) : Rules G := by
  have eq (x y : ℝ) : G x y = k * (x^2 + y^2) / 2 := by
    have h := formula x (y/2)
    rw [show 2*(y/2)=y by ring] at h
    rw [h]
    unfold Resolution.shear
    ring
  constructor
  · rw [eq]; ring
  · intro x y
    rw [eq]
    positivity
  · intro x y u v h
    rw [eq,eq,h]
  · intro x y u v
    simp only [eq]
    ring

theorem classification : Rules G ↔
    ∃! k : ℝ, 0 ≤ k ∧ ∀ x b, G x (2*b) = k * Resolution.shear x b := by
  constructor
  · exact unique
  · rintro ⟨k,⟨hk,f⟩,_⟩
    exact sufficient hk f

theorem free {k : ℝ} (hk : 0 ≤ k) :
    Rules (fun x y => k * Resolution.shear x (y/2)) := by
  apply sufficient hk
  intro x b
  rw [mul_div_cancel_left₀ b (by norm_num : (2:ℝ) ≠ 0)]

/-- Averaging child powers before subtracting center power.
For an equal split this loss can depend on position. -/
def loss (G : Price) (x y u v : ℝ) :=
  (G (x+u) (y+v) + G (x-u) (y-v))/2 - G x y

/-- Two refinements of equal weight telescope for every price. -/
theorem telescope (G : Price) (x y u v a b c d : ℝ) :
    loss G x y u v + (loss G (x+u) (y+v) a b + loss G (x-u) (y-v) c d)/2 =
      (G (x+u+a) (y+v+b) + G (x+u-a) (y+v-b) +
       G (x-u+c) (y-v+d) + G (x-u-c) (y-v-d))/4 - G x y := by
  unfold loss
  ring

def quartic (x y : ℝ) := (x^2+y^2)^2

/-- Even a nonnegative isotropic price with nonnegative telescoping losses
can fail the assumption of independence from the center. -/
theorem obstruction :
    quartic 0 0 = 0 ∧ Isotropic quartic ∧ (∀ x y, 0 ≤ quartic x y) ∧
    (∀ x y u v, 0 ≤ loss quartic x y u v) ∧
    loss quartic 0 0 1 0 = 1 ∧ loss quartic 1 0 1 0 = 7 ∧ ¬ CenterFree quartic := by
  refine ⟨by norm_num [quartic],?_,fun _ _ => sq_nonneg _,?_,by norm_num [loss,quartic],
    by norm_num [loss,quartic],?_⟩
  · intro x y u v h
    unfold quartic
    rw [h]
  · intro x y u v
    have e : loss quartic x y u v =
        (u^2+v^2)^2 + 2*(x^2+y^2)*(u^2+v^2) + 4*(x*u+y*v)^2 := by
      unfold loss quartic
      ring
    rw [e]
    positivity
  · intro h
    have e := h 1 0 1 0
    norm_num [quartic] at e

end Cost

