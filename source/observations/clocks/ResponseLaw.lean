import ContactRates

/- No metric or dimension. Z is the response expressed at the reference
clock, Z = N Q. The two gains are independent hypotheses on changes of Z.
They are NOT consequences of having a contact or of the three axioms. -/
noncomputable section
namespace ResponseLaw
open WorkRates Set Filter Topology Real

def expected (a b x p : ℝ) := a*x + (a+b)*p

theorem product {x p N : ℝ → ℝ} {t dx dp dn : ℝ}
    (hx : HasDerivAt x dx t) (hp : HasDerivAt p dp t) (hn : HasDerivAt N dn t)
    (balance : N t*dp + (x t+p t)*dn = 0) (a b : ℝ) :
    HasDerivAt (fun u => N u * expected a b (x u) (p u))
      (a*N t*dx - b*x t*dn) t := by
  apply (hn.fun_mul ((hx.const_mul a).fun_add (hp.const_mul (a+b)))).congr_deriv
  linear_combination (a+b)*balance

/-- Under calibrated thermal contacts the pressure term is carried by
the exchange, even when p is not proportional to density. -/
theorem contact_product {x p N U σ : ℝ → ℝ} {t dx dp dn e A β : ℝ}
    (hu : HasDerivAt U β e) (hb : 0 < β) (ha : 0 < A)
    (contacts : ∀ᶠ u in 𝓝 t, Contact U σ e A (x u) (p u) (N u))
    (hx : HasDerivAt x dx t) (hp : HasDerivAt p dp t) (hn : HasDerivAt N dn t)
    (a b : ℝ) : HasDerivAt (fun u => N u * expected a b (x u) (p u))
      (a*N t*dx - b*x t*dn) t := by
  have he := contacts.self_of_nhds
  have eq := (hn.log he.positive.ne').unique (log_balance hu hb ha hx hp contacts)
  rw [div_eq_div_iff he.positive.ne' he.enthalpy.ne'] at eq
  apply product hx hp hn _ a b
  linarith

variable {x p N Z : ℝ → ℝ} {l r : ℝ}

/-- Records connected by a differentiable path of exchanges, with no
assumption that a reference response has any geometrical meaning. -/
structure Path (x p N : ℝ → ℝ) (l r : ℝ) : Prop where
  order : l ≤ r
  regular : ∀ t ∈ Icc l r, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ p t ∧
    DifferentiableAt ℝ N t ∧ 0 < N t
  equilibrium : ∀ t ∈ Icc l r, N t*deriv p t + (x t+p t)*deriv N t = 0

def Reads (x N Z : ℝ → ℝ) (a b l r : ℝ) : Prop :=
  ∀ t ∈ Icc l r, HasDerivAt Z (a*N t*deriv x t - b*x t*deriv N t) t

theorem any_gains (h : Path x p N l r) (a b c : ℝ) :
    Reads x N (fun t => N t * expected a b (x t) (p t) + c) a b l r := by
  intro t ht
  obtain ⟨hx,hp,hn,_⟩ := h.regular t ht
  exact (product hx.hasDerivAt hp.hasDerivAt hn.hasDerivAt
    (h.equilibrium t ht) a b).add_const c

theorem conserved {a b : ℝ} (h : Path x p N l r) (s : Reads x N Z a b l r)
    {t : ℝ} (ht : t ∈ Icc l r) :
    Z t - N t * expected a b (x t) (p t) = Z l - N l * expected a b (x l) (p l) := by
  have zero : ∀ u ∈ Icc l r, HasDerivAt
      (fun z => Z z - N z * expected a b (x z) (p z)) 0 u := by
    intro u hu
    obtain ⟨hx,hp,hn,_⟩ := h.regular u hu
    have d := (s u hu).fun_sub (product hx.hasDerivAt hp.hasDerivAt hn.hasDerivAt
      (h.equilibrium u hu) a b)
    rwa [sub_self] at d
  exact constant_of_has_deriv_right_zero
    (fun z hz => (zero z hz).continuousAt.continuousWithinAt)
    (fun z hz => (zero z (Ico_subset_Icc_self hz)).hasDerivWithinAt) t ht

theorem anchored {a b : ℝ} (h : Path x p N l r) (s : Reads x N Z a b l r)
    (anchor : Z l = N l * expected a b (x l) (p l)) {t : ℝ} (ht : t ∈ Icc l r) :
    Z t / N t = expected a b (x t) (p t) := by
  have d := conserved h s ht
  rw [anchor,sub_self] at d
  rw [sub_eq_zero.mp d,mul_div_cancel_left₀ _ (h.regular t ht).2.2.2.ne']

theorem trace_choice (h : Path x p N l r) (s : Reads x N Z (1/2) 1 l r)
    (anchor : Z l = N l * ((x l+3*p l)/2)) {t : ℝ} (ht : t ∈ Icc l r) :
    Z t / N t = (x t + 3*p t)/2 := by
  have eq (u : ℝ) : expected (1/2) 1 (x u) (p u) = (x u+3*p u)/2 := by
    unfold expected
    ring
  rw [← eq,anchored h s (by rw [eq,anchor]) ht]

/-- At fixed w all pairs on one affine line are indistinguishable. -/
theorem one_fluid (a b w d u : ℝ) :
    expected (a+w*d) (b-(1+w)*d) u (w*u) = expected a b u (w*u) := by
  unfold expected
  ring

/-- Two anchored states of distinct pressure fractions determine the gains.
This requires one instrument response shared by the two states. -/
theorem two_fluids {a b c d x₁ x₂ p₁ p₂ : ℝ}
    (det : x₁*p₂-x₂*p₁ ≠ 0)
    (h₁ : expected a b x₁ p₁ = expected c d x₁ p₁)
    (h₂ : expected a b x₂ p₂ = expected c d x₂ p₂) :
    a = c ∧ b = d := by
  unfold expected at *
  have e : a = c := by
    apply mul_right_cancel₀ det
    linear_combination p₂*h₁ - p₁*h₂
  refine ⟨e,?_⟩
  apply mul_right_cancel₀ det
  linear_combination (x₁+p₁)*h₂ - (x₂+p₂)*h₁

#print axioms product
#print axioms contact_product
#print axioms any_gains
#print axioms conserved
#print axioms anchored
#print axioms trace_choice
#print axioms one_fluid
#print axioms two_fluids
end ResponseLaw
