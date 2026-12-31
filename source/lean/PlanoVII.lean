import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
Dos círculos no admiten una lectura plana continua e inyectiva.
Se usa una raíz cuadrada de las secantes en el espacio de parámetros real.
Las medias vueltas fuerzan signos incompatibles al recorrer las dos
direcciones y la diagonal. No se presupone diferenciabilidad.
-/
noncomputable section
namespace PlanoVII
open Real Set
abbrev Toro := Circle × Circle
abbrev Par := ℝ × ℝ

/-- La elección de signo es global sobre una base conexa. -/
theorem signo {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x, g x ≠ 0) (hh : ∀ x, f x ^ 2 = g x ^ 2) :
    (∀ x, f x = g x) ∨ (∀ x, f x = -g x) := by
  have h := isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_univ (X := X)) {x | f x = g x} {x | f x = -g x}
    (isClosed_eq hf hg) (isClosed_eq hf hg.neg)
    (fun x _ => sq_eq_sq_iff_eq_or_eq_neg.mp (hh x))
  have hd : (univ : Set X) ∩ ({x | f x = g x} ∩ {x | f x = -g x}) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨_, hx, hy⟩
    change f x = g x at hx
    change f x = -g x at hy
    exact hn x (by linear_combination (hy - hx) / 2)
  exact (h hd).imp (fun e x => e (mem_univ x)) (fun e x => e (mem_univ x))

theorem media_vuelta (f : Par → ℂ) (hf : Continuous f) (hn : ∀ x, f x ≠ 0)
    (a : Par) (hh : ∀ x, (f (x+a))^2 = -(f x)^2) :
    ∀ x, f (x+(a+a)) = -f x := by
  have hs : ∀ x, f (x+a)^2 = (Complex.I*f x)^2 := by
    intro x
    rw [hh, mul_pow, Complex.I_sq, neg_one_mul]
  have k := signo (f := fun x => f (x+a)) (g := fun x => Complex.I*f x)
    (hf.comp (continuous_id.add continuous_const)) (continuous_const.mul hf)
    (fun x => mul_ne_zero Complex.I_ne_zero (hn x)) hs
  intro x
  rw [← add_assoc]
  rcases k with k|k <;> rw [k (x+a), k x] <;> linear_combination f x * Complex.I_sq

def fases (p : Par) : Toro := (Circle.exp p.1, Circle.exp p.2)
def a : Par := (π, 0)
def b : Par := (0, π)
def via (t : ℝ) : Par := (π * min 1 (2-t), π * min 1 t)

theorem continua : Continuous fases := by
  exact (Circle.exp.continuous.comp continuous_fst).prodMk
    (Circle.exp.continuous.comp continuous_snd)

theorem suma (x y : Par) : fases (x+y) = fases x * fases y := by
  simp [fases, Circle.exp_add]

theorem evita (t : ℝ) : fases (via t) ≠ 1 := by
  intro h
  rcases le_total t 1 with ht|ht
  · have eq := congrArg Prod.fst h
    change Circle.exp (π * min 1 (2-t)) = 1 at eq
    rw [min_eq_left (by linarith),mul_one] at eq
    exact Circle.exp_pi_ne_one eq
  · have eq := congrArg Prod.snd h
    change Circle.exp (π * min 1 t) = 1 at eq
    rw [min_eq_left ht,mul_one] at eq
    exact Circle.exp_pi_ne_one eq

theorem doble : fases (a+a) = 1 ∧ fases (b+b) = 1 := by
  have h : Circle.exp (π+π) = 1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I]
    norm_num
  simp [a,b,fases,h]

theorem raiz {g : Par × ℝ → ℂ} (hg : Continuous g) (hn : ∀ x, g x ≠ 0) :
    ∃ f : Par × ℝ → ℂ, Continuous f ∧ (∀ x, f x ^ 2 = g x) ∧ ∀ x, f x ≠ 0 := by
  have hc : IsSimplyConnected (univ : Set (Par × ℝ)) := by
    let inst : ContractibleSpace (univ : Set (Par × ℝ)) :=
      (convex_univ (𝕜 := ℝ)).contractibleSpace univ_nonempty
    exact (inferInstance : SimplyConnectedSpace (univ : Set (Par × ℝ)))
  obtain ⟨f, hf, he⟩ := Complex.exists_continuousOn_pow_eq hc isOpen_univ
    hg.continuousOn (by rintro ⟨x, _, hx⟩; exact hn x hx) (n := 2) (by decide)
  refine ⟨f,continuousOn_univ.mp hf,he,?_⟩
  intro x hx
  exact hn x (by rw [← he, hx]; norm_num)

/-- Un signo adquirido al completar una vuelta persiste al cambiar de secante. -/
theorem vuelta (g : Par × ℝ → ℂ) (hg : Continuous g) (hn : ∀ x, g x ≠ 0)
    (u : Par) (t : ℝ)
    (h : ∀ x, g (x+u,t)^2 = -g (x,t)^2)
    (hp : ∀ x : Par × ℝ, g (x.1+(u+u),x.2)^2 = g x ^ 2) :
    ∀ x s, g (x+(u+u),s) = -g (x,s) := by
  have hm := media_vuelta (fun x => g (x,t))
    (hg.comp (continuous_id.prodMk continuous_const)) (fun x => hn _) u h
  have hs := signo (f := fun x : Par × ℝ => g (x.1+(u+u),x.2))
    (hg.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)) hg hn hp
  rcases hs with e|e
  · have hh : g (0+(u+u),t) = g (0,t) := e (0,t)
    exact False.elim (hn (0,t) (by linear_combination (hm 0 - hh) / 2))
  · exact fun x s => e (x,s)

/-- Imposibilidad de una lectura plana continua que separe todo el toro. -/
theorem imposible (F : Toro → ℂ) (hF : Continuous F) : ¬ Function.Injective F := by
  intro hi
  let d : Par × ℝ → ℂ := fun p => F (fases (p.1 + via p.2)) - F (fases p.1)
  have hc : Continuous via := by unfold via; fun_prop
  have hd : Continuous d :=
    (hF.comp (continua.comp (continuous_fst.add (hc.comp continuous_snd)))).sub
      (hF.comp (continua.comp continuous_fst))
  have hn : ∀ p, d p ≠ 0 := by
    intro p he
    have hh := hi (sub_eq_zero.mp he)
    rw [suma] at hh
    exact evita p.2 (mul_left_cancel (hh.trans (mul_one _).symm))
  obtain ⟨g,hg,he,hne⟩ := raiz hd hn
  have punto (u : Par) (t : ℝ) (hv : via t = u) (hu : fases (u+u) = 1) :
      ∀ x s, g (x+(u+u),s) = -g (x,s) := by
    apply vuelta g hg hne u t
    · intro x
      simp only [he, d, hv, add_assoc, suma x (u+u), hu, mul_one, neg_sub]
    · intro x
      simp only [he, d, add_right_comm x.1 (u+u), suma _ (u+u), hu, mul_one]
  have ha := punto a 0 (by norm_num [via,a]) doble.1
  have hb := punto b 2 (by norm_num [via,b]) doble.2
  have hab := punto (a+b) 1 (by norm_num [via,a,b])
    (by rw [add_add_add_comm, suma, doble.1, doble.2, one_mul])
  have e := hab 0 0
  rw [add_add_add_comm a b, ← add_assoc, hb, ha, neg_neg] at e
  exact hne (0,0) (by linear_combination e / 2)

theorem dos_reales {f g : Toro → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ¬ Function.Injective (fun p => (f p,g p)) := by
  intro hi
  apply imposible (fun p => (f p : ℂ) + (g p : ℂ)*Complex.I) (by fun_prop)
  intro x y he
  apply hi
  apply Prod.ext
  · simpa using congrArg Complex.re he
  · simpa using congrArg Complex.im he

end PlanoVII
end
