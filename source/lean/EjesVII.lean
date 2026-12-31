import OrdenVII

/-!
Orden de dos giros espaciales con ejes x y z fijos. Cada par (c,s)
representa el coseno y el seno de un ángulo. Se estudian todos los
puntos de la esfera, no solo el resultado de una preparación elegida.
-/
noncomputable section
namespace EjesVII

abbrev Punto := ℝ × ℝ × ℝ
def esfera (p : Punto) : Prop := p.1^2+p.2.1^2+p.2.2^2 = 1

def Rx (c s : ℝ) (p : Punto) : Punto :=
  (p.1, c*p.2.1 - s*p.2.2, s*p.2.1 + c*p.2.2)

def Rz (d t : ℝ) (p : Punto) : Punto :=
  (d*p.1 - t*p.2.1, t*p.1 + d*p.2.1, p.2.2)

theorem giro_x {c s : ℝ} (h : c^2+s^2 = 1) (p : Punto) (hp : esfera p) :
    esfera (Rx c s p) := by
  simp only [esfera, Rx] at hp ⊢
  linear_combination hp + (p.2.1^2+p.2.2^2)*h

theorem giro_z {d t : ℝ} (h : d^2+t^2 = 1) (p : Punto) (hp : esfera p) :
    esfera (Rz d t p) := by
  simp only [esfera, Rz] at hp ⊢
  linear_combination hp + (p.1^2+p.2.1^2)*h

/-- Para ejes perpendiculares, las únicas posibilidades conmutativas son
una identidad o dos medias vueltas. Se comprueba sobre la esfera entera. -/
theorem criterio {c s d t : ℝ} (h : c^2+s^2 = 1) (k : d^2+t^2 = 1) :
    (∀ p, esfera p → Rx c s (Rz d t p) = Rz d t (Rx c s p)) ↔
      (c=1 ∧ s=0) ∨ (d=1 ∧ t=0) ∨ (c= -1 ∧ s=0 ∧ d= -1 ∧ t=0) := by
  constructor
  · intro l
    have e := l (1,0,0) (by norm_num [esfera])
    have f := l (0,0,1) (by norm_num [esfera])
    simp [Rx,Rz] at e f
    by_cases ht : t = 0
    · by_cases hs : s = 0
      · have hc : c = 1 ∨ c = -1 := by
          apply or_iff_not_imp_left.mpr
          intro hne
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (c-1)*(c- -1) = 0 by
            rw [hs] at h; nlinarith)).resolve_left (sub_ne_zero.mpr hne))
        have hd : d = 1 ∨ d = -1 := by
          apply or_iff_not_imp_left.mpr
          intro hne
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (d-1)*(d- -1) = 0 by
            rw [ht] at k; nlinarith)).resolve_left (sub_ne_zero.mpr hne))
        rcases hc with h₁|h₁ <;> rcases hd with h₂|h₂ <;> simp [h₁,h₂,hs,ht]
      · right; left
        refine ⟨?_,ht⟩
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (d-1)*s = 0 by linarith)).resolve_right hs
    · left
      have hc : c = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (show (c-1)*t = 0 by linarith)).resolve_right ht)
      exact ⟨hc,by rw [hc] at h; nlinarith⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) p _
    all_goals simp [Rx,Rz]

/-- Ensayo con el mismo punto inicial ecuatorial. X y Z coinciden al final
y solo Y distingue las dos secuencias. No entran fases de la serie en
la elección de estos ejes ni de estos ángulos. -/
theorem ensayo :
    Rz 0 1 (Rx (-1) 0 (1,0,0)) = (0,1,0) ∧
    Rx (-1) 0 (Rz 0 1 (1,0,0)) = (0,-1,0) := by
  norm_num [Rx,Rz]

theorem imposible :
    ¬ ∃ T : ℕ → Punto → Punto, OrdenVII.producto T ∧
      T 2 = Rx (-1) 0 ∧ T 3 = Rz 0 1 := by
  rintro ⟨T,h,h₂,h₃⟩
  have he := OrdenVII.conmutan h (m:=2) (n:=3) (by decide) (by decide) (1,0,0)
  rw [h₂,h₃,ensayo.2,ensayo.1] at he
  norm_num at he

/-- Al transportar el eje con el primer giro, la segunda operación es
otra. La igualdad resultante es conjugación y no implica conmutación. -/
theorem eje_transportado {G : Type*} [Group G] (a b : G) :
    (a*b*a⁻¹)*a = a*b := by rw [mul_assoc, inv_mul_cancel, mul_one]

end EjesVII
end
