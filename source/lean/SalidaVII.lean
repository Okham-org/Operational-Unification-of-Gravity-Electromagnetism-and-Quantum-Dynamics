import AngulosVII

/-!
En el registro de dirección se pregunta por todos los avances del ángulo polar
t = 2γ. Los incrementos de fase relativa se obtienen aparte por un giro vertical.
-/
noncomputable section
namespace SalidaVII
open Real AngulosVII

def mezcla (c s : ℝ) (p v : Punto) : Punto :=
  (c*p.1+s*v.1,c*p.2.1+s*v.2.1,c*p.2.2+s*v.2.2)

def autonomo (u : ℝ) : Prop :=
  ∃ f : Punto → Punto, ∀ d t : ℝ, f (P d t) = P d (t+u)

theorem avance (d t u : ℝ) :
    P d (t+u) = mezcla (cos u) (sin u) (P d t) (V d t) := by
  simp only [mezcla,P,V,cos_add,sin_add,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem tangente (d t : ℝ) :
    P d (t+π/2) = V d t ∧ esfera (V d t) ∧
    (P d t).1*(V d t).1+(P d t).2.1*(V d t).2.1+(P d t).2.2*(V d t).2.2 = 0 := by
  have h : P d (t+π/2) = V d t := by simp [avance,mezcla]
  refine ⟨h,h ▸ esfera_P d (t+π/2),?_⟩
  simp only [P,V]
  linear_combination sin t * cos t * cos_sq_add_sin_sq d

theorem avance_V (d t u : ℝ) :
    V d (t+u) = mezcla (-sin u) (cos u) (P d t) (V d t) := by
  simp only [mezcla,P,V,cos_add,sin_add,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem dos_salidas :
    P 0 0 = P (π/2) 0 ∧ P 0 (π/2) = ex ∧ P (π/2) (π/2) = ey ∧ ex ≠ ey := by
  simp [P,ex,ey]

theorem cierre (u : ℝ) : autonomo u ↔ sin u = 0 := by
  constructor
  · rintro ⟨f,h⟩
    have e := (h 0 0).symm.trans ((congrArg f dos_salidas.1).trans (h (π/2) 0))
    simpa [P] using congrArg Prod.fst e
  · intro h
    refine ⟨fun p => mezcla (cos u) 0 p (0,0,0),?_⟩
    intro d t
    simp [avance,h,mezcla]

theorem antipoda (d t : ℝ) : P d (t+π) = -P d t := by
  rw [avance,cos_pi,sin_pi]
  simp [mezcla]
  rfl

/-- Dos estados dan todas las mismas respuestas exactamente cuando coinciden
posición y tangente. Es una minimalidad por distinción, no por número de reales. -/
theorem minimo (d t e s : ℝ) :
    (∀ u : ℝ, P d (t+u) = P e (s+u)) ↔ P d t = P e s ∧ V d t = V e s := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa only [(tangente d t).1,(tangente e s).1] using h (π/2)⟩
  · rintro ⟨h,k⟩ u
    rw [avance,avance,h,k]

theorem dos_muestras (d t e s u : ℝ) (hu : sin u ≠ 0) :
    (P d t = P e s ∧ P d (t+u) = P e (s+u)) ↔
      ∀ v : ℝ, P d (t+v) = P e (s+v) := by
  constructor
  · rintro ⟨h,h'⟩
    rw [avance,avance,h] at h'
    simp only [mezcla,Prod.mk.injEq] at h'
    exact (minimo d t e s).mpr ⟨h,Prod.ext
      (mul_left_cancel₀ hu (add_left_cancel h'.1))
      (Prod.ext (mul_left_cancel₀ hu (add_left_cancel h'.2.1))
        (mul_left_cancel₀ hu (add_left_cancel h'.2.2)))⟩
  · intro h
    exact ⟨((minimo d t e s).mp h).1,h u⟩

end SalidaVII
end
