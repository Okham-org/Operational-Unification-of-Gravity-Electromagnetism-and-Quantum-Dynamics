import SalidaVII

/-!
Modelo B. Giros activos en un marco de laboratorio fijo.
Se prueba el alcance sobre direcciones y se compara con el avance angular.
-/
noncomputable section
namespace PlanosVII
open Real AngulosVII SalidaVII

def X (u : ℝ) (p : Punto) : Punto :=
  (p.1, cos u*p.2.1 - sin u*p.2.2, sin u*p.2.1 + cos u*p.2.2)
def Y (u : ℝ) (p : Punto) : Punto :=
  (cos u*p.1 + sin u*p.2.2, p.2.1, -sin u*p.1 + cos u*p.2.2)
def Z (u : ℝ) (p : Punto) : Punto :=
  (cos u*p.1 - sin u*p.2.1, sin u*p.1 + cos u*p.2.1, p.2.2)

inductive Generada : (Punto → Punto) → Prop where
  | ejeX (u : ℝ) : Generada (X u)
  | ejeY (u : ℝ) : Generada (Y u)
  | ejeZ (u : ℝ) : Generada (Z u)
  | comp {f g} : Generada f → Generada g → Generada (f ∘ g)

theorem conserva {f : Punto → Punto} (h : Generada f) (p : Punto) (hp : esfera p) :
    esfera (f p) := by
  induction h generalizing p with
  | ejeX u =>
    unfold esfera at *
    simp only [X]
    linear_combination hp + (p.2.1^2+p.2.2^2)*cos_sq_add_sin_sq u
  | ejeY u =>
    unfold esfera at *
    simp only [Y]
    linear_combination hp + (p.1^2+p.2.2^2)*cos_sq_add_sin_sq u
  | ejeZ u =>
    unfold esfera at *
    simp only [Z]
    linear_combination hp + (p.1^2+p.2.1^2)*cos_sq_add_sin_sq u
  | comp _ _ hf hg => exact hf _ (hg p hp)

theorem puente (a b g : ℝ) : A a b g = Z (a-b) (Y (2*g) norte) := by
  simp [A,Z,Y,norte,P,mul_comm]

theorem alcanza_B (p : Punto) (h : esfera p) : ∃ f, Generada f ∧ f norte = p := by
  obtain ⟨d,g,_,_,hp⟩ := alcanza p h
  exact ⟨Z (d-0) ∘ Y (2*g), .comp (.ejeZ _) (.ejeY _), (puente d 0 g).symm.trans hp⟩

theorem azimut (d t u : ℝ) : Z u (P d t) = P (d+u) t := by
  simp only [P,Z,cos_add,sin_add,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

def meridiano (d u : ℝ) := Z d ∘ Y u ∘ Z (-d)

theorem eje_elegido (d t u : ℝ) :
    Generada (meridiano d u) ∧ meridiano d u (P d t) = P d (t+u) := by
  refine ⟨.comp (.ejeZ _) (.comp (.ejeY _) (.ejeZ _)),?_⟩
  simp only [meridiano,Function.comp_apply,azimut,add_neg_cancel]
  simp [P,Z,Y,cos_add,sin_add]
  constructor
  · ring
  · constructor <;> ring

theorem orden :
    (Z (π/2) ∘ Y (π/2)) norte = ey ∧ (Y (π/2) ∘ Z (π/2)) norte = ex ∧ ey ≠ ex := by
  simp [Z,Y,norte,ey,ex]

/-- El volumen orientado descarta la antípoda como giro generado. -/
def vol (p q r : Punto) : ℝ :=
  p.1*(q.2.1*r.2.2-q.2.2*r.2.1) - p.2.1*(q.1*r.2.2-q.2.2*r.1) +
    p.2.2*(q.1*r.2.1-q.2.1*r.1)

theorem orientacion {f : Punto → Punto} (h : Generada f) (p q r : Punto) :
    vol (f p) (f q) (f r) = vol p q r := by
  induction h generalizing p q r with
  | ejeX u =>
    simp only [X,vol]
    have k := congrArg (fun x : ℝ => vol p q r * x) (cos_sq_add_sin_sq u)
    simp only [vol] at k
    linear_combination k
  | ejeY u =>
    simp only [Y,vol]
    have k := congrArg (fun x : ℝ => vol p q r * x) (cos_sq_add_sin_sq u)
    simp only [vol] at k
    linear_combination k
  | ejeZ u =>
    simp only [Z,vol]
    have k := congrArg (fun x : ℝ => vol p q r * x) (cos_sq_add_sin_sq u)
    simp only [vol] at k
    linear_combination k
  | comp _ _ hf hg => exact (hf _ _ _).trans (hg p q r)

theorem eje_fijo (u : ℝ) :
    (∃ f, Generada f ∧ ∀ d t : ℝ, f (P d t) = P d (t+u)) ↔ cos u = 1 := by
  constructor
  · rintro ⟨f,hf,he⟩
    have hs := (cierre u).mp ⟨f,he⟩
    have base := orientacion hf (P 0 (π/2)) (P (π/2) (π/2)) (P 0 0)
    rw [he,he,he, avance, avance (π/2) (π/2), avance 0 0] at base
    simp [hs,mezcla,P,vol] at base
    have sq := cos_sq_add_sin_sq u
    rw [hs] at sq
    nlinarith [congrArg (fun a : ℝ => a * cos u) sq]
  · intro hc
    have hs : sin u = 0 := by nlinarith [cos_sq_add_sin_sq u]
    refine ⟨Z 0,.ejeZ _,?_⟩
    intro d t
    rw [azimut, add_zero, avance,hc,hs]
    simp [mezcla]

end PlanosVII
end
