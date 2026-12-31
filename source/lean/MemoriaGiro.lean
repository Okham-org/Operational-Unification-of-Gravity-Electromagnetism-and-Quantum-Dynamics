import Ejes

/-! A single bit in addition to the three fixed-frame readings recovers the
alternative rotation for any finite control word. It can be updated from
the controls. It is not inferred from the three final readings alone. -/
namespace MemoriaGiro
noncomputable section
open Ejes Ejes.Paso Ejemplos Matrix

/-- Two boolean digits of quarter-turns, high digit first. -/
def avanzar : Paso → Bool × Bool → Bool × Bool
  | a, (h,q) => (!h,q)
  | b, (h,q) => (h != q,!q)

def contador : List Paso → Bool × Bool
  | [] => (false,false)
  | p :: w => avanzar p (contador w)

def faseQ : Bool × Bool → Circle
  | (false,false) => 1
  | (false,true) => i
  | (true,false) => -1
  | (true,true) => -i

theorem suma (p : Paso) (s : Bool × Bool) :
    faseQ (avanzar p s) = faseQ s * faseQ (avanzar p (false,false)) := by
  rcases s with ⟨h,q⟩
  have ii : i * i = -1 := by
    apply Circle.ext
    change Complex.I * Complex.I = -1
    simp
  cases h <;> cases q <;> cases p <;>
    simp [avanzar,faseQ,ii]

theorem matriz (p : Paso) :
    alternativa p = Config.giro (faseQ (avanzar p (false,false))) := by
  cases p with
  | b => rfl
  | a =>
    apply Subtype.ext
    ext x y
    fin_cases x <;> fin_cases y <;> norm_num [alternativa,A₃,Config.giro,faseQ,avanzar]

theorem giro (w : List Paso) :
    ejecutar alternativa w = Config.giro (faseQ (contador w)) := by
  induction w with
  | nil =>
    apply Subtype.ext
    ext x y
    fin_cases x <;> fin_cases y <;> norm_num [ejecutar,contador,faseQ,Config.giro]
  | cons p w ih => rw [ejecutar,ih,matriz,← Config.giro_mul,contador,suma p (contador w)]

/-- The diagonal A₂ keeps the zero column index in the first row.
B₂ interchanges the two columns. -/
theorem paridad (w : List Paso) :
    ((contador w).2 = false ∧ (ejecutar dos w).val 0 0 ≠ 0 ∧ (ejecutar dos w).val 0 1 = 0) ∨
    ((contador w).2 = true ∧ (ejecutar dos w).val 0 0 = 0 ∧ (ejecutar dos w).val 0 1 ≠ 0) := by
  induction w with
  | nil => simp [contador,ejecutar]
  | cons p w ih =>
    cases p <;> rcases ih with ⟨h,hh,h'⟩|⟨h,hh,h'⟩ <;>
      simp only [ejecutar,Submonoid.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] <;>
      simp [dos,A₂,B₂,contador,avanzar,h,hh,h']

theorem bit_suficiente (u v : List Paso) (h : lectura u = lectura v)
    (bit : (contador u).1 = (contador v).1) :
    cuarto alternativa u = cuarto alternativa v := by
  have two : ejecutar dos u = ejecutar dos v :=
    congrArg (fun x : Circle × SU2 × SU3 => x.2.1) h
  have low : (contador u).2 = (contador v).2 := by
    have hu := paridad u
    rw [two] at hu
    rcases hu with ⟨hm,hc,_⟩|⟨hm,hc,_⟩ <;>
      rcases paridad v with ⟨hn,hd,_⟩|⟨hn,hd,_⟩ <;> first | exact hm.trans hn.symm | contradiction
  unfold cuarto
  rw [giro,giro,Prod.ext bit low]

theorem minimo (S : Type) (m : List Paso → S)
    (pred : ∀ u v, lectura u = lectura v → m u = m v →
      cuarto alternativa u = cuarto alternativa v) : Nontrivial S := by
  refine ⟨m [b,a,b], m [a], fun eq => ?_⟩
  exact contraste.2.2 ((pred _ _ coincidencia eq).symm.trans contraste.2.1)

theorem concatenar {M : Type*} [Monoid M] (f : Paso → M) (u v : List Paso) :
    ejecutar f (u ++ v) = ejecutar f v * ejecutar f u := by
  induction u with
  | nil => simp [ejecutar]
  | cons p u ih => simp only [List.cons_append,ejecutar,ih,mul_assoc]

theorem registro_compuesto (u v : List Paso) :
    lectura (u ++ v) = lectura v * lectura u := by
  simp [lectura,concatenar]

theorem cuatro_a : lectura [a,a,a,a] = 1 := by
  have two : A₂ * A₂ * A₂ * A₂ = 1 := by
    apply Subtype.ext
    ext x y
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases x <;> fin_cases y <;> norm_num [A₂]
  have three : A₃ ℂ * A₃ ℂ = 1 := by
    apply Subtype.ext
    ext x y
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases x <;> fin_cases y <;> norm_num [A₃]
  have ii : i*i = -1 := by
    apply Circle.ext
    change Complex.I * Complex.I = -1
    simp
  simp only [lectura,ejecutar, fase, dos, tres,one_mul,three,two]
  rw [mul_assoc i i i, ← mul_assoc, ii, neg_one_mul, neg_mul, ii, neg_neg]
  rfl

theorem ambiguedad_universal (w : List Paso) :
    ∃ v, lectura v = lectura w ∧ cuarto alternativa v ≠ cuarto alternativa w := by
  let t := [b,a,b] ++ [a,a,a]
  have l : lectura t = 1 := by
    unfold t
    rw [registro_compuesto,coincidencia,← registro_compuesto]
    exact cuatro_a
  have n : ejecutar alternativa t ≠ 1 := by
    intro e
    have hu : ejecutar alternativa [a,a,a,a] = 1 := by
      rw [giro]
      change Config.giro 1 = 1
      exact (giro []).symm
    rw [show [a,a,a,a] = [a] ++ [a,a,a] from rfl, concatenar] at hu
    unfold t at e
    rw [concatenar] at e
    have g := mul_left_cancel (e.trans hu.symm)
    exact contraste.2.2 (by unfold cuarto; rw [← g]; exact contraste.2.1)
  exact ⟨t++w, by rw [registro_compuesto,l,mul_one], fun eq =>
    n (by have a := incluir_inyectiva eq
          rw [concatenar] at a
          exact mul_left_cancel (a.trans (mul_one _).symm))⟩

end
end MemoriaGiro
