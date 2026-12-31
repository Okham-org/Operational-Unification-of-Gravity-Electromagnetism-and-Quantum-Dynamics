import OrderedProbe
import Ordinary389

/-! A local obstruction for torsion groups. Only divisibility of radical
elements of prime order (in the ambient group) is needed. There is no
finiteness assumption, nor a square-order or analytic comparison premise. -/
namespace LocalGrid
open ShaSide

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]
variable {p : ℕ}

def Torsion (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x = 0

def RadicalLift (B : G →+ G →+ V) : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ x : G, p • x = 0 →
    (∀ y : G, B x y = 0) → ∃ z, p • z = x

def Grid (G : Type*) [AddCommGroup G] (p : ℕ) : Prop :=
  ∃ x y : G, p • x = 0 ∧ p^2 • y = 0 ∧
    Function.Injective (fun w : Fin p × Fin p => w.1.val • x + w.2.val • y)

/-- Distinct coefficients below p are distinguishable on a nonzero
p-torsion point. The target need not be finite. -/
theorem coefficients (hp : p.Prime) {x : G} (px : p • x = 0) (nz : x ≠ 0) :
    Function.Injective (fun i : Fin p => i.val • x) := by
  have aux (i j : Fin p) (lt : i.val < j.val) (eq : i.val • x = j.val • x) : False := by
    have kill : (j.val-i.val) • x = 0 := by
      apply add_right_cancel (b := i.val • x)
      rw [← add_smul, Nat.sub_add_cancel lt.le, zero_add, eq]
    have cop : p.Coprime (j.val-i.val) := hp.coprime_iff_not_dvd.mpr fun dvd =>
      (Nat.le_of_dvd (by omega) dvd).not_gt (by omega)
    exact nz (coprime_zero cop x px kill)
  intro i j eq
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (aux i j h eq).elim
  · exact Fin.ext h
  · exact (aux j i h eq.symm).elim

/-- A homomorphism that kills one direction and separates the second
one supplies an injective grid. -/
theorem detected (hp : p.Prime) {x y : G} (px : p • x = 0) (nz : x ≠ 0)
    (py : p^2 • y = 0) (f : G →+ V) (fx : f x = 0)
    (fy : f y ≠ 0) (pf : p • f y = 0) : Grid G p := by
  refine ⟨x,y,px,py,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  change i.val • x + j.val • y = k.val • x + l.val • y at eq
  have h := congrArg f eq
  simp only [map_add, map_nsmul, fx, smul_zero, zero_add] at h
  have jl := coefficients hp pf fy (a₁ := j) (a₂ := l) h
  subst l
  exact Prod.ext (coefficients hp px nz (a₁ := i) (a₂ := k) (add_right_cancel eq)) rfl

theorem lifted (hp : p.Prime) {x y : G} (px : p • x = 0) (nz : x ≠ 0)
    (lift : p • y = x) : Grid G p := by
  have py : p^2 • y = 0 := by rw [pow_two, mul_smul, lift, px]
  let f : G →+ G := { toFun := fun z => p • z
                      map_zero' := smul_zero p
                      map_add' := fun a b => smul_add p a b }
  exact detected hp px nz py f px (show p • y ≠ 0 by rw [lift]; exact nz)
    (show p • (p • y) = 0 by rw [lift,px])

/-- Replace a pairing witness by one killed by p, unless a p² direction
was already present. Descend on an annihilator, not the group order. -/
theorem paired (hp : p.Prime) {x : G} (px : p • x = 0) (nz : x ≠ 0)
    (f : G →+ V) (fx : f x = 0) {y : G} (fy : f y ≠ 0) (pf : p • f y = 0)
    (n : ℕ) (pos : 0 < n) (ny : n • y = 0) : Grid G p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have dvd : p ∣ n := by
      by_contra bad
      exact fy (coprime_zero (hp.coprime_iff_not_dvd.mpr bad) _ pf
        (by rw [← map_nsmul, ny, map_zero]))
    obtain ⟨k,rfl⟩ := dvd
    rw [mul_smul] at ny
    have kp : 0 < k := Nat.pos_of_mul_pos_left pos
    by_cases zero : k • y = 0
    · exact ih k (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt kp) kp zero
    by_cases div : p ∣ k
    · obtain ⟨r,rfl⟩ := div
      exact lifted hp ny zero (y := r • y) (mul_smul p r y).symm
    · apply detected hp px nz (y := k • y) _ f fx
      · rw [map_nsmul]
        exact fun eq => fy (coprime_zero (hp.coprime_iff_not_dvd.mpr div) _ pf eq)
      · rw [← map_nsmul, ny, map_zero]
      · rw [pow_two, mul_smul, ny, smul_zero]

theorem grid_iff (hp : p.Prime) (tor : Torsion G)
    (B : G →+ G →+ V) (alt : ∀ x, B x x = 0) (lift : RadicalLift B) :
    Grid G p ↔ ¬ Clear G p := by
  constructor
  · rintro ⟨x,y,hx,_,inj⟩ clear
    let a : Fin p := ⟨0,hp.pos⟩
    let b : Fin p := ⟨1,hp.one_lt⟩
    have e : (a,a) = (b,a) := inj (by simp [clear x hx])
    have impossible : (0 : ℕ) = 1 := congrArg (fun w : Fin p × Fin p => w.1.val) e
    contradiction
  · intro bad
    unfold Clear at bad
    push Not at bad
    obtain ⟨x,px,nz⟩ := bad
    by_cases inRad : ∀ y, B x y = 0
    · obtain ⟨y,hy⟩ := lift p hp x px inRad
      exact lifted hp px nz hy
    push Not at inRad
    obtain ⟨y,fy⟩ := inRad
    obtain ⟨n,pos,ny⟩ := tor y
    have pf : p • B x y = 0 := by
      have e := congrArg (fun f : G →+ V => f y) (map_nsmul B p x)
      simpa [px] using e.symm
    exact paired hp px nz (B x) (alt x) fy pf n pos ny

def Killed (G : Type*) [AddCommGroup G] (p : ℕ) := {x : G // p^2 • x = 0}

theorem embeds (grid : Grid G p) : Nonempty ((Fin p × Fin p) ↪ Killed G p) := by
  obtain ⟨x,y,hx,hy,inj⟩ := grid
  have hx2 : p^2 • x = 0 := by rw [pow_two, mul_smul, hx, smul_zero]
  let f (w : Fin p × Fin p) : Killed G p := ⟨w.1.val • x + w.2.val • y, by
    rw [smul_add, smul_comm _ _ x, smul_comm _ _ y, hx2, hy, smul_zero, smul_zero, add_zero]⟩
  exact ⟨⟨f, fun _ _ e => inj (congrArg (fun z : Killed G p => z.val) e)⟩⟩

theorem at_least (grid : Grid G p) [Fintype (Killed G p)] :
    p^2 ≤ Fintype.card (Killed G p) := by
  obtain ⟨f⟩ := embeds grid
  simpa [pow_two] using Fintype.card_le_of_injective f f.injective

/-- Only external arithmetic information up to 103 is supplied here. -/
theorem local_criterion (tor : Torsion G)
    (B : G →+ G →+ V) (alt : ∀ x, B x x = 0) (lift : RadicalLift B)
    (two : Clear G 2)
    (sw : ∀ l : ℕ, l.Prime → l < 107 → l ≠ 2 → 389 % l ≠ 0 →
      ¬ (l : ℤ) ∣ Ordinary389.trace l → Clear G l) :
    (∀ x : G, x = 0) ↔ ∀ l : ℕ, l.Prime → 107 ≤ l → ¬ Grid G l := by
  constructor
  · intro all l hl _ grid
    exact (grid_iff hl tor B alt lift).mp grid fun x _ => all x
  · intro high x
    by_contra nz
    obtain ⟨l,hl,bad⟩ := prime_witness x nz (tor x)
    by_cases low : l < 107
    · by_cases eq : l = 2
      · exact bad (eq.symm ▸ two)
      obtain ⟨good,ord⟩ := Ordinary389.ordinary_below l hl low eq
      exact bad (sw l hl low eq good ord)
    exact high l hl (le_of_not_gt low) ((grid_iff hl tor B alt lift).mpr bad)

end LocalGrid
