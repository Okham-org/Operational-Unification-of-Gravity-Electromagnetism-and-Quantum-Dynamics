import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Scalar observations of like dimension, with one reference configuration b.
A separate reference per channel removes all relative amplitudes.
A shared reference removes just one scale. No dynamics or interaction
law is assumed here. Ratios are signed, so a restriction to positive
unit changes requires fixing the orientation of the common anchor.
-/
namespace Escalas
noncomputable section

variable {I X : Type*}

def Valid (b : X) (F : I → X → ℝ) : Prop := ∀ i, F i b ≠ 0

def profile (b : X) (F : I → X → ℝ) (i : I) (x : X) := F i x / F i b

def joint (b : X) (a : I) (F : I → X → ℝ) (i : I) (x : X) := F i x / F a b

def ratio (b : X) (F : I → X → ℝ) (i j : I) := F i b / F j b

theorem separate_iff {b : X} {F G : I → X → ℝ}
    (hf : Valid b F) (hg : Valid b G) :
    profile b F = profile b G ↔
      ∃ c : I → ℝ, (∀ i, c i ≠ 0) ∧ ∀ i x, G i x = c i * F i x := by
  constructor
  · intro h
    refine ⟨fun i => G i b / F i b, fun i => div_ne_zero (hg i) (hf i), ?_⟩
    intro i x
    have e := (div_eq_div_iff (hf i) (hg i)).mp (congrFun (congrFun h i) x)
    rw [div_mul_eq_mul_div, eq_div_iff (hf i), mul_comm (G i b)]
    exact e.symm
  · rintro ⟨c,hc,h⟩
    funext i x
    unfold profile
    rw [h i x, h i b, mul_div_mul_left _ _ (hc i)]

theorem joint_iff {b : X} {a : I} {F G : I → X → ℝ}
    (hf : F a b ≠ 0) (hg : G a b ≠ 0) :
    joint b a F = joint b a G ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ i x, G i x = c * F i x := by
  constructor
  · intro h
    refine ⟨G a b / F a b, div_ne_zero hg hf, ?_⟩
    intro i x
    have e := (div_eq_div_iff hf hg).mp (congrFun (congrFun h i) x)
    rw [div_mul_eq_mul_div, eq_div_iff hf, mul_comm (G a b)]
    exact e.symm
  · rintro ⟨c,hc,h⟩
    funext i x
    unfold joint
    rw [h i x, h a b, mul_div_mul_left _ _ hc]

theorem joint_positive {b : X} {a : I} {F G : I → X → ℝ}
    (hf : 0 < F a b) (hg : 0 < G a b) :
    joint b a F = joint b a G ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i x, G i x = c * F i x := by
  rw [joint_iff hf.ne' hg.ne']
  constructor
  · rintro ⟨c,_,h⟩
    rw [h a b] at hg
    exact ⟨c,pos_of_mul_pos_left hg hf.le,h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc.ne',h⟩

theorem recover {b : X} {F : I → X → ℝ} (hf : Valid b F) (a i : I) (x : X) :
    joint b a F i x = ratio b F i a * profile b F i x := by
  unfold joint ratio profile
  field_simp [hf i,hf a]

theorem three_suffice {b : X} {F G : Fin 4 → X → ℝ}
    (hf : Valid b F) (hg : Valid b G) :
    joint b 0 F = joint b 0 G ↔
      profile b F = profile b G ∧
      ∀ j : Fin 3, ratio b F j.succ 0 = ratio b G j.succ 0 := by
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := (joint_iff (hf 0) (hg 0)).mp h
    exact ⟨(separate_iff hf hg).mpr ⟨fun _ => c, fun _ => hc, he⟩,
      fun j => congrFun (congrFun h j.succ) b⟩
  · rintro ⟨h,hr⟩
    funext i x
    rw [recover hf, recover hg, h]
    have e : ratio b F i 0 = ratio b G i 0 := by
      refine Fin.cases ?_ (fun j => hr j) i
      unfold ratio
      rw [div_self (hf 0),div_self (hg 0)]
    rw [e]


theorem spare : ∀ a b c : Fin 4, ∃ t : Fin 4, t ≠ a ∧ t ≠ b ∧ t ≠ c := by
  decide

/-- Two arbitrary pairs cannot link all four channels. -/
theorem cut (i j k l : Fin 4) :
    ∃ c : Fin 4 → ℝ, (∀ a, 0 < c a) ∧ c i = c j ∧ c k = c l ∧
      ∃ u v, c u = 1 ∧ c v = 2 := by
  by_cases h : (k = i ∨ k = j) ↔ (l = i ∨ l = j)
  · obtain ⟨t,ti,tj,_⟩ := spare i j i
    refine ⟨fun a => if a = i ∨ a = j then 1 else 2, ?_, ?_, ?_, i, t, ?_, ?_⟩
    · intro a
      dsimp only
      split <;> norm_num
    · simp
    · simp only [h]
    · simp
    · simp [ti,tj]
  · have aux : ∃ t : Fin 4, t ≠ i ∧ t ≠ j ∧ t ≠ k ∧ t ≠ l := by
      by_cases hk : k = i ∨ k = j
      · obtain ⟨t,ti,tj,tl⟩ := spare i j l
        exact ⟨t,ti,tj,fun e => hk.elim (fun a => ti (e.trans a)) (fun a => tj (e.trans a)),tl⟩
      · have hl : l = i ∨ l = j := by
          by_contra hn
          exact h (iff_of_false hk hn)
        obtain ⟨t,ti,tj,tk⟩ := spare i j k
        exact ⟨t,ti,tj,tk,fun e => hl.elim (fun a => ti (e.trans a)) (fun a => tj (e.trans a))⟩
    obtain ⟨t,ti,tj,tk,tl⟩ := aux
    refine ⟨fun a => if t = a then 2 else 1, ?_, ?_, ?_, i, t, ?_, ?_⟩
    · intro a
      dsimp only
      split <;> norm_num
    · simp [ti,tj]
    · simp [tk,tl]
    · simp [ti]
    · simp

/-- No two fixed pairwise anchor ratios suffice, even when every
individual profile is known exactly and each sign is preserved. -/
theorem two_fail {b : X} {F : Fin 4 → X → ℝ} (hf : Valid b F)
    (i j k l : Fin 4) :
    ∃ G : Fin 4 → X → ℝ, Valid b G ∧
      (∀ a, 0 < G a b / F a b) ∧ profile b F = profile b G ∧
      ratio b F i j = ratio b G i j ∧ ratio b F k l = ratio b G k l ∧
      joint b 0 F ≠ joint b 0 G := by
  obtain ⟨c,hc,hij,hkl,u,v,hu,hv⟩ := cut i j k l
  let G := fun a x => c a * F a x
  have hg : Valid b G := fun a => mul_ne_zero (hc a).ne' (hf a)
  have he (m n : Fin 4) (h : c m = c n) : ratio b F m n = ratio b G m n := by
    unfold ratio G
    rw [h, mul_div_mul_left _ _ (hc n).ne']
  refine ⟨G,hg,?_,(separate_iff hf hg).mpr
    ⟨c,fun a => (hc a).ne',fun _ _ => rfl⟩,he i j hij,he k l hkl,?_⟩
  · intro a
    unfold G
    rw [mul_div_cancel_right₀ _ (hf a)]
    exact hc a
  · intro e
    obtain ⟨d,_,hd⟩ := (joint_iff (hf 0) (hg 0)).mp e
    have same (a : Fin 4) : c a = d := mul_right_cancel₀ (hf a) (hd a b)
    have bad : (1:ℝ) = 2 := hu.symm.trans ((same u).trans ((same v).symm.trans hv))
    norm_num at bad

/-- The extra hypothesis of a common normalized shape has a testable
cross-channel consequence at all configurations, including zeros away
from the chosen anchor. -/
theorem proportional_iff {b : X} {F : I → X → ℝ} (hf : Valid b F) (a : I) :
    (∀ i, profile b F i = profile b F a) ↔
      ∀ i x, F i x = ratio b F i a * F a x := by
  constructor
  · intro h i x
    have e := (div_eq_div_iff (hf i) (hf a)).mp (congrFun (h i) x)
    unfold ratio
    rw [div_mul_eq_mul_div,eq_div_iff (hf a),mul_comm (F i b)]
    exact e
  · intro h i
    funext x
    apply (div_eq_div_iff (hf i) (hf a)).mpr
    calc
      F i x * F a b = F i b / F a b * F a x * F a b :=
        congrArg (· * F a b) (h i x)
      _ = F a x * F i b := by field_simp [hf a]

/-- A signed radial observable in the inverse-square toy example.
This is used for the Newton and Coulomb channels only. -/
def inverseSquare (A r : ℝ) : ℝ := A / r^2

theorem normalized_square {A b r : ℝ} (ha : A ≠ 0) (hb : 0 < b) (hr : 0 < r) :
    inverseSquare A r / inverseSquare A b = (b / r)^2 := by
  unfold inverseSquare
  field_simp [hb.ne',hr.ne']

/-- Newton's attractive coefficient is -1 in both examples.
The repulsive coefficient changes from 1/2 to 2. Both normalized
profiles agree at every positive radius, while the net signs differ. -/
theorem opposite_balances {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    inverseSquare (-1) r / inverseSquare (-1) b =
      inverseSquare (1/2) r / inverseSquare (1/2) b ∧
    inverseSquare (1/2) r / inverseSquare (1/2) b =
      inverseSquare 2 r / inverseSquare 2 b ∧
    inverseSquare (-1) r + inverseSquare (1/2) r < 0 ∧
    0 < inverseSquare (-1) r + inverseSquare 2 r := by
  rw [normalized_square (by norm_num : (-1:ℝ) ≠ 0) hb hr,
      normalized_square (by norm_num : (1:ℝ)/2 ≠ 0) hb hr,
      normalized_square (by norm_num : (2:ℝ) ≠ 0) hb hr]
  refine ⟨rfl,rfl,?_,?_⟩
  · unfold inverseSquare
    rw [← add_div]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hr)
  · unfold inverseSquare
    rw [← add_div]
    exact div_pos (by norm_num) (sq_pos_of_pos hr)

end
end Escalas
