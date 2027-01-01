import ResponseLaw

/-! Local redistribution and a single nonzero comparison on each link.
Energies and the second reading must already be in common units. -/
noncomputable section
namespace ResponseNetwork
open ResponseLaw

structure Window where
  B : ℝ → ℝ
  H : ℝ
  pos : 0 < H
  bounded : ∃ M, ∀ t, inside H t → |B t| ≤ M
  rule : test B H 0

def Window.k (w : Window) := slope w.B w.H

theorem Window.increment (w : Window) {x y : ℝ} (a : inside w.H x) (b : inside w.H y) :
    w.B y - w.B x = w.k * (y - x) := by
  obtain ⟨_,bound⟩ := w.bounded
  have u := abs_nonpos_iff.mp (stability w.pos le_rfl bound w.rule a)
  have v := abs_nonpos_iff.mp (stability w.pos le_rfl bound w.rule b)
  rw [Window.k,mul_sub]
  linarith

/-- Only one matched change per edge, from arbitrary baselines. -/
def Link (u v : Window) : Prop :=
  ∃ x y z t, inside u.H x ∧ inside u.H y ∧ inside v.H z ∧ inside v.H t ∧
    y - x ≠ 0 ∧ y - x = t - z ∧ u.B y - u.B x = v.B t - v.B z

theorem Link.agree {u v : Window} (h : Link u v) : u.k = v.k := by
  obtain ⟨x,y,z,t,hx,hy,hz,ht,d,energy,matchR⟩ := h
  rw [u.increment hx hy,v.increment hz ht, ← energy] at matchR
  exact mul_right_cancel₀ d matchR

variable {ι : Type*} {W : ι → Window} {edge : ι → ι → Prop}

theorem propagate (links : ∀ i j, edge i j → Link (W i) (W j))
    {i j : ι} (path : Relation.EqvGen edge i j) : (W i).k = (W j).k := by
  induction path with
  | rel i j e => exact (links i j e).agree
  | refl _ => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem common (root : ι) (connected : ∀ i, Relation.EqvGen edge root i)
    (links : ∀ i j, edge i j → Link (W i) (W j)) :
    ∃! k : ℝ, ∀ i x y, inside (W i).H x → inside (W i).H y →
      (W i).B y - (W i).B x = k*(y-x) := by
  refine ⟨(W root).k, ?_, ?_⟩
  · intro i x y hx hy
    rw [propagate links (connected i)]
    exact (W i).increment hx hy
  · intro k hk
    have a := (W root).pos
    have v := hk root 0 (W root).H ⟨le_rfl,a.le⟩ ⟨a.le,le_rfl⟩
    rw [sub_zero] at v
    exact (eq_div_iff a.ne').mpr v.symm

def sample (k : ℝ) : Window where
  B t := 0 + k*t
  H := 1
  pos := zero_lt_one
  bounded := by
    refine ⟨|k|,fun t ht => ?_⟩
    rw [zero_add,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  rule := free zero_lt_one 0 k

theorem sample_k (k : ℝ) : (sample k).k = k := by simp [Window.k,slope,sample]

/-- Every unconnected group may be assigned a different gain. -/
theorem disconnected {i j : ι} (gap : ¬ Relation.EqvGen edge i j) :
    ∃ W : ι → Window, (∀ a b, edge a b → Link (W a) (W b)) ∧
      (W i).k = 1 ∧ (W j).k = 2 := by
  classical
  let gain (a : ι) : ℝ := if Relation.EqvGen edge i a then 1 else 2
  refine ⟨fun a => sample (gain a), ?_, ?_, ?_⟩
  · intro a b e
    have eq : gain a = gain b := by
      have flip : Relation.EqvGen edge i a ↔ Relation.EqvGen edge i b :=
        ⟨fun h => .trans _ _ _ h (.rel a b e),
          fun h => .trans _ _ _ h (.symm _ _ (.rel a b e))⟩
      simp only [gain,flip]
    change Link (sample (gain a)) (sample (gain b))
    rw [eq]
    exact ⟨0,1,0,1,⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩,
      ⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩,by norm_num,rfl,rfl⟩
  · rw [sample_k]
    exact ite_eq_left (.refl i)
  · rw [sample_k]
    exact ite_eq_right gap

end ResponseNetwork
