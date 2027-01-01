import Mathlib

/-! The two product readings x and y stand for k times each efficiency.
The tolerances are deterministic. Common additive bias excludes any
additional independent errors in the last two results. -/
noncomputable section
namespace PulseLoss

def Fits (a b c d k t : ℝ) : Prop :=
  ∃ x y : ℝ, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧ x ≤ k ∧ y ≤ k ∧ |x-y| ≤ k*t

theorem products {a b c d k t : ℝ} (_ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) (hk : 0 < k) (ht : 0 ≤ t) :
    Fits a b c d k t ↔ max a c ≤ k ∧ max 0 (max a c - min b d) ≤ k*t := by
  have pos := mul_nonneg hk.le ht
  simp only [Fits, abs_le, max_le_iff]
  constructor
  · rintro ⟨x,y,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    refine ⟨⟨by linarith, by linarith⟩,pos,?_⟩
    rcases le_total a c with h|h <;> rcases le_total b d with j|j <;>
      simp only [max_def,min_def] <;> split_ifs <;> linarith
  · rintro ⟨⟨ak,ck⟩,_,gap⟩
    refine ⟨min (max a c) b, min (max a c) d,?_⟩
    simp only [min_def,max_def] at gap ⊢
    split_ifs at * <;> exact ⟨by linarith,by linarith,by linarith,by linarith,
      by linarith,by linarith,by linarith,by linarith⟩

def Common (k t : ℝ) : Prop :=
  ∃ z : ℝ, |z| ≤ 3/100 ∧ 4/5-z ≤ k ∧ 9/10-z/2 ≤ k ∧
    |(9/10-z/2)-(4/5-z)| ≤ k*t

theorem common (k t : ℝ) :
    Common k t ↔ 177/200 ≤ k ∧ 17/200 ≤ k*t ∧ 1 ≤ k*(1+t) := by
  unfold Common
  simp only [abs_le]
  constructor
  · rintro ⟨z,⟨zl,zu⟩,_,ub,_,gap⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨max (-3/100) (9/5-2*k),?_⟩
    rw [max_def]
    split <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith,by linarith⟩

theorem reversal : Fits (77/100) (83/100) (177/200) (183/200) 1 (3/50) ∧
    ¬ Common 1 (3/50) := by
  rw [products (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), common]
  norm_num [max_def,min_def]

#print axioms products
#print axioms common
#print axioms reversal
end PulseLoss
