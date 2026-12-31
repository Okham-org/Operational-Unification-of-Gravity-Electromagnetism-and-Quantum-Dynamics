import ReceivingShell

/-! Uniform support for a fixed-radius receiver throughout a finite transfer.
Only the range of M and an upper bound on dM/dv enter. -/
noncomputable section
namespace ShellWindow
open ThreeRoutes ReceivingShell

theorem antitone {a b R : ℝ} (hr : 0 < R) (h : a ≤ b) : lapse R b ≤ lapse R a := by
  apply Real.sqrt_le_sqrt
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hr.le) 1

/-- A sufficient rate cap across the full mass interval. It bounds each
positive factor separately, so a minimum of the product need not be found. -/
def cap (d : Design) (k : ℝ) :=
  let N₁ := lapse d.R d.μ
  let N₂ := lapse d.R (after d k)
  N₂^2 * (1-N₁) * (5*N₂-1) / 2

theorem window (d : Design) {k : ℝ} (ok : Allowed d k) :
    0 < cap d k ∧ ∀ m : ℝ, d.μ ≤ m → m ≤ after d k →
      cap d k ≤ ceiling (lapse d.R m) := by
  obtain ⟨inc,ext,_⟩ := domain d ok
  have ext₁ : 2*d.μ < d.R := by linarith
  have p := positive d.hr ext
  have s₁ := square d.hr ext₁
  have s₂ := square d.hr ext
  have lo : 0 < 5*lapse d.R (after d k)-1 := by
    have e : 2*after d k/d.R < 24/25 := (div_lt_iff₀ d.hr).mpr (by linarith [ok.2])
    nlinarith
  have hi : 0 < 1-lapse d.R d.μ := by
    have e : 0 < 2*d.μ/d.R := div_pos (mul_pos (by norm_num) d.hm) d.hr
    nlinarith
  unfold cap
  constructor
  · dsimp
    positivity
  intro m a b
  have left := antitone d.hr a
  have right := antitone d.hr b
  have first := pow_le_pow_left₀ p.le right 2
  have second := sub_le_sub_left left 1
  have third : 5*lapse d.R (after d k)-1 ≤ 5*lapse d.R m-1 := by linarith
  have prod := mul_le_mul first second hi.le (sq_nonneg _)
  have nonneg := mul_nonneg (sq_nonneg (lapse d.R m)) (hi.le.trans second)
  exact div_le_div_of_nonneg_right (mul_le_mul prod third lo.le nonneg) (by norm_num)

theorem safe (d : Design) {k : ℝ} (ok : Allowed d k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m w : ℝ, d.μ ≤ m → m ≤ after d k → 0 ≤ w → w ≤ δ →
      ∃ σ P : ℝ, ReceivingShell.junction d.R m w (ReceivingShell.lapse d.R m) k σ P ∧
        |P| ≤ σ := by
  obtain ⟨pos,upper⟩ := window d ok
  refine ⟨cap d k,pos,?_⟩
  intro m w a b hw hwδ
  have ext : 2*m < d.R := by linarith [(domain d ok).2.1]
  have hn := positive d.hr ext
  have h := square d.hr ext
  let c := 4*Real.pi*k*d.R
  have hc : 0 < c := by
    have hk := ok.1
    have hr := d.hr
    unfold c
    positivity
  let N := lapse d.R m
  have j : junction d.R m w N k ((1-N)/c) (support N w/c) :=
    (jump_iff d.hr hn h).mpr ⟨mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne'⟩
  exact ⟨_,_,j,(dominant_iff d.hr hn ok.1 hw h j).mpr (hwδ.trans (upper m a b))⟩

end ShellWindow
