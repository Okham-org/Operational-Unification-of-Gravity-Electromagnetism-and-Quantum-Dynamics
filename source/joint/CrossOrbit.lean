import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar calibration stage of the flat twelve-sector model in §§17.31–17.35.
The seven matching equations are hypotheses. No spacetime solution, instrument
or cosmological realization is constructed here. The fitted variables include
signed work W and Ricci slope C. Neither one's absolute value is an input.
-/

noncomputable section
namespace CrossOrbit

/-- Fixed relative readings and a certified positive action count.
    q is ckT, not electric charge. nu is k³V. D and U may be signed. -/
structure Data where
  c : ℝ
  hbar : ℝ
  chi : ℝ
  X : ℝ
  D : ℝ
  U : ℝ
  q : ℝ
  nu : ℝ
  N : ℕ
  hc : 0 < c
  hh : 0 < hbar
  hx : 0 < chi
  hX : 0 < X
  hD : D ≠ 0
  hU : U ≠ 0
  hq : 0 < q
  hv : 0 < nu
  hn : 0 < N

/-- The inferred dimensionless action interval a_* and Ricci coefficient S. -/
def Data.a (d : Data) : ℝ := d.nu / (d.q * d.N)
def Data.S (d : Data) : ℝ := 24 * d.chi * d.D * d.U / d.X

@[ext] structure Fit (d : Data) where
  k : ℝ
  T : ℝ
  V : ℝ
  I : ℝ
  G : ℝ
  B : ℝ
  W : ℝ
  C : ℝ
  hk : 0 < k
  hT : 0 < T
  hV : 0 < V
  hI : 0 < I
  hG : 0 < G
  hB : 0 < B
  clock : d.c * k * T = d.q
  cell : k^3 * V = d.nu
  count : I * V = d.hbar * d.N * T
  friedmann : 8 * Real.pi * G * I = d.c^2 * d.chi
  magnetic : 2 * B = I * d.c^2 * k^2
  exchange : d.X * W = 2 * B * d.D
  ricci : 192 * Real.pi * G * d.U * W = d.c^4 * C

variable {d : Data}

theorem Data.a_pos (d : Data) : 0 < d.a := by
  exact div_pos d.hv (mul_pos d.hq (Nat.cast_pos.mpr d.hn))

theorem Data.S_ne (d : Data) : d.S ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) d.hx.ne') d.hD) d.hU) d.hX.ne'

/-- The integer count is unchanged. The two physical responses have
    different degrees, so the Ricci estimator transforms like G. -/
def Fit.scale (x : Fit d) (b : ℝ) (hb : 0 < b) : Fit d where
  k := b * x.k
  T := x.T / b
  V := x.V / b^3
  I := b^2 * x.I
  G := x.G / b^2
  B := b^4 * x.B
  W := b^4 * x.W
  C := b^2 * x.C
  hk := mul_pos hb x.hk
  hT := div_pos x.hT hb
  hV := div_pos x.hV (pow_pos hb _)
  hI := mul_pos (pow_pos hb _) x.hI
  hG := div_pos x.hG (pow_pos hb _)
  hB := mul_pos (pow_pos hb _) x.hB
  clock := by rw [← x.clock]; field_simp
  cell := by rw [← x.cell]; field_simp
  count := by field_simp; exact x.count
  friedmann := by rw [← x.friedmann]; field_simp
  magnetic := by linear_combination b^4 * x.magnetic
  exchange := by linear_combination b^4 * x.exchange
  ricci := by field_simp; linear_combination x.ricci

/-- Given the seven dimensionless readings, fixing k fixes the whole fit. -/
theorem Fit.of_wave {x y : Fit d} (e : x.k = y.k) : x = y := by
  have t : x.T = y.T := by
    apply mul_left_cancel₀ (mul_pos d.hc x.hk).ne'
    rw [x.clock, e, y.clock]
  have v : x.V = y.V := by
    apply mul_left_cancel₀ (pow_pos x.hk 3).ne'
    rw [x.cell, e, y.cell]
  have i : x.I = y.I := by
    apply mul_right_cancel₀ x.hV.ne'
    rw [x.count, t, v, y.count]
  have g : x.G = y.G := by
    apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 8) Real.pi_pos).ne'
    apply mul_right_cancel₀ x.hI.ne'
    rw [x.friedmann, i, y.friedmann]
  have mag : x.B = y.B := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [x.magnetic, i, e, y.magnetic]
  have w : x.W = y.W := by
    apply mul_left_cancel₀ d.hX.ne'
    rw [x.exchange, mag, y.exchange]
  have curv : x.C = y.C := by
    apply mul_left_cancel₀ (pow_pos d.hc 4).ne'
    rw [← x.ricci, g, w, ← y.ricci]
  exact Fit.ext e t v i g mag w curv

/-- Necessity as well as sufficiency: every pair of fits is joined by
    exactly one positive dilation, even with fixed N and relative cell. -/
theorem Fit.unique_dilation (x y : Fit d) :
    ∃! b : ℝ, ∃ hb : 0 < b, x.scale b hb = y := by
  refine ⟨y.k / x.k, ⟨div_pos y.hk x.hk, of_wave (div_mul_cancel₀ _ x.hk.ne')⟩, ?_⟩
  rintro b ⟨hb,rfl⟩
  exact (mul_div_cancel_right₀ b x.hk.ne').symm

/-- For every positive wave number there is a scalar fit. This does not
    assert that arbitrary Data yield the underlying dynamical realization. -/
def assemble (d : Data) (k : ℝ) (hk : 0 < k) : Fit d :=
  let t := d.q / (d.c * k)
  let v := d.nu / k^3
  let i := d.hbar * d.N * t / v
  let g := d.c^2 * d.chi / (8 * Real.pi * i)
  let m := i * d.c^2 * k^2 / 2
  let w := 2 * m * d.D / d.X
  let r := 192 * Real.pi * g * d.U * w / d.c^4
  have ht := div_pos d.hq (mul_pos d.hc hk)
  have hv := div_pos d.hv (pow_pos hk 3)
  have hi := div_pos (mul_pos (mul_pos d.hh (Nat.cast_pos.mpr d.hn)) ht) hv
  have hz : 0 < 8 * Real.pi * i :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) Real.pi_pos) hi
  have hg := div_pos (mul_pos (pow_pos d.hc 2) d.hx) hz
  have hm := div_pos (mul_pos (mul_pos hi (pow_pos d.hc 2)) (pow_pos hk 2))
    (by norm_num : (0:ℝ) < 2)
  ⟨k,t,v,i,g,m,w,r,hk,ht,hv,hi,hg,hm,
    mul_div_cancel₀ _ (mul_pos d.hc hk).ne', mul_div_cancel₀ _ (pow_pos hk 3).ne',
    div_mul_cancel₀ _ hv.ne',
    by rw [mul_right_comm]; exact mul_div_cancel₀ _ hz.ne',
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_div_cancel₀ _ d.hX.ne',
    (mul_div_cancel₀ _ (pow_pos d.hc 4).ne').symm⟩

/-- No positive numerical value is excluded by these relative constraints. -/
theorem any_positive_G (d : Data) (g : ℝ) (hg : 0 < g) : ∃ x : Fit d, x.G = g := by
  let x := assemble d 1 one_pos
  have h := div_pos x.hG hg
  refine ⟨x.scale (Real.sqrt (x.G / g)) (Real.sqrt_pos.mpr h), ?_⟩
  change x.G / (Real.sqrt (x.G / g))^2 = g
  rw [Real.sq_sqrt h.le]
  have hx := x.hG
  field_simp

theorem Fit.action (x : Fit d) : x.I * d.c * d.a = d.hbar * x.k^2 := by
  have hn : (0:ℝ) < d.N := Nat.cast_pos.mpr d.hn
  have hc := d.hc
  have hk := x.hk
  have ht := x.hT
  rw [Data.a, ← x.cell, ← x.clock]
  field_simp
  linear_combination x.count

theorem Fit.geometry (x : Fit d) : x.C = x.k^2 * d.S := by
  have hX := d.hX
  apply mul_left_cancel₀ (pow_pos d.hc 4).ne'
  rw [← x.ricci, Data.S]
  calc
    _ = 192 * Real.pi * x.G * d.U * (d.X * x.W) / d.X := by field_simp
    _ = 24 * (8 * Real.pi * x.G * x.I) * d.U * d.c^2 * x.k^2 * d.D / d.X := by
      rw [x.exchange, x.magnetic]; ring
    _ = _ := by rw [x.friedmann]; ring

theorem Fit.strength (x : Fit d) :
    8 * Real.pi * d.hbar * x.G * x.k^2 = d.c^3 * d.chi * d.a := by
  calc
    _ = 8 * Real.pi * x.G * (d.hbar * x.k^2) := by ring
    _ = 8 * Real.pi * x.G * x.I * d.c * d.a := by rw [← x.action]; ring
    _ = _ := by rw [x.friedmann]; ring

/-- With signed Ricci slope in absolute units, the field energy and
    work need not be supplied. Curvature can then no longer test this fit. -/
theorem Fit.from_curvature (x : Fit d) :
    x.G = d.c^3 * d.chi * d.a * d.S / (8 * Real.pi * d.hbar * x.C) := by
  have hx := x.hk
  have hh := d.hh
  have hs := d.S_ne
  rw [x.geometry]
  apply (eq_div_iff (by positivity)).mpr
  rw [← x.strength]
  ring

/-- A signed curvature datum specifies a unique scalar calibration iff
    its sign agrees with the nonzero relative coefficient. -/
theorem signed_inverse (d : Data) (C : ℝ) :
    (∃! x : Fit d, x.C = C) ↔ 0 < C / d.S := by
  constructor
  · rintro ⟨x, rfl, _⟩
    rw [x.geometry, mul_div_cancel_right₀ _ d.S_ne]
    exact pow_pos x.hk _
  · intro h
    let x := assemble d (Real.sqrt (C / d.S)) (Real.sqrt_pos.mpr h)
    have hx : x.C = C := by
      rw [x.geometry]
      change (Real.sqrt (C / d.S))^2 * d.S = C
      rw [Real.sq_sqrt h.le, div_mul_cancel₀ _ d.S_ne]
    refine ⟨x,hx,?_⟩
    intro y hy
    apply Fit.of_wave
    apply (pow_left_inj₀ y.hk.le x.hk.le (by norm_num : (2:ℕ) ≠ 0)).mp
    apply mul_right_cancel₀ d.S_ne
    rw [← y.geometry, ← x.geometry, hy, hx]

/-- Under this identification the other dimensional quantities follow
    from a single absolute signed curvature and the given relative data. -/
theorem Fit.reconstruct (x : Fit d) :
    x.k^2 = x.C / d.S ∧
    x.I = d.hbar * x.C / (d.c * d.a * d.S) ∧
    x.B = d.hbar * d.c * x.C^2 / (2 * d.a * d.S^2) ∧
    x.W = d.hbar * d.c * d.D * x.C^2 / (d.X * d.a * d.S^2) := by
  have hc := d.hc
  have ha := d.a_pos
  have hs := d.S_ne
  have hX := d.hX
  rw [x.geometry, mul_div_cancel_right₀ _ hs]
  refine ⟨rfl,?_,?_,?_⟩
  · field_simp
    linear_combination x.action
  · field_simp
    linear_combination d.a * x.magnetic + d.c * x.k^2 * x.action
  · field_simp
    linear_combination d.a * x.exchange + d.a * d.D * x.magnetic +
      d.c * d.D * x.k^2 * x.action

/-- Each named absolute coordinate separately removes the full dilation.
    In particular a time, volume, work, or signed curvature reading suffices.
    A dimensionless coordinate or a count is not on this list. -/
theorem Fit.one_anchor (x y : Fit d)
    (h : x.k = y.k ∨ x.T = y.T ∨ x.V = y.V ∨ x.I = y.I ∨
         x.G = y.G ∨ x.B = y.B ∨ x.W = y.W ∨ x.C = y.C) : x = y := by
  obtain ⟨b, ⟨hb,rfl⟩, _⟩ := y.unique_dilation x
  have hw : y.W ≠ 0 := by
    intro he
    have e := y.exchange
    rw [he,mul_zero] at e
    exact (mul_ne_zero (mul_pos (by norm_num : (0:ℝ)<2) y.hB).ne' d.hD) e.symm
  have hr : y.C ≠ 0 := by
    rw [y.geometry]
    exact mul_ne_zero (pow_pos y.hk _).ne' d.S_ne
  have div_fixed {a v : ℝ} (ha : a ≠ 0) (hv : v ≠ 0) (e : a/v = a) : v = 1 :=
    (mul_eq_left₀ ha).mp ((div_eq_iff hv).mp e).symm
  have pow_fixed {n : ℕ} (hn : n ≠ 0) (e : b^n = 1) : b = 1 :=
    (pow_eq_one_iff_of_nonneg hb.le hn).mp e
  have e : b = 1 := by
    rcases h with h | h | h | h | h | h | h | h
    · exact (mul_eq_right₀ y.hk.ne').mp h
    · exact div_fixed y.hT.ne' hb.ne' h
    · exact pow_fixed (n:=3) (by decide) (div_fixed y.hV.ne' (pow_pos hb _).ne' h)
    · exact pow_fixed (n:=2) (by decide) ((mul_eq_right₀ y.hI.ne').mp h)
    · exact pow_fixed (n:=2) (by decide) (div_fixed y.hG.ne' (pow_pos hb _).ne' h)
    · exact pow_fixed (n:=4) (by decide) ((mul_eq_right₀ y.hB.ne').mp h)
    · exact pow_fixed (n:=4) (by decide) ((mul_eq_right₀ hw).mp h)
    · exact pow_fixed (n:=2) (by decide) ((mul_eq_right₀ hr).mp h)
  apply Fit.of_wave
  change b * y.k = y.k
  rw [e,one_mul]

end CrossOrbit
