import TidalSurvey

/-! A conditional implication of local, signed curvature readings in vacuum.
OpenAI, Vacuum gravitational collapse V, Introduction, uses the first
readings of +Y and -Y. This module takes their occurrence as an input.
It proves neither existence of such a spacetime nor a blowup law. -/
noncomputable section
namespace TidalBlocks

/-- Power of the odd responses. The weights convert the three
off-diagonal components and three half differences of the diagonal
components to the squared norm of a trace-free symmetric matrix. -/
def oddPower (v : ℝ) (s : Survey) :=
  2 * (oddPart v s.x ^ 2 + oddPart v s.y ^ 2 + oddPart v s.z ^ 2) +
  4/3 * (oddPart v s.xy ^ 2 + oddPart v s.yz ^ 2 + oddPart v s.zx ^ 2)

theorem magnetic_signal {v : ℝ} (hv : v ≠ 0) (m : Data) :
    oddPower v (observe v m) = spread m.h := by
  simp only [oddPower, observe, odd_read hv, spread]
  ring

variable {v y : ℝ} {m : Data}

/-- In vacuum this reduces to the usual signed Weyl invariant. -/
theorem vacuum_signal (hv : v ≠ 0) (h : Fluid m 0 0) :
    K m = 8 * (spread (readA (observe v m)) - oddPower v (observe v m)) ∧
    J m = 0 := by
  rw [decomposition h, read_a, magnetic_signal hv, residual, ricci h]
  constructor <;> ring

/-- A negative Kretschmann threshold forces a velocity-odd tidal signal. -/
theorem negative_signal (hv : v ≠ 0) (h : Fluid m 0 0) (level : K m ≤ -y) :
    y/8 + spread m.a ≤ oddPower v (observe v m) := by
  have t := (vacuum_signal hv h).1
  rw [read_a] at t
  linarith

def contrast (s : Channel) := (s.pos-s.neg)^2

/-- If all squared contrasts are bounded by b at the negative level,
then b must be at least v² y/5. This conservative bound makes no
claim of sharpness. Readings are normalized by the boost factor. -/
theorem contrast_floor (hv : v ≠ 0) (h : Fluid m 0 0) (level : K m ≤ -y)
    {b : ℝ} (cap : ∀ s ∈ [ (observe v m).x, (observe v m).y, (observe v m).z,
                        (observe v m).xy, (observe v m).yz, (observe v m).zx ],
                   contrast s ≤ b) :
    v^2*y/5 ≤ b := by
  let r := observe v m
  have aux (s : Channel) (t : contrast s ≤ b) :
      v^2 * oddPart v s ^ 2 ≤ b/16 := by
    have e : v^2 * oddPart v s ^ 2 = contrast s / 16 := by
      unfold oddPart contrast
      field_simp
      ring
    rw [e]
    linarith
  have bound : v^2 * oddPower v (observe v m) ≤ 10*b/16 := by
    unfold oddPower
    have v₁ := aux r.x (cap _ (by simp [r]))
    have v₂ := aux r.y (cap _ (by simp [r]))
    have v₃ := aux r.z (cap _ (by simp [r]))
    have v₄ := aux r.xy (cap _ (by simp [r]))
    have v₅ := aux r.yz (cap _ (by simp [r]))
    have v₆ := aux r.zx (cap _ (by simp [r]))
    unfold r at v₁ v₂ v₃ v₄ v₅ v₆
    linarith only [v₁,v₂,v₃,v₄,v₅,v₆]
  have low : y/8 ≤ oddPower v (observe v m) := by
    linarith [negative_signal hv h level,spread_nonneg m.a]
  linarith only [bound,mul_le_mul_of_nonneg_left low (sq_nonneg v)]

theorem opposite_levels {n : Data} (hv : v ≠ 0)
    (hp : Fluid m 0 0) (hn : Fluid n 0 0) (up : K m = y) (down : K n = -y) :
    (spread m.a - oddPower v (observe v m)) -
    (spread n.a - oddPower v (observe v n)) = y/4 := by
  have s := (vacuum_signal hv hp).1
  have t := (vacuum_signal hv hn).1
  rw [read_a] at s t
  linarith

/-- A vacuum record can be quiet at rest despite a negative invariant. -/
theorem rest_blind :
    let a := family 0 0 0 0
    let b := family 0 0 0 1
    Fluid a 0 0 ∧ Fluid b 0 0 ∧
    observe 0 a = observe 0 b ∧ K a = 0 ∧ K b = -48 := by
  refine ⟨family_fluid _ _ _ _,family_fluid _ _ _ _,?_⟩
  norm_num [observe,sample,K,sq,family,mode]

theorem detected (hv : v ≠ 0) (h : Fluid m 0 0) (level : K m ≤ -y) :
    ∃ s ∈ [ (observe v m).x, (observe v m).y, (observe v m).z,
            (observe v m).xy, (observe v m).yz, (observe v m).zx ],
      v^2*y/5 ≤ contrast s := by
  classical
  let r := observe v m
  let C := [r.x,r.y,r.z,r.xy,r.yz,r.zx]
  let values := C.toFinset.image contrast
  have n : values.Nonempty := ⟨contrast r.x,Finset.mem_image_of_mem _ (by simp [C])⟩
  have cap : ∀ s ∈ C, contrast s ≤ values.max' n := by
    intro s hs
    exact Finset.le_max' values _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hs))
  obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp (values.max'_mem n)
  refine ⟨s,List.mem_toFinset.mp hs,?_⟩
  rw [eq]
  exact contrast_floor hv h level cap

end TidalBlocks
#print axioms TidalBlocks.magnetic_signal
#print axioms TidalBlocks.vacuum_signal
#print axioms TidalBlocks.negative_signal
#print axioms TidalBlocks.contrast_floor
#print axioms TidalBlocks.opposite_levels
#print axioms TidalBlocks.rest_blind
#print axioms TidalBlocks.detected
