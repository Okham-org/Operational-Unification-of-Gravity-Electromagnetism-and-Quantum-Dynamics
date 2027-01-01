import TidalSurvey

/-! Calibration of the entire survey by one unknown positive gain. -/
noncomputable section
namespace TidalBlocks

def gain (l : ℝ) (s : Sym) : Sym :=
  ⟨l*s.x,l*s.y,l*s.z,l*s.xy,l*s.yz,l*s.zx⟩
def gainData (l : ℝ) (m : Data) : Data := ⟨gain l m.a, gain l m.d, gain l m.h⟩
def gainChannel (l : ℝ) (s : Channel) : Channel :=
  ⟨l*s.base,l*s.pos,l*s.neg⟩
def gainSurvey (l : ℝ) (s : Survey) : Survey :=
  ⟨gainChannel l s.x,gainChannel l s.y,gainChannel l s.z,
   gainChannel l s.xy,gainChannel l s.yz,gainChannel l s.zx⟩

theorem gain_tr (l : ℝ) (s : Sym) : tr (gain l s) = l*tr s := by
  unfold tr gain
  ring

theorem gain_spread (l : ℝ) (s : Sym) :
    spread (gain l s) = l^2*spread s := by
  unfold spread gain
  ring

theorem gain_sample (l v a h d : ℝ) :
    gainChannel l (sample v a h d) = sample v (l*a) (l*h) (l*d) := by
  dsimp only [gainChannel,sample]
  congr 1 <;> ring

theorem gain_observe (l v : ℝ) (m : Data) :
    gainSurvey l (observe v m) = observe v (gainData l m) := by
  simp only [observe,gainSurvey,gain_sample,gainData,gain]
  congr 2 <;> ring

theorem gain_fluid (l : ℝ) {rho p : ℝ} {m : Data} (h : Fluid m rho p) :
    Fluid (gainData l m) (l*rho) (l*p) := by
  constructor
  · simp only [gainData, gain_tr, h.time]
    ring
  · have e : spatial (gainData l m) = gain l (spatial m) := by
      ext <;> simp only [spatial,gainData,gain] <;> ring
    rw [e,h.space]
    ext <;> simp only [gain,iso] <;> ring
  · simp only [gainData,gain_tr,h.cyclic,mul_zero]

theorem gain_invariance {l v rho p : ℝ} {m : Data} (hl : 0 < l) (hv : v ≠ 0)
    (h : Fluid m rho p) (hr : 0 < rho) :
    let b := decode v (gainSurvey l (observe v m))
    pressure b / density b = p/rho ∧
    K b / J b = K m / J m ∧
    residual b / density b ^ 2 = residual m / rho ^ 2 := by
  have g := gain_fluid l h
  have r : residual (gainData l m) = l^2*residual m := by
    simp only [residual,gainData,gain_spread,mul_sub]
  rw [gain_observe, recover hv _ g.cyclic]
  dsimp only [pressure,density]
  rw [trace_d g,g.time,ricci g,ricci h,decomposition g,decomposition h,r]
  constructor
  · field_simp
    ring
  constructor
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · field_simp

theorem electric_min {m : Data} {rho p : ℝ} (h : Fluid m rho p)
    (hr : 0 < rho) (mag : spread m.h = 0) :
    (5*rho^2/3 + 2*rho*p + 3*p^2)/(rho^2+3*p^2) ≤ K m / J m := by
  rw [decomposition h,ricci h,residual,mag,sub_zero]
  exact div_le_div_of_nonneg_right (by linarith [spread_nonneg m.a]) (by positivity)

end TidalBlocks
#print axioms TidalBlocks.gain_tr
#print axioms TidalBlocks.gain_spread
#print axioms TidalBlocks.gain_sample
#print axioms TidalBlocks.gain_observe
#print axioms TidalBlocks.gain_fluid
#print axioms TidalBlocks.gain_invariance
#print axioms TidalBlocks.electric_min
