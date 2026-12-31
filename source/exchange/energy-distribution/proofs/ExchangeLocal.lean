import Rolling
import RouteGrouping

/-! Local allocation needs only the new pool. It does not assert a global
response on blocks containing both an original source and a receiver. -/
noncomputable section
namespace LocalPool
open Set Refinement RouteGrouping

theorem share {g : ℝ → ℝ} {D Q : ℝ}
    (dpos : 0 < D) (t : Tests D Q g) {c : ℝ} (hc : c ∈ Icc 0 D) :
    g c = Q*c/D := by
  have eq := forced dpos t hc
  rw [eq]
  ring

theorem split {g : ℝ → ℝ} {u v Q : ℝ}
    (hu : 0 < u) (hv : 0 ≤ v) (t : Tests (u+v) Q g) :
    g u + g v = Q ∧ u * g v = v * g u := by
  have hd : 0 < u+v := by linarith
  refine ⟨t.two u v hu.le hv rfl, ?_⟩
  rw [share hd t (show u ∈ Icc 0 (u+v) from ⟨hu.le, by linarith⟩),
      share hd t (show v ∈ Icc 0 (u+v) from ⟨hv, by linarith⟩)]
  ring

theorem local_range {S : ℝ → ℝ} (hs : Rolling.Shell 3 S)
    {A U V I : ℝ} (sum : A+U+V=S 1) (au : A=U) (uv : U=V) (plane : I=A+U)
    {g : ℝ → ℝ} {w H D : ℝ} (weight : 0 < w) (height : 0 < H)
    (t : Tests (1+I) (w*H) g) (distance : 0 < D)
    {z : ℝ → ℝ} (h0 : z 0 = 0) (cont : ContinuousOn z (Icc 0 D))
    (diff : DifferentiableOn ℝ z (Ioo 0 D)) (pos : ∀ x ∈ Ioo 0 D, 0 < z x)
    (slope : ∀ x ∈ Ioo 0 D, g 1 * (deriv z x)^2 = w*z x) :
    g 1 = 5/7*(w*H) ∧ g I = 2/7*(w*H) ∧ 7*D^2 = 20*H*z D := by
  have i := Rolling.solid hs sum au uv plane
  obtain ⟨b,r⟩ := split (by norm_num : (0:ℝ)<1) (by linarith : 0 ≤ I) t
  have k : g I = 2/5 * g 1 := by rw [one_mul] at r; rw [r,i]
  have a : g 1 = 5/7*(w*H) := by linarith
  have he : 0 < g 1 := by rw [a]; positivity
  exact ⟨a, by linarith, FlightRange.rolling he weight distance h0 cont diff pos slope b k⟩

/-- Under a linear thermal readout, the same local tests imply a common
temperature and the conventional weighted formula. Units divide out the
common specific heat; all energies use the initial cold temperature as zero. -/
theorem water {g : ℝ → ℝ} {m n warm cold p q : ℝ} (hm : 0 < m) (hn : 0 < n)
    (t : Tests (m+n) (m*(warm-cold)) g)
    (hp : g m = m*(p-cold)) (hq : g n = n*(q-cold)) :
    p=q ∧ (m+n)*p=m*warm+n*cold := by
  obtain ⟨b,r⟩ := split hm hn.le t
  rw [hp,hq] at b r
  have e : p=q := by
    apply mul_left_cancel₀ (mul_pos hm hn).ne'
    linarith
  rw [← e] at b
  exact ⟨e, by linarith⟩

theorem passive {m n warm cold p c : ℝ}
    (hc : 0 ≤ c) (hw : p ≤ warm)
    (bal : (m+c)*(warm-p) = n*(p-cold)) :
    m*warm+n*cold ≤ (m+n)*p := by
  linarith [mul_nonneg hc (sub_nonneg.mpr hw)]

end LocalPool
