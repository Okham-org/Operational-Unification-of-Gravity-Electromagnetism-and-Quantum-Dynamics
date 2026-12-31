import PhaseResponse
/- Invert five derivatives of four signed preparations. Offsets can be
   different. Time dilation a and phase gain s must be common. -/
noncomputable section
namespace PhaseSolve
open PhaseResponse
open GravityFlow (Path)

structure Summary where
  j : ℝ
  l : ℝ
  n : ℝ
  c : ℝ
  bp : ℝ
  bm : ℝ

def d (i : ℕ) (f : Sig) := (deriv^[i]) f 0
def measure (pp np pn nn : Sig) : Summary :=
  ⟨d 1 pp,d 2 pp,d 3 pp,d 4 np - d 4 pp,d 5 pp - d 5 pn,d 5 np - d 5 nn⟩
def report (γ : Path) (a s b : ℝ) : Sig := fun t => s*clock γ (a*t) + b

def model (Q L m g a s : ℝ) : Summary :=
  ⟨s*a*Q,-s*a^2*g,2*s*a^3*Q*(9-Q^2),16*s*a^4*g*m*Q,
    2*s*a^5*g*m*(12*m-10*Q)*L,2*s*a^5*g*m*(12*m+10*Q)*L⟩

variable {Q L κ m g a s : ℝ} {γ : Path}

theorem derivatives (h : Run γ Q L κ m g) (a s b : ℝ) :
    let f := report γ a s b
    d 1 f = s*a*Q ∧ d 2 f = -s*a^2*g ∧ d 3 f = s*a^3*third Q ∧
    d 4 f = s*a^4*fourth Q m g ∧ d 5 f = s*a^5*fifth Q L m g := by
  obtain ⟨x₁,x₂,x₃,x₄,x₅,dx,dd,e₁,e₂,e₃,e₄,e₅⟩ := h.jet.proof
  have t₁ : D (report γ a s b) (fun t => s*a*x₁ (a*t)) :=
    (dx.retime a s).mono fun _ q => q.add_const b
  have t₂ := t₁.next (dd.d1.retime a (s*a))
  have t₃ := t₂.next (dd.d2.retime a (s*a*a))
  have t₄ := t₃.next (dd.d3.retime a (s*a*a*a))
  have t₅ := t₄.next (dd.d4.retime a (s*a*a*a*a))
  intro f
  refine ⟨t₁.at0.deriv.trans ?_,t₂.at0.deriv.trans ?_,t₃.at0.deriv.trans ?_,
          t₄.at0.deriv.trans ?_,t₅.at0.deriv.trans ?_⟩
  · rw [mul_zero,e₁]
  · rw [mul_zero,e₂];ring
  · rw [mul_zero,e₃];ring
  · rw [mul_zero,e₄];ring
  · rw [mul_zero,e₅];ring

theorem measured {pp np pn nn : Path}
    (h : Run pp Q L κ m g) (i : Run np (-Q) L κ m g)
    (j : Run pn Q (-L) κ m g) (k : Run nn (-Q) (-L) κ m g)
    (a s b₁ b₂ b₃ b₄ : ℝ) :
    measure (report pp a s b₁) (report np a s b₂) (report pn a s b₃) (report nn a s b₄) =
    model Q L m g a s := by
  obtain ⟨e,f,r,t,u⟩ := derivatives h a s b₁
  obtain ⟨_,_,_,v,w⟩ := derivatives i a s b₂
  have y := (derivatives j a s b₃).2.2.2.2
  have z := (derivatives k a s b₄).2.2.2.2
  unfold measure model
  rw [e,f,r,t,u,v,w,y,z]
  simp only [Summary.mk.injEq, third, fourth, fifth]
  refine ⟨trivial,trivial,?_,?_,?_,?_⟩ <;> ring

def ratio (t : Summary) := 5*(t.bm+t.bp)/(6*(t.bm-t.bp))
def square (t : Summary) := -t.c/(16*t.l*ratio t)
def dilationSq (t : Summary) := (t.n/(2*t.j)+square t)/9
def expansion (t : Summary) := 2*(t.bm-t.bp)/(5*t.c)
def gravity (t : Summary) := (expansion t)^2/(2*(9*dilationSq t + square t))

theorem reduced (hs : 0 < s) (ha : 0 < a) (hq : 0 < Q) (hl : L ≠ 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (con : L^2=2*κ*(9+Q^2)) :
    let t := model Q L m g a s
    ratio t = m/Q ∧ square t = (a*Q)^2 ∧ dilationSq t = a^2 ∧
    expansion t = a*L ∧ gravity t = κ := by
  intro t
  have diff : t.bm-t.bp = 40*s*a^5*g*m*L*Q := by dsimp [t,model];ring
  have sum : t.bm+t.bp = 48*s*a^5*g*m^2*L := by dsimp [t,model];ring
  have em : ratio t = m/Q := by
    rw [ratio,diff,sum]
    field_simp
    norm_num
  have ep : square t = (a*Q)^2 := by
    rw [square,em]
    dsimp only [t,model]
    field_simp
  have ed : dilationSq t = a^2 := by
    rw [dilationSq,ep]
    dsimp only [t,model]
    field_simp
    ring
  have el : expansion t = a*L := by
    rw [expansion,diff]
    dsimp only [t,model]
    field_simp
    norm_num
  refine ⟨em,ep,ed,el,?_⟩
  rw [gravity,el,ed,ep,mul_pow,con]
  field_simp

def timeGain (t : Summary) := Real.sqrt (dilationSq t)
def phaseGain (t : Summary) := t.j / Real.sqrt (square t)
def speedQ (t : Summary) := Real.sqrt (square t) / timeGain t
def mass (t : Summary) := ratio t * speedQ t
def interaction (t : Summary) := -t.l / (phaseGain t * dilationSq t)

theorem solve (hs : 0 < s) (ha : 0 < a) (hq : 0 < Q) (hl : L ≠ 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (con : L^2=2*κ*(9+Q^2)) :
    let t := model Q L m g a s
    timeGain t = a ∧ phaseGain t = s ∧ speedQ t = Q ∧ mass t = m ∧
    interaction t = g ∧ expansion t / timeGain t = L ∧ gravity t = κ := by
  intro t
  obtain ⟨em,ep,ed,el,ek⟩ := reduced hs ha hq hl hm hg con
  have atime : timeGain t = a := by rw [timeGain,ed,Real.sqrt_sq ha.le]
  have sp : phaseGain t = s := by
    rw [phaseGain,ep,Real.sqrt_sq (mul_pos ha hq).le]
    dsimp only [t,model]
    field_simp
  have qq : speedQ t = Q := by
    rw [speedQ,ep,Real.sqrt_sq (mul_pos ha hq).le,atime]
    field_simp
  refine ⟨atime,sp,qq,?_,?_,?_,ek⟩
  · rw [mass,em,qq]
    field_simp
  · rw [interaction,sp,ed]
    dsimp only [t,model]
    field_simp
  · rw [el,atime]
    field_simp

end PhaseSolve
