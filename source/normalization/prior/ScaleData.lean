import FreePhase
/- Invert five derivatives of four signed preparations. Offsets can be
   different. Time dilation a and phase gain s must be common. -/
noncomputable section
namespace ScaleData
open PhaseResponse (D Sig)
open FreePhase (Path Init Flow clock third fourth fifth)
open scoped Topology

structure Summary where
  j : ℝ
  l : ℝ
  n : ℝ
  c : ℝ
  bp : ℝ
  bm : ℝ
  even : ℝ

def dn (i : ℕ) (f : Sig) := (deriv^[i]) f 0
def measure (pp np pn nn : Sig) : Summary :=
  ⟨dn 1 pp,dn 2 pp,dn 3 pp,dn 4 np - dn 4 pp,dn 5 pp - dn 5 pn,dn 5 np - dn 5 nn,dn 4 pp + dn 4 np⟩
def report (γ : Path) (a s b : ℝ) : Sig := fun t => s*clock γ (a*t) + b

def model (K Q L m g d a s : ℝ) : Summary :=
  ⟨s*a*Q,-s*a^2*d,2*s*a^3*Q*(K-Q^2),16*s*a^4*d*m*Q,
    2*s*a^5*d*m*(12*m-10*Q)*L,2*s*a^5*d*m*(12*m+10*Q)*L,
    2*s*a^4*d*(4*m^2+4*g^2+12*Q^2-5*K)⟩

def Run (γ : Path) (Q L κ m g K d : ℝ) :=
  Init γ Q L ∧ ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t

variable {Q L κ m g K d a s : ℝ} {γ : Path}

theorem derivatives (h : Run γ Q L κ m g K d) (a s b : ℝ) :
    let f := report γ a s b
    dn 1 f = s*a*Q ∧ dn 2 f = -s*a^2*d ∧ dn 3 f = s*a^3*third K Q ∧
    dn 4 f = s*a^4*fourth K Q m g d ∧ dn 5 f = s*a^5*fifth K Q L m g d := by
  obtain ⟨x₁,x₂,x₃,x₄,x₅,dx,dd,e₁,e₂,e₃,e₄,e₅⟩ := (FreePhase.response h.1 h.2).proof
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
    (h : Run pp Q L κ m g K d) (i : Run np (-Q) L κ m g K d)
    (j : Run pn Q (-L) κ m g K d) (k : Run nn (-Q) (-L) κ m g K d)
    (a s b₁ b₂ b₃ b₄ : ℝ) :
    measure (report pp a s b₁) (report np a s b₂) (report pn a s b₃) (report nn a s b₄) =
    model K Q L m g d a s := by
  obtain ⟨e,f,r,t,u⟩ := derivatives h a s b₁
  obtain ⟨_,_,_,v,w⟩ := derivatives i a s b₂
  have y := (derivatives j a s b₃).2.2.2.2
  have z := (derivatives k a s b₄).2.2.2.2
  unfold measure model
  rw [e,f,r,t,u,v,w,y,z]
  simp only [Summary.mk.injEq, third, fourth, fifth]
  refine ⟨trivial,trivial,?_,?_,?_,?_,?_⟩ <;> ring

def ratio (t : Summary) := 5*(t.bm+t.bp)/(6*(t.bm-t.bp))
def square (t : Summary) := -t.c/(16*t.l*ratio t)
def modeSq (t : Summary) := t.n/(2*t.j)+square t
def expansion (t : Summary) := 2*(t.bm-t.bp)/(5*t.c)
def gravity (t : Summary) := (expansion t)^2/(2*(modeSq t + square t))

theorem reduced (hs : 0 < s) (ha : 0 < a) (hq : 0 < Q) (hl : L ≠ 0)
    (hm : m ≠ 0) (hd : d ≠ 0) (hK : 0 < K) :
    let t := model K Q L m g d a s
    ratio t = m/Q ∧ square t = (a*Q)^2 ∧ modeSq t = a^2*K ∧
    expansion t = a*L ∧ gravity t = L^2 / (2*(K+Q^2)) := by
  intro t
  have diff : t.bm-t.bp = 40*s*a^5*d*m*L*Q := by dsimp [t,model];ring
  have sum : t.bm+t.bp = 48*s*a^5*d*m^2*L := by dsimp [t,model];ring
  have em : ratio t = m/Q := by
    rw [ratio,diff,sum]
    field_simp
    norm_num
  have ep : square t = (a*Q)^2 := by
    rw [square,em]
    dsimp only [t,model]
    field_simp
  have ed : modeSq t = a^2*K := by
    rw [modeSq,ep]
    dsimp only [t,model]
    field_simp
    ring
  have el : expansion t = a*L := by
    rw [expansion,diff]
    dsimp only [t,model]
    field_simp
    norm_num
  refine ⟨em,ep,ed,el,?_⟩
  have hk : K+Q^2 ≠ 0 := by positivity
  have hp : a^2*K+(a*Q)^2 ≠ 0 := by positivity
  rw [gravity,el,ed,ep]
  field_simp

def spinSq (t : Summary) :=
  (t.even/(-2*t.l)-4*(ratio t)^2*square t-12*square t+5*modeSq t)/4
def phaseGain (t : Summary) := t.j / Real.sqrt (square t)
def field (t : Summary) := -t.l / phaseGain t
def factor (t : Summary) := field t / Real.sqrt (spinSq t)

theorem scales (hs : 0 < s) (ha : 0 < a) (hq : 0 < Q) (hl : L ≠ 0)
    (hm : m ≠ 0) (hg : 0 < g) (hd : d ≠ 0) (hK : 0 < K) :
    let t := model K Q L m g d a s
    spinSq t = (a*g)^2 ∧ phaseGain t = s ∧ field t = a^2*d ∧ factor t = a*d/g := by
  intro t
  obtain ⟨em,ep,ed,_,_⟩ := reduced (g:=g) hs ha hq hl hm hd hK
  have eg : spinSq t = (a*g)^2 := by
    rw [spinSq,em,ep,ed]
    dsimp only [t,model]
    field_simp
    ring
  have sp : phaseGain t = s := by
    rw [phaseGain,ep,Real.sqrt_sq (mul_pos ha hq).le]
    dsimp only [t,model]
    field_simp
  have ef : field t = a^2*d := by
    rw [field,sp]
    dsimp only [t,model]
    field_simp
  refine ⟨eg,sp,ef,?_⟩
  rw [factor,eg,ef,Real.sqrt_sq (mul_pos ha hg).le]
  field_simp

theorem internal (hs : 0 < s) (ha : 0 < a) (hq : 0 < Q) (hl : L ≠ 0)
    (hm : m ≠ 0) (hg : 0 < g) (hd : 0 < d) (hK : 0 < K)
    (con : L^2=2*κ*(g/d)*(K+Q^2)) :
    let t := model K Q L m g d a s
    let T := g/d
    factor t = a/T ∧ Real.sqrt (square t)/factor t = Q*T ∧
    ratio t*Real.sqrt (square t)/factor t = m*T ∧ expansion t/factor t = L*T ∧
    Real.sqrt (spinSq t)/factor t = g*T ∧ modeSq t/(factor t)^2 = K*T^2 ∧
    gravity t = κ*T ∧ factor t * gravity t = a*κ := by
  intro t T
  obtain ⟨em,ep,ed,el,ek⟩ := reduced (g:=g) hs ha hq hl hm hd.ne' hK
  obtain ⟨eg,_,_,ef⟩ := scales hs ha hq hl hm hg hd.ne' hK
  have hk : K+Q^2 ≠ 0 := by positivity
  have h : gravity t = κ*T := by rw [ek,con]; unfold T; field_simp
  rw [em,ep,ed,el,eg,ef,h,Real.sqrt_sq (mul_pos ha hq).le,Real.sqrt_sq (mul_pos ha hg).le]
  unfold T
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,?_⟩ <;> field_simp

end ScaleData
