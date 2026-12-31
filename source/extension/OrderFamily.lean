import Propagator

/-!
Arbitrary interval lengths, directions and differentiable generators.
All limits are right limits in the same fixed clock, in a common frame.
We work with coordinate evolution and the Pauli product law as in Propagator.
Existence and the physical implementation of coherent replay are separate inputs.
-/
namespace OrderFamily
open OrderLimit Propagator Filter Topology
noncomputable section

def dot (u v : Vec) : ℝ := u.x*v.x+u.y*v.y+u.z*v.z
def n2 (u : Vec) : ℝ := dot u u
def C (a b : ℝ) : ℝ := a*b*(a+b)/2
def S (n x y : Vec) : ℝ := dot n (cross x y)
def D (n x : Vec) : ℝ := dot n x * n2 (cross x n)
def displace (u : ℝ → Vec) (t : ℝ) : Vec :=
  ⟨(u t).x-(u 0).x,(u t).y-(u 0).y,(u t).z-(u 0).z⟩

private theorem posT : ∀ᶠ t in R, 0 < t := eventually_mem_nhdsWithin
private theorem clock {a : ℝ} (ha : 0 < a) : Tendsto (fun t => a*t) R R := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun t : ℝ => t) R (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.const_mul a
  · filter_upwards [posT] with t ht
    exact mul_pos ha ht

variable {a b : ℝ}
private theorem dilate {x : ℝ → ℝ} {u r : ℝ}
    (j : Jet₂ x u r) (ha : 0 < a) :
    Jet₂ (fun t => x (a*t)) (a*u) (a^2*r) := by
  refine ⟨by simp [j.zero], ?_⟩
  have h := (j.expansion.comp (clock ha)).const_mul (a^2)
  rw [← mul_div_assoc] at h
  apply h.congr'
  filter_upwards [posT] with t ht
  simp only [Function.comp_apply]
  field_simp

structure Jets3 (v : ℝ → Vec) (u r : Vec) (α σ : ℝ) : Prop where
  x : Jet₂ (fun t => (v t).x) (α*u.x) (σ*r.x)
  y : Jet₂ (fun t => (v t).y) (α*u.y) (σ*r.y)
  z : Jet₂ (fun t => (v t).z) (α*u.z) (σ*r.z)

variable {v w : ℝ → Vec} {u r : Vec} {α β σ τ : ℝ}

theorem scaled (j : Jets3 v u r 1 1) (ha : 0 < a) :
    Jets3 (fun t => v (a*t)) u r a (a^2) := by
  exact ⟨by simpa using dilate j.x ha, by simpa using dilate j.y ha,
         by simpa using dilate j.z ha⟩

private theorem det {x y z f : ℝ → ℝ} {i j k l : ℝ}
    (hx : Jet₂ x (α*i) (σ*k)) (hy : Jet₂ y (α*j) (σ*l))
    (hz : Jet₂ z (β*i) (τ*k)) (hf : Jet₂ f (β*j) (τ*l)) :
    Tendsto (fun t => (x t*f t-y t*z t)/t^3) R
      (𝓝 (((α*τ-β*σ)/2)*(i*l-j*k))) := by
  have h := ((hx.first.mul hf.expansion).sub (hy.first.mul hz.expansion)).add
    ((hx.expansion.const_mul (β*j)).sub (hy.expansion.const_mul (β*i)))
  have he : α*i*(τ*l/2)-α*j*(τ*k/2)+(β*j*(σ*k/2)-β*i*(σ*l/2))
      = (α*τ-β*σ)/2*(i*l-j*k) := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [posT] with t ht
  field_simp
  ring

theorem projectedArea (n : Vec) (hv : Jets3 v u r α σ) (hw : Jets3 w u r β τ) :
    Tendsto (fun t => S n (v t) (w t)/t^3) R
      (𝓝 (((α*τ-β*σ)/2) * S n u r)) := by
  have h := (((det hv.y hv.z hw.y hw.z).const_mul n.x).add
             ((det hv.z hv.x hw.z hw.x).const_mul n.y)).add
             ((det hv.x hv.y hw.x hw.y).const_mul n.z)
  simp only [S,dot,cross,add_div,mul_div_assoc,mul_add]
  simpa only [mul_left_comm, mul_div_assoc] using h


-- Same component argument as in Propagator, without restricting H(0).
private theorem pauli {a : ℝ → ℝ} {x y z f u w : ℝ → ℝ} {X Y Z : ℝ}
    (a0 : a 0 = 1) (da : HasDerivAt a 0 0)
    (dx : HasDerivAt x X 0) (dy : HasDerivAt y Y 0) (dz : HasDerivAt z Z 0)
    (f0 : f 0 = 0) (u0 : u 0 = 0) (w0 : w 0 = 0)
    (du : HasDerivAt u (y 0) 0) (dw : HasDerivAt w (z 0) 0)
    (df : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (a t*x t + (y t*w t - z t*u t)) t) :
    Jet₂ f (x 0) X := by
  let q := fun t => a t*x t + (y t*w t - z t*u t)
  have he : HasDerivAt q X 0 := by
    apply ((da.mul dx).add ((dy.mul dw).sub (dz.mul du))).congr_deriv
    rw [a0,u0,w0]
    ring
  have eq : q 0 = x 0 := by simp [q,a0,u0,w0]
  rw [← eq]
  exact jetOfVelocity f0 df he


structure Derivative (H : ℝ → Vec) (y : Vec) : Prop where
  dx : HasDerivAt (fun t => (H t).x) y.x 0
  dy : HasDerivAt (fun t => (H t).y) y.y 0
  dz : HasDerivAt (fun t => (H t).z) y.z 0

variable {H : ℝ → Vec} {s : ℝ → ℝ} {y : Vec}

theorem propagatorJets (e : Evolution s v H) (h : Derivative H y) :
    Jets3 v (H 0) y 1 1 := by
  have ds : HasDerivAt s 0 0 := by simpa [e.v0] using e.scalar
  have vx : HasDerivAt (fun t => (v t).x) (H 0).x 0 := by
    simpa [e.a0,e.v0] using e.dx.self_of_nhds
  have vy : HasDerivAt (fun t => (v t).y) (H 0).y 0 := by
    simpa [e.a0,e.v0] using e.dy.self_of_nhds
  have vz : HasDerivAt (fun t => (v t).z) (H 0).z 0 := by
    simpa [e.a0,e.v0] using e.dz.self_of_nhds
  have x0 : (v 0).x = 0 := by rw [e.v0]
  have y0 : (v 0).y = 0 := by rw [e.v0]
  have z0 : (v 0).z = 0 := by rw [e.v0]
  constructor
  · simpa using pauli e.a0 ds h.dx h.dy h.dz x0 y0 z0 vy vz e.dx
  · simpa using pauli e.a0 ds h.dy h.dz h.dx y0 z0 x0 vz vx e.dy
  · simpa using pauli e.a0 ds h.dz h.dx h.dy z0 x0 y0 vx vy e.dz

def segmentCoord (s x f g : ℝ → ℝ) (a b t : ℝ) :=
  s (a*t)*x ((a+b)*t) - s ((a+b)*t)*x (a*t) +
  (f (a*t)*g ((a+b)*t)-g (a*t)*f ((a+b)*t))

/-- The Pauli vector component of U((a+b)t)U(at)†. -/
def segment (s : ℝ → ℝ) (v : ℝ → Vec) (a b t : ℝ) : Vec :=
  let x := fun t => (v t).x
  let f := fun t => (v t).y
  let g := fun t => (v t).z
  ⟨segmentCoord s x f g a b t,segmentCoord s f g x a b t,segmentCoord s g x f a b t⟩

private theorem nextJet {x f g : ℝ → ℝ} {i j k l m r : ℝ}
    (ds : Tendsto (fun t => (s t-1)/t) R (𝓝 0))
    (jx : Jet₂ x i j) (jf : Jet₂ f k l) (jg : Jet₂ g m r)
    (ha : 0 < a) (hb : 0 < b) :
    Jet₂ (segmentCoord s x f g a b) (b*i) (((a+b)^2-a^2)*j) := by
  have hk := add_pos ha hb
  have dsa := (ds.comp (clock ha)).const_mul a
  have dsk := (ds.comp (clock hk)).const_mul (a+b)
  have ja := dilate jx ha
  have jk := dilate jx hk
  have hl := (((jk.expansion.sub ja.expansion).add (dsa.mul jk.first)).sub
    (dsk.mul ja.first)).add ((((dilate jf ha).first).mul (dilate jg hk).first).sub
      (((dilate jg ha).first).mul (dilate jf hk).first))
  have he : (a+b)^2*j/2 - a^2*j/2 + a*0*((a+b)*i) - (a+b)*0*(a*i) +
    (a*k*((a+b)*m)-a*m*((a+b)*k)) = ((a+b)^2-a^2)*j/2 := by ring
  rw [he] at hl
  refine ⟨by simp [segmentCoord,jx.zero,jf.zero,jg.zero],?_⟩
  apply hl.congr'
  filter_upwards [posT] with t ht
  simp only [segmentCoord,Function.comp_apply]
  field_simp
  ring

theorem segmentJets (e : Evolution s v H) (h : Derivative H y)
    (ha : 0 < a) (hb : 0 < b) :
    Jets3 (segment s v a b) (H 0) y b ((a+b)^2-a^2) := by
  have j := propagatorJets e h
  have ds : HasDerivAt s 0 0 := by simpa [e.v0] using e.scalar
  have ds0 : Tendsto (fun t => (s t-1)/t) R (𝓝 0) := by
    simpa [div_eq_inv_mul,e.a0,smul_eq_mul] using ds.tendsto_slope_zero_right
  have jx := j.x
  have jy := j.y
  have jz := j.z
  simp only [one_mul] at jx jy jz
  exact ⟨nextJet ds0 jx jy jz ha hb,nextJet ds0 jy jz jx ha hb,nextJet ds0 jz jx jy ha hb⟩

def amplitude (s : ℝ → ℝ) (v : ℝ → Vec) (n : Vec) (a b t : ℝ) :=
  S n (v (a*t)) (segment s v a b t)

theorem signedOrder (n : Vec) (e : Evolution s v H) (h : Derivative H y)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => amplitude s v n a b t/t^3) R (𝓝 (C a b*S n (H 0) y)) := by
  have hl := projectedArea n (scaled (propagatorJets e h) ha) (segmentJets e h ha hb)
  rw [show (a*((a+b)^2-a^2)-b*a^2)/2 = C a b by unfold C; ring] at hl
  exact hl

theorem orderLaw (n : Vec) (e : Evolution s v H) (h : Derivative H y)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => (amplitude s v n a b t)^2/t^6) R (𝓝 ((C a b*S n (H 0) y)^2)) := by
  apply ((signedOrder n e h ha hb).pow 2).congr'
  exact Eventually.of_forall (fun t => by simp only [div_pow, ← pow_mul])


/-- The state and analyser use the same fixed axis, n = B(0). -/
structure StateEquation (B H : ℝ → Vec) : Prop where
  dx : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (B s).x)
    (2*((H t).y*(B t).z - (H t).z*(B t).y)) t
  dy : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (B s).y)
    (2*((H t).z*(B t).x - (H t).x*(B t).z)) t
  dz : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (B s).z)
    (2*((H t).x*(B t).y - (H t).y*(B t).x)) t

def velocity (x n : Vec) : Vec :=
  ⟨2*(cross x n).x,2*(cross x n).y,2*(cross x n).z⟩

def acceleration (x y n : Vec) : Vec :=
  let u := velocity x n
  ⟨2*((cross y n).x+(cross x u).x),
   2*((cross y n).y+(cross x u).y),
   2*((cross y n).z+(cross x u).z)⟩

private theorem centeredJet {x y f u v : ℝ → ℝ} {a b c d : ℝ}
    (dx : HasDerivAt x a 0) (dy : HasDerivAt y b 0)
    (du : HasDerivAt u c 0) (dv : HasDerivAt v d 0)
    (df : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (2*(x t*v t-y t*u t)) t) :
    Jet₂ (fun t => f t - f 0) (2*(x 0*v 0-y 0*u 0))
      (2*((a*v 0-b*u 0)+(x 0*d-y 0*c))) := by
  let q := fun t => 2*(x t*v t-y t*u t)
  have he : HasDerivAt q (2*((a*v 0-b*u 0)+(x 0*d-y 0*c))) 0 := by
    apply (((dx.mul dv).sub (dy.mul du)).const_mul 2).congr_deriv
    ring
  apply jetOfVelocity (q := q) (by simp) _ he
  filter_upwards [df] with t ht
  exact ht.sub_const (f 0)

variable {B : ℝ → Vec}

theorem stateJets (e : StateEquation B H) (h : Derivative H y) :
    Jets3 (displace B) (velocity (H 0) (B 0)) (acceleration (H 0) y (B 0)) 1 1 := by
  have dx := e.dx.self_of_nhds
  have dy := e.dy.self_of_nhds
  have dz := e.dz.self_of_nhds
  constructor <;> simp only [one_mul]
  · exact centeredJet h.dy h.dz dy dz e.dx
  · exact centeredJet h.dz h.dx dz dx e.dy
  · exact centeredJet h.dx h.dy dx dy e.dz

set_option maxHeartbeats 800000 in
theorem precession (n x y : Vec) :
    S n (velocity x n) (acceleration x y n) = 4*n2 n*S n x y + 8*D n x := by
  simp only [S,D,velocity,acceleration,cross,dot,n2]
  ring

def area3 (B : ℝ → Vec) (a b t : ℝ) :=
  S (B 0) (displace B (a*t)) (displace B ((a+b)*t))

theorem areaLaw (e : StateEquation B H) (h : Derivative H y)
    (hn : n2 (B 0) = 1) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => area3 B a b t/t^3) R
      (𝓝 (C a b*(4*S (B 0) (H 0) y+8*D (B 0) (H 0)))) := by
  have j := stateJets e h
  have hl := projectedArea (B 0) (scaled j ha) (scaled j (add_pos ha hb))
  rw [show (a*(a+b)^2-(a+b)*a^2)/2 = C a b by unfold C; ring,
    precession, hn, mul_one] at hl
  exact hl

/-- Subtract the precession bias on the signed readout before squaring. -/
theorem corrected (e : Evolution s v H) (f : StateEquation B H) (h : Derivative H y)
    (hn : n2 (B 0) = 1) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => (amplitude s v (B 0) a b t)^2/t^6 -
       (area3 B a b t/t^3/4 - 2*C a b*D (B 0) (H 0))^2) R (𝓝 0) := by
  have hl := (orderLaw (B 0) e h ha hb).sub
    ((((areaLaw f h hn ha hb).div_const 4).sub_const (2*C a b*D (B 0) (H 0))).pow 2)
  have he (A d : ℝ) : (C a b*A)^2 - (C a b*(4*A+8*d)/4-2*C a b*d)^2 = 0 := by ring
  rw [he] at hl
  exact hl

theorem stationaryGenerator :
    let n : Vec := ⟨0,0,1⟩
    let x : Vec := ⟨1,0,1⟩
    let y : Vec := ⟨0,0,0⟩
    n2 n = 1 ∧ (C 1 1*S n x y)^2 = 0 ∧ C 1 1*(4*S n x y+8*D n x) = 8 := by
  norm_num [n2,C,S,D,dot,cross]


def neg (x : Vec) : Vec := ⟨-x.x,-x.y,-x.z⟩

theorem flipSign (n x y : Vec) :
    S n (neg x) (neg y) = S n x y ∧ D n (neg x) = - D n x := by
  constructor <;> simp only [S,D,neg,n2,dot,cross] <;> ring

/-- A second state preparation with opposite generator jets cancels D.
    This does not assume time reversal of a coupled solution. -/
theorem pairedReadout {H' B' : ℝ → Vec} (e : Evolution s v H)
    (f : StateEquation B H) (h : Derivative H y)
    (f' : StateEquation B' H') (h' : Derivative H' (neg y))
    (hinit : H' 0 = neg (H 0)) (haxis : B' 0 = B 0)
    (hn : n2 (B 0) = 1) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => (amplitude s v (B 0) a b t)^2/t^6 -
       ((area3 B a b t/t^3 + area3 B' a b t/t^3)/8)^2) R (𝓝 0) := by
  have negArea := areaLaw f' h' (haxis.symm ▸ hn) ha hb
  rw [haxis, hinit, (flipSign _ _ _).1, (flipSign (B 0) (H 0) y).2] at negArea
  have hl := (orderLaw (B 0) e h ha hb).sub
    ((((areaLaw f h hn ha hb).add negArea).div_const 8).pow 2)
  have he (A d : ℝ) : (C a b*A)^2 -
    ((C a b*(4*A+8*d)+C a b*(4*A+8*(-d)))/8)^2 = 0 := by ring
  rw [he] at hl
  exact hl

/-- In a clock with dt/ds = k, d²t/ds² = l at zero,
    the pulled-back generator has jets kx and k²y+lx. -/
theorem clockLaw (n x y : Vec) (k l : ℝ) :
    let u : Vec := ⟨k*x.x,k*x.y,k*x.z⟩
    let r : Vec := ⟨k^2*y.x+l*x.x,k^2*y.y+l*x.y,k^2*y.z+l*x.z⟩
    S n u r = k^3*S n x y ∧ D n u = k^3*D n x := by
  constructor <;> simp only [S,D,n2,dot,cross] <;> ring

/-- Specialization with the Y axis. The (x,z) orientation in §17.22.6
    is opposite to the oriented triple product with positive Y. -/
theorem yAxis (m g d p c : ℝ) :
    let n : Vec := ⟨0,1,0⟩
    let x : Vec := ⟨g,0,m⟩
    let y : Vec := ⟨g*p+c*g,g,m*d+c*m⟩
    C 1 1*S n x y = m*g*(p-d) ∧ D n x = 0 := by
  constructor <;> simp only [S,C,D,n2,dot,cross] <;> ring

end
end OrderFamily

#print axioms OrderFamily.orderLaw
#print axioms OrderFamily.corrected
#print axioms OrderFamily.stationaryGenerator
#print axioms OrderFamily.pairedReadout
#print axioms OrderFamily.clockLaw
#print axioms OrderFamily.yAxis

