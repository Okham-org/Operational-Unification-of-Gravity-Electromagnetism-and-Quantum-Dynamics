import MaxwellXYZ

/-! Independent helical sectors in 3+1 dimensions. The longitudinal axis
is d = 0,1,2 for X,Y,Z respectively. The two remaining axes are taken in
cyclic order. Spatial and time derivatives use MaxwellXYZ coordinate
derivatives. All time hypotheses are local at t. -/
noncomputable section
namespace Sectors
open MaxwellXYZ

def k (b : Bool) : ℝ := if b then 3 else -3
def radial (d : Fin 3) (X Y Z : ℝ) : ℝ := ![X,Y,Z] d
def phase (d : Fin 3) (b : Bool) (h X Y Z : ℝ) := k b * radial d X Y Z + h
def frame (d : Fin 3) (a c : ℝ) : V := ![![0,a,c], ![c,0,a], ![a,c,0]] d
def fstV (d : Fin 3) (w : V) := w (![1,2,0] d)
def sndV (d : Fin 3) (w : V) := w (![2,0,1] d)

theorem fst_frame (d : Fin 3) (a c : ℝ) : fstV d (frame d a c) = a := by
  fin_cases d <;> rfl
theorem snd_frame (d : Fin 3) (a c : ℝ) : sndV d (frame d a c) = c := by
  fin_cases d <;> rfl

attribute [simp] fst_frame snd_frame

variable (d : Fin 3) (b : Bool) (h : ℝ)
def U (a c r : ℝ) := a * Real.cos (k b * r + h) + c * Real.sin (k b * r + h)
def W (a c r : ℝ) := c * Real.cos (k b * r + h) - a * Real.sin (k b * r + h)

def pack (x y : ℝ → ℝ) : Field := fun t X Y Z =>
  frame d (U b h (x t) (y t) (radial d X Y Z)) (W b h (x t) (y t) (radial d X Y Z))

def A (x y : ℝ → ℝ) := pack d b h x y
def E (p q : ℝ → ℝ) := pack d b h (-p) (-q)
def B (x y : ℝ → ℝ) := pack d b h (fun t => k b * x t) (fun t => k b * y t)
def J (u v : ℝ → ℝ) := pack d b h (fun t => -7 * u t) (fun t => -7 * v t)

theorem spaceU (a c r : ℝ) : deriv (U b h a c) r = k b * W b h a c r := by
  have hd := ((hasDerivAt_id' r).const_mul (k b)).add_const h
  have hu : HasDerivAt (U b h a c) (k b * W b h a c r) r := by
    convert (hd.cos.const_mul a).add (hd.sin.const_mul c) using 1
    · rfl
    · unfold W
      ring
  exact hu.deriv

theorem spaceW (a c r : ℝ) : deriv (W b h a c) r = -(k b * U b h a c r) := by
  have hd := ((hasDerivAt_id' r).const_mul (k b)).add_const h
  have hw : HasDerivAt (W b h a c) (-(k b * U b h a c r)) r := by
    convert (hd.cos.const_mul c).sub (hd.sin.const_mul a) using 1
    · rfl
    · unfold U
      ring
  exact hw.deriv

variable (x y p q u v : ℝ → ℝ)

theorem divergence (t X Y Z : ℝ) : div (pack d b h x y) t X Y Z = 0 := by
  fin_cases d <;> simp [div,pack,frame,radial,dX,dY,dZ]

theorem rotation : curl (pack d b h x y) =
    pack d b h (fun t => k b * x t) (fun t => k b * y t) := by
  funext t X Y Z i
  fin_cases d <;> fin_cases i <;>
    simp [curl,dX,dY,dZ,pack,frame,radial,spaceU,spaceW] <;> simp only [U,W] <;> ring

theorem time (t X Y Z : ℝ) (hx : HasDerivAt x (p t) t) (hy : HasDerivAt y (q t) t) :
    dT (pack d b h x y) t X Y Z = pack d b h p q t X Y Z := by
  have hu (r : ℝ) : deriv (fun s => U b h (x s) (y s) r) t = U b h (p t) (q t) r :=
    ((hx.mul_const _).add (hy.mul_const _)).deriv
  have hw (r : ℝ) : deriv (fun s => W b h (x s) (y s) r) t = W b h (p t) (q t) r :=
    ((hy.mul_const _).sub (hx.mul_const _)).deriv
  funext i
  fin_cases d <;> fin_cases i <;> simp [dT,pack,frame,hu,hw]

theorem magnetic : curl (A d b h x y) = B d b h x y := rotation d b h x y

theorem electric (t X Y Z : ℝ) (hx : HasDerivAt x (p t) t) (hy : HasDerivAt y (q t) t) :
    -(dT (A d b h x y) t X Y Z) = E d b h p q t X Y Z := by
  rw [A,time d b h x y p q t X Y Z hx hy]
  funext i
  fin_cases d <;> fin_cases i <;> simp [pack,E,frame,U,W] <;> ring

theorem maxwell (t X Y Z : ℝ)
    (hx : HasDerivAt x (p t) t) (hy : HasDerivAt y (q t) t)
    (hp : HasDerivAt p (-9 * x t - 7 * u t) t) (hq : HasDerivAt q (-9 * y t - 7 * v t) t) :
    div (E d b h p q) t X Y Z = 0 ∧ div (B d b h x y) t X Y Z = 0 ∧
    curl (E d b h p q) t X Y Z + dT (B d b h x y) t X Y Z = 0 ∧
    curl (B d b h x y) t X Y Z - dT (E d b h p q) t X Y Z = J d b h u v t X Y Z ∧
    div (J d b h u v) t X Y Z = 0 := by
  unfold E B J
  rw [rotation,rotation]
  refine ⟨divergence _ _ _ _ _ _ _ _ _, divergence _ _ _ _ _ _ _ _ _, ?_, ?_,
    divergence _ _ _ _ _ _ _ _ _⟩
  · rw [time d b h _ _ (fun s => k b * p s) (fun s => k b * q s)
      t X Y Z (hx.const_mul _) (hy.const_mul _)]
    funext i
    fin_cases d <;> fin_cases i <;> simp [pack,frame,U,W] <;> ring
  · rw [time d b h _ _ (fun s => -(-9 * x s - 7 * u s)) (fun s => -(-9 * y s - 7 * v s))
      t X Y Z hp.neg hq.neg]
    have hk (a : ℝ) : k b * (k b * a) = 9 * a := by cases b <;> norm_num [k] <;> ring
    funext i
    fin_cases d <;> fin_cases i <;> simp [pack,frame,U,W,hk] <;> ring

end Sectors
