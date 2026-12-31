import MaxwellXYZ

/-! Any sufficiently regular pair of evolving amplitudes lifts to a
space-dependent solution, pointwise in time. No monochromatic assumption. -/
noncomputable section
namespace WaveLift
open MaxwellXYZ

def pack (a b : ℝ → ℝ) : Field := plane a b

variable (a b p q u v : ℝ → ℝ)

theorem spatial (t x y z : ℝ) (i : Fin 3) :
    pack a b t x y z i =
      e i*(a t*Real.cos (space x y z) + b t*Real.sin (space x y z)) +
      f i*(b t*Real.cos (space x y z) - a t*Real.sin (space x y z)) := rfl

theorem pack_dot (t x y z : ℝ) :
    dot (pack a b t x y z) (pack u v t x y z) = a t*u t + b t*v t :=
  dot_plane _ _ _ _ _ _ _ _

theorem divergence (t x y z : ℝ) : div (pack a b) t x y z = 0 := plane_div a b t x y z

theorem rotation : curl (pack a b) = pack (fun t => 3*a t) (fun t => 3*b t) := plane_curl a b

theorem time (t x y z : ℝ) (ha : HasDerivAt a (p t) t) (hb : HasDerivAt b (q t) t) :
    dT (pack a b) t x y z = pack p q t x y z := by
  funext i
  exact (plane_time _ _ _ _ _ _ _ _ ha hb i).deriv

theorem electric (t x y z : ℝ) (ha : HasDerivAt a (p t) t) (hb : HasDerivAt b (q t) t) :
    -(dT (pack a b) t x y z) = pack (-p) (-q) t x y z := by
  rw [time a b p q t x y z ha hb]
  funext i
  simp only [pack,plane,profile,Pi.neg_apply]
  ring

theorem maxwell (t x y z : ℝ)
    (ha : HasDerivAt a (p t) t) (hb : HasDerivAt b (q t) t)
    (hp : HasDerivAt p (-9*a t - 7*u t) t) (hq : HasDerivAt q (-9*b t - 7*v t) t) :
    div (pack (-p) (-q)) t x y z = 0 ∧ div (curl (pack a b)) t x y z = 0 ∧
    curl (pack (-p) (-q)) t x y z + dT (curl (pack a b)) t x y z = 0 ∧
    curl (curl (pack a b)) t x y z - dT (pack (-p) (-q)) t x y z =
      pack (fun s => -7*u s) (fun s => -7*v s) t x y z ∧
    div (pack (fun s => -7*u s) (fun s => -7*v s)) t x y z = 0 := by
  rw [rotation,rotation,rotation]
  refine ⟨divergence _ _ _ _ _ _,divergence _ _ _ _ _ _,?_,?_,divergence _ _ _ _ _ _⟩
  · rw [time _ _ (fun s => 3*p s) (fun s => 3*q s) t x y z (ha.const_mul 3) (hb.const_mul 3)]
    funext i
    simp only [Pi.add_apply,Pi.zero_apply,Pi.neg_apply,pack,plane,profile]
    ring
  · rw [time _ _ (fun s => -(-9*a s - 7*u s)) (fun s => -(-9*b s - 7*v s))
      t x y z hp.neg hq.neg]
    funext i
    simp only [Pi.sub_apply,pack,plane,profile]
    ring

/-- Power density in units where c and the field constants are one. -/
theorem power (t x y z : ℝ) :
    dot (pack (-p) (-q) t x y z)
      (pack (fun s => -7*u s) (fun s => -7*v s) t x y z) = 7*(p t*u t + q t*v t) := by
  rw [pack_dot]
  simp only [Pi.neg_apply]
  ring

theorem source_size (t x y z : ℝ) :
    let j := pack (fun s => -7*u s) (fun s => -7*v s)
    dot (j t x y z) (j t x y z) = 49*((u t)^2 + (v t)^2) := by
  dsimp only
  rw [pack_dot]
  ring

theorem source_rate (t x y z u' v' : ℝ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    let j := pack (fun s => -7*u s) (fun s => -7*v s)
    HasDerivAt (fun s => dot (j s x y z) (j s x y z)) (98*(u t*u'+v t*v')) t := by
  dsimp only
  simp_rw [source_size]
  convert (((hu.mul hu).add (hv.mul hv)).const_mul 49) using 1
  · funext r
    simp only [Pi.add_apply,Pi.mul_apply,pow_two]
  · ring

theorem field_energy (t x y z : ℝ) :
    (dot (pack (-p) (-q) t x y z) (pack (-p) (-q) t x y z) +
      dot (curl (pack a b) t x y z) (curl (pack a b) t x y z))/2 =
    ((p t)^2 + (q t)^2 + 9*((a t)^2 + (b t)^2))/2 := by
  rw [rotation,pack_dot,pack_dot]
  simp only [Pi.neg_apply]
  ring

theorem field_work (t x y z : ℝ)
    (ha : HasDerivAt a (p t) t) (hb : HasDerivAt b (q t) t)
    (hp : HasDerivAt p (-9*a t - 7*u t) t) (hq : HasDerivAt q (-9*b t - 7*v t) t) :
    let e' := pack (-p) (-q)
    let b' := curl (pack a b)
    let j := pack (fun s => -7*u s) (fun s => -7*v s)
    HasDerivAt (fun s => (dot (e' s x y z) (e' s x y z) + dot (b' s x y z) (b' s x y z))/2)
      (- dot (e' t x y z) (j t x y z)) t := by
  dsimp only
  simp_rw [field_energy,power]
  convert (((hp.mul hp).add (hq.mul hq)).add
    (((ha.mul ha).add (hb.mul hb)).const_mul 9)).div_const 2 using 1
  · funext r
    simp only [Pi.add_apply,Pi.mul_apply,pow_two]
  · ring

end WaveLift
