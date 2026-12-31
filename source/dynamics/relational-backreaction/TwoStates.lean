import EinsteinFlow

/-! Two normalized initial states with equal total energy, common
electromagnetic data and a common expanding geometry to first order.
The pressures and the second derivatives of the scale differ. -/
noncomputable section
namespace TwoStates
open GravityFlow Backreaction EinsteinFlow Set
open Qubit (E ket X Y Z X_apply Y_apply Z_apply ket_zero ket_one inner_pair)
open scoped InnerProductSpace Topology

def spin (c : Bool) : E := if c then ket 1 0 else ket (3/5) (4/5)
def start (c : Bool) (l : ℝ) : State := (((8/21,0),(0,0),spin c),(1,l))
def expansion (κ : ℝ) := Real.sqrt (4 * κ * (130/49))
def polarization (c : Bool) : ℝ := if c then 1 else -7/25

theorem initial (g : Path) {c : Bool} {l : ℝ} (hi : g 0 = start c l) :
    mass g 0 = 1 ∧ u g 0 = (if c then 0 else 24/25) ∧ v g 0 = 0 ∧
    z g 0 = polarization c := by
  simp only [mass,u,v,z,ψ,hi,start,inner_pair]
  cases c <;> norm_num [spin,polarization,X_apply,Y_apply,Z_apply,ket_zero,ket_one,
    Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem values (g : Path) {c : Bool} {l : ℝ} (hi : g 0 = start c l) :
    scale g 0 = 1 ∧ speed g 0 = l ∧ light g 0 = 32/49 ∧ matter g 0 = 2 ∧
    rho g 0 = 12*(130/49) ∧ pressure g 0 = 4*(32/49 + (if c then 0 else 64/25)) := by
  obtain ⟨_,hu,hv,hz⟩ := initial g hi
  cases c <;> norm_num [rho,pressure,light,matter,hu,hv,hz,polarization,scale,speed,a,b,p,q,hi,start]

/-- Every equation holds on the same open interval, including all tensor
components at every spatial point, without requiring positive power. -/
structure OnInterval (κ : ℝ) (g : Path) (ε : ℝ) : Prop where
  positive : 0 < ε
  flow : ∀ t ∈ Ioo (-ε) ε, Flow κ g t
  radius : ∀ t ∈ Ioo (-ε) ε, 0 < scale g t
  normalized : ∀ t ∈ Ioo (-ε) ε, ‖ψ g t‖ = 1
  friedmann : ∀ t ∈ Ioo (-ε) ε, constraint g t κ = 0
  tensor : ∀ P : RelEinstein.X, P 0 ∈ Ioo (-ε) ε →
    ∀ i, Geometry.einsteinTensor (scale g) P i = κ * source g P i
  conserved : ∀ P : RelEinstein.X, P 0 ∈ Ioo (-ε) ε →
    ∀ j, Geometry.divergence (scale g) (source g) P j = 0

theorem branch (κ : ℝ) (hκ : 0 < κ) (c : Bool) :
    ∃ (g : Path) (ε : ℝ), g 0 = start c (expansion κ) ∧ OnInterval κ g ε := by
  obtain ⟨g,δ,hδ,hi,h⟩ := local_flow κ (start c (expansion κ))
  obtain ⟨r,l,L,M,_,_⟩ := values g hi
  have H := h 0 ⟨neg_lt_zero.mpr hδ,hδ⟩
  have nh : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-δ) δ ∧ 0 < scale g t :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-δ) δ from Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ).and
      (H.dr.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < _ from by rw [r]; norm_num)))
  obtain ⟨ε,hε,win⟩ := Metric.mem_nhds_iff.mp nh
  have ok (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : t ∈ Ioo (-δ) δ ∧ 0 < scale g t :=
    win (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
  have hc (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : constraint g t κ = 0 := by
    rw [constant_on t hδ (fun s hs => constraint_rate g s (h s hs)) (ok t ht).1]
    unfold constraint
    rw [L,M,l,expansion,Real.sq_sqrt (by positivity)]
    ring
  refine ⟨g,ε,hi,hε,fun t ht => h t (ok t ht).1,fun t ht => (ok t ht).2,?_,hc,?_,?_⟩
  · intro t ht
    have eq := constant_on t hδ (fun s hs => mass_rate g s (h s hs)) (ok t ht).1
    rw [(initial g hi).1] at eq
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact eq
  · intro P ht
    have env : ∀ᶠ t in 𝓝 (P 0), t ∈ Ioo (-δ) δ := isOpen_Ioo.mem_nhds (ok _ ht).1
    exact (reduction g P κ _ (ok _ ht).2 (env.mono fun t hs => (h t hs).dr)
      (h _ (ok _ ht).1).dl).mpr ⟨hc _ ht,rfl⟩
  · intro P ht
    exact conservation g P (h _ (ok _ ht).1) (ok _ ht).2

theorem restrict {κ ε η : ℝ} {g : Path} (s : OnInterval κ g ε)
    (hη : 0 < η) (he : η ≤ ε) : OnInterval κ g η := by
  have sub : Ioo (-η) η ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg he) he
  exact ⟨hη,fun t ht => s.flow t (sub ht),fun t ht => s.radius t (sub ht),
    fun t ht => s.normalized t (sub ht),fun t ht => s.friedmann t (sub ht),
    fun P ht => s.tensor P (sub ht),fun P ht => s.conserved P (sub ht)⟩

theorem acceleration {κ ε : ℝ} {g : Path} {c : Bool} (s : OnInterval κ g ε)
    (hi : g 0 = start c (expansion κ)) :
    deriv (deriv (scale g)) 0 = 4 * κ * polarization c := by
  have ht : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr s.positive,s.positive⟩
  have he : deriv (scale g) =ᶠ[𝓝 (0:ℝ)] speed g :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-ε) ε from isOpen_Ioo.mem_nhds ht).mono
      fun t h => (s.flow t h).dr.deriv
  rw [((s.flow 0 ht).dl.congr_of_eventuallyEq he).deriv,(initial g hi).2.2.2]

/-- The preparations agree in the electromagnetic coordinates, geometric
Cauchy data and total energy. They differ in pressure and in the sign
of the second derivative with respect to conformal time. -/
structure Contrast (κ : ℝ) (g f : Path) (ε : ℝ) : Prop where
  first : OnInterval κ g ε
  second : OnInterval κ f ε
  first_data : g 0 = start true (expansion κ)
  second_data : f 0 = start false (expansion κ)
  same_fields : (a g 0,b g 0,p g 0,q g 0) = (a f 0,b f 0,p f 0,q f 0)
  same_geometry : scale g 0 = scale f 0 ∧ speed g 0 = speed f 0
  same_energy : rho g 0 = rho f 0
  different_states : z g 0 = 1 ∧ z f 0 = -7/25
  distinct_pressures : pressure g 0 < pressure f 0
  response : deriv (deriv (scale g)) 0 = 4*κ ∧ deriv (deriv (scale f)) 0 = -28*κ/25
  opposite : 0 < deriv (deriv (scale g)) 0 ∧ deriv (deriv (scale f)) 0 < 0
  same_time : ∀ P : RelEinstein.X, P 0 = 0 →
    Geometry.einsteinTensor (scale g) P (0,0) = Geometry.einsteinTensor (scale f) P (0,0)
  distinct_space : ∀ P : RelEinstein.X, P 0 = 0 → ∀ i : Fin 4, i ≠ 0 →
    Geometry.einsteinTensor (scale g) P (i,i) < Geometry.einsteinTensor (scale f) P (i,i)

theorem two_states (κ : ℝ) (hκ : 0 < κ) :
    ∃ (g f : Path) (ε : ℝ), Contrast κ g f ε := by
  obtain ⟨g,δ,hg,sg⟩ := branch κ hκ true
  obtain ⟨f,η,hf,sf⟩ := branch κ hκ false
  have pos := lt_min sg.positive sf.positive
  have G := restrict sg pos (min_le_left δ η)
  have H := restrict sf pos (min_le_right δ η)
  obtain ⟨rg,lg,_,_,eg,pg⟩ := values g hg
  obtain ⟨rf,lf,_,_,ef,pf⟩ := values f hf
  have dp : pressure g 0 < pressure f 0 := by rw [pg,pf]; norm_num
  have ag : deriv (deriv (scale g)) 0 = 4*κ := by rw [acceleration G hg]; simp [polarization]
  have af : deriv (deriv (scale f)) 0 = -28*κ/25 := by
    rw [acceleration H hf]
    norm_num [polarization]
    ring
  have zero {t : ℝ} (ht : t = 0) : t ∈ Ioo (-(min δ η)) (min δ η) :=
    ht.symm ▸ (show (0:ℝ) ∈ Ioo (-(min δ η)) (min δ η) from ⟨neg_lt_zero.mpr pos,pos⟩)
  refine ⟨g,f,min δ η,G,H,hg,hf,?_,⟨rg.trans rf.symm,lg.trans lf.symm⟩,eg.trans ef.symm,
    ⟨(initial g hg).2.2.2,(initial f hf).2.2.2⟩,dp,⟨ag,af⟩,?_,?_,?_⟩
  · simp [a,b,p,q,hg,hf,start]
  · rw [ag,af]
    constructor <;> linarith
  · intro P ht
    rw [G.tensor P (zero ht),H.tensor P (zero ht)]
    simp [source,Geometry.total,Geometry.source,ht,rg,rf,eg,ef]
  · intro P ht i hi
    rw [G.tensor P (zero ht),H.tensor P (zero ht)]
    simpa [source,Geometry.total,Geometry.source,ht,rg,rf,hi] using mul_lt_mul_of_pos_left dp hκ

end TwoStates
