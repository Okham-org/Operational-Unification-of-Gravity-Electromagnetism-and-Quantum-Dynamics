import Latitude
import SpinPhase
import ActionDensity

/- Test representative independence on normalized paths. The actual
   matter action is used. Physical rephasing, sector independence and
   the absence of compensating terms are additional assumptions. -/
noncomputable section
namespace ProjectiveWeight
open SpinPhase

variable {A ħ V T ε G χ c s : ℝ} {N : ℕ}

def Returns (A ħ s : ℝ) :=
  phase ((-A*(s*(2*Real.pi)))/ħ) = phase 0

theorem return_iff : Returns A ħ s ↔ ∃ z : ℤ, A/ħ*s = (z:ℝ) := by
  rw [Returns,closed_iff,sub_zero]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨-z,?_⟩
    push_cast
    apply mul_right_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
    rw [neg_mul,← h]
    ring
  · rintro ⟨z,h⟩
    refine ⟨-z,?_⟩
    push_cast
    rw [← h]
    ring

theorem offset (B : ℝ) :
    phase ((B-A*(s*(2*Real.pi)))/ħ) = phase (B/ħ) ↔ Returns A ħ s := by
  rw [closed_iff,Returns,closed_iff]
  apply exists_congr
  intro z
  rw [sub_zero,show (B-A*(s*(2*Real.pi)))/ħ-B/ħ = -A*(s*(2*Real.pi))/ħ by ring]

theorem once (ha : 0 < A) (hh : 0 < ħ) :
    Returns A ħ 1 ↔ ∃ N : ℕ, 0 < N ∧ A = ħ*N := by
  rw [return_iff,mul_one]
  constructor
  · rintro ⟨z,hz⟩
    have zp : (0:ℝ) < (z:ℝ) := hz ▸ div_pos ha hh
    have zo : 0 < z := by exact_mod_cast zp
    have nz : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg zo.le
    refine ⟨z.toNat,by omega,?_⟩
    rw [nz,←hz]; field_simp
  · rintro ⟨n,_,h⟩
    refine ⟨n,?_⟩
    push_cast
    rw [h]; field_simp

theorem any_turn (hh : 0 < ħ) (h : A = ħ*N) (z : ℤ) :
    Returns A ħ z := by
  rw [return_iff]
  refine ⟨(N:ℤ)*z,?_⟩
  push_cast
  rw [h]; field_simp

def Descends (q : ℝ → RelEinstein.Tensor) (X Y : ℝ → ℝ) (ψ : ℝ → Qubit.E)
    (A ħ : ℝ) :=
  ∀ θ Ω : ℝ → ℝ, (∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt θ (Ω t) t) →
    IntervalIntegrable Ω MeasureTheory.volume 0 1 →
    phase (θ 1) = phase (θ 0) →
    phase (action q X Y A 0 1 (lift θ ψ)/ħ) = phase (action q X Y A 0 1 ψ/ħ)

/-- Any one admissible history is sufficient, since a unit rephasing
    is among the tests. These are off-shell histories. -/
theorem quantization (q : ℝ → RelEinstein.Tensor) (X Y : ℝ → ℝ) (ψ : ℝ → Qubit.E)
    (ha : 0 < A) (hh : 0 < ħ)
    (hψ : ∀ t ∈ Set.uIcc (0:ℝ) 1, DifferentiableAt ℝ ψ t)
    (hv : ∀ t ∈ Set.uIcc (0:ℝ) 1, ‖ψ t‖ = 1)
    (hi : IntervalIntegrable (lag q X Y ψ) MeasureTheory.volume 0 1) :
    Descends q X Y ψ A ħ ↔ ∃ N : ℕ, 0 < N ∧ A = ħ*N := by
  constructor
  · intro test
    have turnD : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt turn (2*Real.pi) t := by
      intro t _
      have d := (hasDerivAt_id' t).mul_const (2*Real.pi)
      rw [one_mul] at d
      exact d
    have h := test turn (fun _ => 2*Real.pi) turnD intervalIntegrable_const
      (by simp [turn,phase,Complex.exp_two_pi_mul_I])
    rw [(one_turn q X Y A hψ hv hi).2.2] at h
    apply (once ha hh).mp
    apply (offset (action q X Y A 0 1 ψ)).mp
    simpa only [one_mul] using h
  · rintro ⟨n,_,hn⟩ θ Ω hd hi' hend
    obtain ⟨z,hz⟩ := closed_action q X Y A hψ hv hd hi' hi hend
    rw [hz,offset]
    exact any_turn hh hn z

/-- If only a simultaneous turn of all 12 identical sectors is allowed,
    the coefficient per sector need not be an integer in action units. -/
theorem diagonal (hh : 0 < ħ) :
    (∀ n : ℤ, Returns (12*(ħ/12)) ħ n) ∧ ¬ Returns (ħ/12) ħ 1 := by
  constructor
  · exact any_turn (N:=1) hh (by push_cast; ring)
  · intro h
    obtain ⟨n,hp,hn⟩ := (once (by positivity) hh).mp h
    have n1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_left n1 hh.le]

/-- It is inconsistent to require this unit test independently for
    every positive real subvolume at one fixed positive density. -/
theorem subdivision (hh : 0 < ħ) (he : 0 < ε) :
    ¬ ∀ V : ℝ, 0 < V → Returns (ε*V) ħ 1 := by
  intro allV
  have v := allV (ħ/(12*ε)) (by positivity)
  rw [show ε*(ħ/(12*ε))=ħ/12 by field_simp] at v
  exact (diagonal hh).2 v

def First (A ħ s : ℝ) :=
  0 < s ∧ Returns A ħ s ∧ ∀ t : ℝ, 0 < t → Returns A ħ t → s ≤ t

theorem first_iff (hh : 0 < ħ) (h : A = ħ*N) (hn : 0 < N) :
    First A ħ s ↔ s = 1/(N:ℝ) := by
  have pp : (0:ℝ) < N := by exact_mod_cast hn
  have u : A/ħ = (N:ℝ) := by rw [h]; field_simp
  have one : First A ħ (1/(N:ℝ)) := by
    refine ⟨by positivity,return_iff.mpr ⟨1,by rw [u];push_cast;field_simp⟩,?_⟩
    intro t ht r
    obtain ⟨z,hz⟩ := return_iff.mp r
    rw [u] at hz
    have zp : (0:ℝ) < (z:ℝ) := hz ▸ mul_pos pp ht
    have z1 : (1:ℤ) ≤ z := by exact_mod_cast zp
    rw [div_le_iff₀ pp,mul_comm, hz]
    exact_mod_cast z1
  constructor
  · intro f
    exact le_antisymm (f.2.2 _ one.1 one.2.1) (one.2.2 _ f.1 f.2.1)
  · rintro rfl; exact one

/-- An ideal relative phase scan rather than a postulated count change.
    Its transfer to measured phases needs a physical protocol. -/
theorem calibrate (hh : 0 < ħ) (he : 0 < ε) (hv : 0 < V) (ht : 0 < T)
    (unit : Returns (ε*V) ħ 1) (read : First (ε*V) ħ s) :
    ε*T = ħ*T/(V*s) ∧
    (NewtonBridge.fit c G (ε*T) χ ↔ G = c^2*χ*V*s/(8*Real.pi*ħ*T)) := by
  obtain ⟨N,hn,hN⟩ := (once (mul_pos he hv) hh).mp unit
  rw [(first_iff hh hN hn).mp read]
  have e := ActionDensity.density hv hN T
  rw [e,ActionDensity.signal_iff hh ht hv,ActionDensity.signal,ActionDensity.weight]
  constructor
  · field_simp
  · field_simp
    constructor <;> intro t <;> linarith only [t]


/-- Conditional interpretation of the latitude circuit. The residual
    action R must cancel independently. This is not a Schrödinger phase. -/
theorem scan {S R : ℝ} (hs : 0 ≤ s) (cancel : S = Latitude.action A s + R) :
    phase (S/ħ) = phase (R/ħ) ↔ Returns A ħ s := by
  have eq := Latitude.isolated hs cancel
  rw [show S = R - A * (s*(2*Real.pi)) by linarith only [eq],offset]

/-- Demanding no earlier return in a complete relative-phase scan selects
    the unit coefficient, an extra input not implied by loop consistency. -/
theorem primitive (hh : 0 < ħ) (ha : 0 < A) :
    First A ħ 1 ↔ A = ħ := by
  constructor
  · intro h
    obtain ⟨n,hn,eq⟩ := (once ha hh).mp h.2.1
    have e := (first_iff hh eq hn).mp h
    have e1 : (n:ℝ) = 1 := by
      have aux := (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mp e
      simpa using aux
    rw [eq,e1,mul_one]
  · intro eq
    exact (first_iff (N:=1) hh (by simpa using eq) (by decide)).mpr (by simp)

/-- Sampling equally spaced phases without a prior bound does not
    establish the first return: N and N+M agree at every j/M. -/
theorem sampled {M : ℕ} (hm : 0 < M) (j N : ℕ) :
    phase (-(N:ℝ)*((j:ℝ)/M)*(2*Real.pi)) =
    phase (-((N+M:ℕ):ℝ)*((j:ℝ)/M)*(2*Real.pi)) := by
  apply (closed_iff _ _).mpr
  refine ⟨j,?_⟩
  push_cast
  field_simp
  ring

end ProjectiveWeight
