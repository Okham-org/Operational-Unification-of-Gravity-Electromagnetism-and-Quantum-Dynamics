import Unified
import Principios.Records

/-! A necessary and sufficient instantaneous record for the derivative of
the source, and a pair of genuine local solutions hiding opposite trends. -/
noncomputable section
namespace Readout
open SourceODE Feedback Set
open Qubit (ket ket_zero ket_one inner_pair X_apply Y_apply Z_apply)
open MaxwellXYZ (dot)
open scoped InnerProductSpace

def shift (a b u v z : ℝ) : ℝ × ℝ :=
  (14*b*z - 4*v, 4*u - 14*a*z)

/-- Read the two transverse derivatives given the field and the current.
At zero potential the instantaneous response loses sensitivity to z. -/
theorem hidden_iff (a b u v z w : ℝ) :
    shift a b u v z = shift a b u v w ↔ z = w ∨ (a = 0 ∧ b = 0) := by
  simp only [shift,Prod.mk.injEq]
  constructor
  · rintro ⟨hx,hy⟩
    by_cases h : z = w
    · exact Or.inl h
    · have h1 : a * (z-w) = 0 := by linarith
      have h2 : b * (z-w) = 0 := by linarith
      exact Or.inr ⟨(mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr h),
        (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h)⟩
  · rintro (rfl|⟨rfl,rfl⟩) <;> simp

variable {Hist R : Type*}

theorem sufficiency (r : Hist → R) (a b u v z : Hist → ℝ)
    (visible : ∀ i j, r i = r j → a i = a j ∧ b i = b j ∧ u i = u j ∧ v i = v j) :
    (∃ read : R → ℝ × ℝ, ∀ i, read (r i) = shift (a i) (b i) (u i) (v i) (z i)) ↔
      ∀ i j, r i = r j → z i = z j ∨ a i = 0 ∧ b i = 0 := by
  rw [Principios.totalReadout_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  apply forall_congr'
  intro h
  obtain ⟨ha,hb,hu,hv⟩ := visible i j h
  rw [← ha,← hb,← hu,← hv,hidden_iff]

theorem on_shell (g : Path) (t : ℝ) (h : Flow g t) :
    (deriv (u g) t,deriv (v g) t) = shift (a g t) (b g t) (u g t) (v g t) (z g t) := by
  rw [(rotation g t h).1.deriv,(rotation g t h).2.1.deriv]
  rfl

theorem energy_reads_z (g : Path) (t : ℝ) :
    z g t = (matter g t - 7*(a g t*u g t + b g t*v g t))/2 := by
  unfold matter
  ring

def other : State := ((1,0),(0,1),ket (4/5) (3*Complex.I/5))

theorem reverse_initial (g : Path) (hi : g 0 = other) :
    mass g 0 = 1 ∧ u g 0 = 0 ∧ v g 0 = 24/25 ∧ z g 0 = 7/25 := by
  simp only [mass,u,v,z,ψ,hi,other,inner_pair]
  norm_num [X_apply,Y_apply,Z_apply,ket_zero,ket_one,
    Complex.div_re,Complex.div_im,Complex.normSq_apply]

def physical (g : Path) : Prop :=
  mass g 0 = 1 ∧ ∃ δ > (0:ℝ), ∀ t ∈ Ioo (-δ) δ, Flow g t

theorem same_record_opposite_rates :
    ∃ g k : Path, physical g ∧ physical k ∧
      (∀ X Y Z : ℝ, Unified.potential g 0 X Y Z = Unified.potential k 0 X Y Z ∧
        Unified.electricField g 0 X Y Z = Unified.electricField k 0 X Y Z ∧
        Unified.magneticField g 0 X Y Z = Unified.magneticField k 0 X Y Z ∧
        Unified.currentField g 0 X Y Z = Unified.currentField k 0 X Y Z ∧
        deriv (Unified.sourceSq g X Y Z) 0 = 230496/625 ∧
        deriv (Unified.sourceSq k X Y Z) 0 = -230496/625) := by
  obtain ⟨g,δ,hδ,hi,hg⟩ := local_flow start
  obtain ⟨k,ε,hε,hj,hk⟩ := local_flow other
  obtain ⟨mg,ug,vg,_⟩ := initial g hi
  obtain ⟨mk,uk,vk,zk⟩ := reverse_initial k hj
  refine ⟨g,k,⟨mg,δ,hδ,hg⟩,⟨mk,ε,hε,hk⟩,?_⟩
  intro X Y Z
  have G := hg 0 ⟨neg_lt_zero.mpr hδ,hδ⟩
  have K := hk 0 ⟨neg_lt_zero.mpr hε,hε⟩
  have rev : growth k 0 = -230496/625 := by
    norm_num [growth,du,dv,uk,vk,zk,a,b,hj,other]
  rw [Unified.source_sq_eq,Unified.source_sq_eq,(intensity_rate g 0 G).deriv,
    (intensity_rate k 0 K).deriv,rev,(rates g hi).2.1,Unified.current_eq,Unified.current_eq]
  unfold Unified.magneticField Unified.potential
  rw [WaveLift.rotation,WaveLift.rotation]
  simp only [Unified.electricField,WaveLift.pack,MaxwellXYZ.plane,Pi.neg_apply,
    a,b,p,q,hi,hj,start,other,ug,vg,uk,vk,and_self]

/-- Endpoints and signed energy transfers, including the two integer
identities left inconclusive by the bounded search. -/
theorem cancellation (f m w a b c : ℝ) :
    f-w+(m+w)=f+m ∧ a+b-(a+c)=b-c := by constructor <;> ring

end Readout
