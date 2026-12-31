import ScaleOrbit

/- Synchronize the residual dilation across any nonempty family of runs.
   Ratios are extra observations between sites, not derived from local jets.
   Backward traversal uses equality in reverse, not a physical return signal. -/
noncomputable section
namespace ScaleNetwork

open FreePhase (Path)
open PhaseResponse (Sig)
open LocalScale (Values observe)
open ScaleOrbit (Run dilate)

structure Family (ι : Type*) where
  path : ι → Path
  clock : ι → Sig
  val : ι → Values
  w : ι → ℝ
  run : ∀ i, Run (path i) (clock i) (val i) (w i)

variable {ι : Type*} {R : ι → ι → Prop} {o : ι} {F G : Family ι}

def Reach (R : ι → ι → Prop) (i j : ι) :=
  Relation.ReflTransGen (fun u v => R u v ∨ R v u) i j

def Connected (R : ι → ι → Prop) (o : ι) := ∀ j, Reach R o j

def Same (F G : Family ι) :=
  ∀ i, observe (F.path i) (F.clock i) = observe (G.path i) (G.clock i)

def Links (R : ι → ι → Prop) (F G : Family ι) :=
  ∀ i j, R i j → (F.val i).Q / (F.val j).Q = (G.val i).Q / (G.val j).Q

def Equivalent (F G : Family ι) (c : ℝ) :=
  0 < c ∧ ∀ i, G.val i = dilate c (F.val i)

def factor (F G : Family ι) (i : ι) := (G.val i).Q / (F.val i).Q

theorem positive (F G : Family ι) (i : ι) : 0 < factor F G i :=
  div_pos (G.run i).qpos (F.run i).qpos

theorem local_factor (same : Same F G) (i : ι) :
    G.val i = dilate (factor F G i) (F.val i) ∧ factor F G i = G.w i / F.w i := by
  have eq := ScaleOrbit.normalized (F.run i) (G.run i) (same i)
  have f : factor F G i = G.w i / F.w i :=
    (div_eq_iff (F.run i).qpos.ne').mpr (congrArg Values.Q eq)
  exact ⟨by rw [f]; exact eq,f⟩

theorem edge (links : Links R F G) {i j : ι} (h : R i j) :
    factor F G i = factor F G j := by
  have e := (div_eq_div_iff (F.run j).qpos.ne' (G.run j).qpos.ne').mp (links i j h)
  exact (div_eq_div_iff (F.run i).qpos.ne' (F.run j).qpos.ne').mpr (e.symm.trans (mul_comm _ _))

theorem transport (links : Links R F G) {i j : ι} (path : Reach R i j) :
    factor F G i = factor F G j := by
  induction path with
  | refl => rfl
  | tail _ h ih =>
    exact ih.trans (h.elim (edge links) (fun e => (edge links e).symm))

theorem invariance {c : ℝ} (h : Equivalent F G c) :
    Same F G ∧ Links R F G := by
  constructor
  · intro i
    rw [ScaleOrbit.readout (F.run i),ScaleOrbit.readout (G.run i),h.2 i]
    exact (LocalScale.same_readings _ _ _ _ _ _ _ _ h.1.ne').symm
  · intro i j _
    rw [h.2 i,h.2 j]
    exact (mul_div_mul_left _ _ h.1.ne').symm

/-- All seven local derivatives and all observed ratios agree exactly
    when one positive dilation acts on every node. -/
theorem complete (conn : Connected R o) :
    Same F G ∧ Links R F G ↔ ∃! c : ℝ, Equivalent F G c := by
  constructor
  · rintro ⟨same,links⟩
    refine ⟨factor F G o,⟨positive F G o,fun j => ?_⟩,?_⟩
    · rw [transport links (conn j)]
      exact (local_factor same j).1
    · intro c h
      exact ((div_eq_iff (F.run o).qpos.ne').mpr
        (show (G.val o).Q = c * (F.val o).Q from congrArg Values.Q (h.2 o))).symm
  · rintro ⟨_,h,_⟩
    exact invariance h

theorem linked (conn : Connected R o) (links : Links R F G) :
    Same F G ↔ ∃! c : ℝ, Equivalent F G c := by
  rw [← complete conn, and_iff_left links]

/-- At every node the inferred coefficient ratio is the same as the
    ratio of the two weights measured at the reference node. -/
theorem common_weight (conn : Connected R o) (links : Links R F G) (same : Same F G)
    (j : ι) : G.val j = dilate (G.w o / F.w o) (F.val j) := by
  rw [← (local_factor same o).2,transport links (conn j)]
  exact (local_factor same j).1

theorem anchored (conn : Connected R o) (links : Links R F G) (same : Same F G)
    (ref : (G.val o).Q = (F.val o).Q ∨ (G.val o).κ = (F.val o).κ ∨ G.w o = F.w o) :
    G.val = F.val ∧ G.w = F.w := by
  have root : factor F G o = 1 := by
    rcases ref with rq|rk|rw'
    · unfold factor
      rw [rq,div_self (F.run o).qpos.ne']
    · apply mul_right_cancel₀ (F.run o).grav.ne'
      rw [one_mul]
      exact (congrArg Values.κ (local_factor same o).1).symm.trans rk
    · rw [(local_factor same o).2,rw',div_self (ScaleOrbit.weight (F.run o)).ne']
  have all : ∀ j, factor F G j = 1 := fun j => (transport links (conn j)).symm.trans root
  constructor
  · funext j
    rw [(local_factor same j).1,all]
    simp [dilate]
  · funext j
    have e := (local_factor same j).2.symm.trans (all j)
    exact (div_eq_one_iff_eq (ScaleOrbit.weight (F.run j)).ne').mp e

end ScaleNetwork
