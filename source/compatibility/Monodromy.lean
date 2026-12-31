import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Abel

/-!
Scalar monodromy in turns.  Characters are algebraic, with discrete source.
A measured reference fixes the restriction to A, and the local comparisons
test relation subgroups K i.  We ask which additional relations are forced
for EVERY admissible phase assignment before imposing the physical quotient.
-/
noncomputable section
namespace AnchorMonodromy

abbrev Phase := AddCircle (1 : ℝ)

def rationalTurns : AddCircle (1 : ℚ) →+ Phase :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Rat.castHom ℝ).toAddMonoidHom) (by
        rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
        change (((1 : ℚ) : ℝ) : Phase) = 0
        rw [Rat.cast_one, AddCircle.coe_eq_zero_iff]
        exact ⟨1, one_zsmul _⟩)

theorem rationalTurns_zero {x : AddCircle (1 : ℚ)} (h : rationalTurns x = 0) : x = 0 := by
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
  change ((q : ℝ) : Phase) = 0 at h
  change (q : AddCircle (1 : ℚ)) = 0
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  refine (AddCircle.coe_eq_zero_iff _).mpr ⟨z,Rat.cast_injective (α := ℝ) ?_⟩
  simpa only [zsmul_one, Rat.cast_intCast] using hz

variable {H : Type*} [AddCommGroup H] {ι : Type*}

theorem separates (S : AddSubgroup H) {x : H} (hx : x ∉ S) :
    ∃ c : H →+ Phase, S ≤ c.ker ∧ c x ≠ 0 := by
  have hn : (QuotientAddGroup.mk' S) x ≠ 0 :=
    fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨f,hf⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hn
  let g : (H ⧸ S) →+ AddCircle (1 : ℚ) := f
  refine ⟨(rationalTurns.comp g).comp (QuotientAddGroup.mk' S),?_,
    fun hc => hf (rationalTurns_zero hc)⟩
  intro z hz
  have h : QuotientAddGroup.mk' S z = 0 := (QuotientAddGroup.eq_zero_iff z).mpr hz
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, h, map_zero]

def locallyFits (K : ι → AddSubgroup H) (f : H →+ Phase) : Prop :=
  ∀ i, K i ≤ f.ker

def anchored (A : AddSubgroup H) (θ f : H →+ Phase) : Prop :=
  ∀ a ∈ A, f a = θ a

def held (A : AddSubgroup H) (K : ι → AddSubgroup H) := A ⊔ iSup K

theorem forced_iff (A : AddSubgroup H) (K : ι → AddSubgroup H) (θ : H →+ Phase)
    (hθ : locallyFits K θ) (x : H) :
    (∀ f : H →+ Phase, anchored A θ f → locallyFits K f → f x = θ x) ↔ x ∈ held A K := by
  constructor
  · intro test
    by_contra hx
    obtain ⟨c,hc,hn⟩ := separates (held A K) hx
    have hA : anchored A θ (θ + c) := by
      intro a ha
      rw [add_apply, AddMonoidHom.mem_ker.mp (hc (AddSubgroup.mem_sup_left ha)),
        add_zero]
    have hK : locallyFits K (θ + c) := by
      intro i y hy
      have hy' : y ∈ held A K := AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem i hy)
      rw [AddMonoidHom.mem_ker, add_apply, AddMonoidHom.mem_ker.mp (hθ i hy),
        AddMonoidHom.mem_ker.mp (hc hy'), zero_add]
    exact hn (add_left_cancel ((test (θ+c) hA hK).trans (add_zero (θ x)).symm))
  · intro hx f hA hK
    obtain ⟨a,ha,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hx
    have hf : iSup K ≤ f.ker := iSup_le hK
    have ht : iSup K ≤ θ.ker := iSup_le hθ
    rw [map_add, map_add, hA a ha, AddMonoidHom.mem_ker.mp (hf hy),
      AddMonoidHom.mem_ker.mp (ht hy)]

def glues (R : AddSubgroup H) (f : H →+ Phase) : Prop :=
  ∃! ψ : (H ⧸ R) →+ Phase, ∀ x : H, ψ (QuotientAddGroup.mk' R x) = f x

theorem glues_iff (R : AddSubgroup H) (f : H →+ Phase) : glues R f ↔ R ≤ f.ker := by
  constructor
  · rintro ⟨ψ,hψ,_⟩ x hx
    have h : QuotientAddGroup.mk' R x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    rw [AddMonoidHom.mem_ker, ← hψ, h, map_zero]
  · intro h
    refine ⟨QuotientAddGroup.lift R f h,fun x => QuotientAddGroup.lift_mk R h x,?_⟩
    intro ψ hψ
    apply AddMonoidHom.ext
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective R q
    exact (hψ x).trans (QuotientAddGroup.lift_mk R h x).symm

theorem guarantee_iff (A R : AddSubgroup H) (K : ι → AddSubgroup H)
    (sound : ∀ i, K i ≤ R) (θ : H →+ Phase) (hθ : locallyFits K θ) :
    (∀ f : H →+ Phase, anchored A θ f → locallyFits K f → glues R f) ↔
      R ⊓ A ≤ θ.ker ∧ R ≤ held A K := by
  constructor
  · intro all
    have ht := (glues_iff R θ).mp (all θ (fun _ _ => rfl) hθ)
    refine ⟨le_trans inf_le_left ht, ?_⟩
    intro x hx
    apply (forced_iff A K θ hθ x).mp
    intro f hA hK
    rw [AddMonoidHom.mem_ker.mp (((glues_iff R f).mp (all f hA hK)) hx),
      AddMonoidHom.mem_ker.mp (ht hx)]
  · rintro ⟨ha,cover⟩ f hA hK
    apply (glues_iff R f).mpr
    intro r hr
    rw [AddMonoidHom.mem_ker,(forced_iff A K θ hθ r).mpr (cover hr) f hA hK]
    obtain ⟨a,hA',y,hy,rfl⟩ := AddSubgroup.mem_sup.mp (cover hr)
    have hR : iSup K ≤ R := iSup_le sound
    have hT : iSup K ≤ θ.ker := iSup_le hθ
    have har : a ∈ R := by simpa using R.sub_mem hr (hR hy)
    rw [map_add, AddMonoidHom.mem_ker.mp (ha ⟨har,hA'⟩), AddMonoidHom.mem_ker.mp (hT hy),
      add_zero]

theorem determines_iff (A : AddSubgroup H) (K : ι → AddSubgroup H)
    (θ : H →+ Phase) (hθ : locallyFits K θ) :
    (∀ f : H →+ Phase, anchored A θ f → locallyFits K f → f = θ) ↔ held A K = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    exact (forced_iff A K θ hθ x).mp fun f hA hK => congrArg (· x) (h f hA hK)
  · intro h f hA hK
    apply AddMonoidHom.ext
    intro x
    exact (forced_iff A K θ hθ x).mpr (by rw [h]; exact AddSubgroup.mem_top x) f hA hK

-- Common anchor of phase τ and arbitrarily many independent lifted channels.
-- The only global relation identifies the reference with the sum of all channels.
abbrev Words (I : Type*) := ℤ × (I → ℤ)
def ref (I : Type*) : Words I := (1,0)
def channel {I : Type*} [DecidableEq I] (i : I) : Words I := (0, Pi.single i 1)
def relation (I : Type*) : Words I := (1, fun _ => -1)

section Family
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem relation_eq : relation I = ref I - ∑ i : I, channel i := by
  apply Prod.ext
  · simp [relation,ref,Prod.fst_sum,channel]
  · funext i
    simp [relation,ref,Prod.snd_sum,channel,Finset.sum_apply,Pi.single_apply]

def phases (τ : Phase) (v : I → Phase) : Words I →+ Phase where
  toFun p := p.1 • τ + ∑ i, p.2 i • v i
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
    abel

theorem phase_values (τ : Phase) (v : I → Phase) :
    phases τ v (ref I) = τ ∧ ∀ i, phases τ v (channel i) = v i := by
  constructor
  · simp [phases,ref]
  · intro i
    simp [phases,channel,Pi.single_apply,ite_smul]

def fits (τ : Phase) (v : I → Phase) (B : Set I) : Prop :=
  ∃ f : Words I →+ Phase, glues (AddSubgroup.zmultiples (relation I)) f ∧
    f (ref I) = τ ∧ ∀ i ∈ B, f (channel i) = v i

theorem full_iff (τ : Phase) (v : I → Phase) :
    fits τ v Set.univ ↔ τ = ∑ i, v i := by
  constructor
  · rintro ⟨f,h,hf,hv⟩
    have hz := AddMonoidHom.mem_ker.mp (AddSubgroup.zmultiples_le.mp ((glues_iff _ _).mp h))
    rw [relation_eq,map_sub,map_sum,hf,sub_eq_zero] at hz
    exact hz.trans <| Finset.sum_congr rfl fun i _ => hv i (Set.mem_univ _)
  · intro h
    obtain ⟨hf,hv⟩ := phase_values τ v
    refine ⟨phases τ v,?_,hf,fun i _ => hv i⟩
    rw [glues_iff, AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker,
      relation_eq,map_sub,map_sum,hf,sub_eq_zero]
    simpa only [hv] using h

theorem every_proper_subset (τ : Phase) (v : I → Phase) (B : Set I) (h : B ≠ Set.univ) :
    fits τ v B := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ B := by
    by_contra! hn
    exact h (Set.eq_univ_of_forall hn)
  let w : I → Phase := fun j => v j + (if i = j then τ - ∑ j, v j else 0)
  have he : τ = ∑ j, w j := by simp [w,Finset.sum_add_distrib]
  obtain ⟨f,hf,ha,hv⟩ := (full_iff τ w).mpr he
  refine ⟨f,hf,ha,?_⟩
  intro j hj
  have hn : i ≠ j := by rintro rfl; exact hi hj
  rw [hv j (Set.mem_univ j)]
  simp [w,hn]

theorem half_turn_nonzero : ((1/2:ℝ) : Phase) ≠ 0 := by
  intro hz
  have h := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1:ℝ)) (a := 1/2) (by constructor <;> norm_num)).mp hz
  norm_num at h

theorem arbitrary_conflict (I : Type*) [Fintype I] [DecidableEq I] :
    (∀ B : Set I, B ≠ Set.univ → fits ((1/2:ℝ) : Phase) (fun _ => 0) B) ∧
    ¬ fits ((1/2:ℝ) : Phase) (fun _ : I => 0) Set.univ := by
  refine ⟨fun B h => every_proper_subset _ _ B h,?_⟩
  rw [full_iff]
  simpa using half_turn_nonzero

end Family

-- Independent restatement of the four integer subproblems sent to OKHAM.
theorem integer_checks (a b c x y : ℤ) :
    (a+b)-(x+y) = (a-x)+(b-y) ∧ (a+c)-(x+c) = a-x ∧
    (a-x)+(x-b) = a-b ∧ (a+b)-a = b := by
  constructor
  · abel
  · constructor
    · abel
    · constructor <;> abel

def wrapTurn : ℝ →+ Phase := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

theorem shortest (a : Phase) : ∃ t : ℝ, wrapTurn t = a ∧ |t| = ‖a‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) a
  refine ⟨x - (round x : ℝ), ?_,UnitAddCircle.norm_eq.symm⟩
  have hz : wrapTurn (round x : ℝ) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round x, zsmul_one _⟩
  rw [map_sub,hz,sub_zero]
  rfl

theorem distribute (a : Phase) (b : ℝ) (hb : ‖a‖ ≤ b) :
    ∃ t : ℝ, wrapTurn (b*t) = a ∧ |t| ≤ 1 := by
  obtain ⟨x,hx,habs⟩ := shortest a
  by_cases h : b = 0
  · have ha : a = 0 := norm_eq_zero.mp (le_antisymm (hb.trans h.le) (norm_nonneg _))
    exact ⟨0, by simp [ha], by simp⟩
  · have hp : 0 < b := lt_of_le_of_ne ((norm_nonneg a).trans hb) (Ne.symm h)
    refine ⟨x / b, ?_, ?_⟩
    · rwa [mul_div_cancel₀ _ h]
    · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,habs]
      exact hb

theorem controlled (b t : ℝ) (hb : 0 ≤ b) (ht : |t| ≤ 1) : ‖wrapTurn (b*t)‖ ≤ b := by
  have h : ‖wrapTurn (b*t)‖ ≤ ‖b*t‖ := QuotientAddGroup.norm_mk_le_norm
  refine h.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hb]
  exact mul_le_of_le_one_right hb ht

section Error
variable {I : Type*} [Fintype I] [DecidableEq I]

def feasible (τ : Phase) (v : I → Phase) (δ : ℝ) (ε : I → ℝ) : Prop :=
  ∃ (a : Phase) (w : I → Phase), fits a w Set.univ ∧
    ‖τ-a‖ ≤ δ ∧ ∀ i, ‖w i-v i‖ ≤ ε i

theorem tolerance_iff (τ : Phase) (v : I → Phase) (δ : ℝ) (ε : I → ℝ)
    (hd : 0 ≤ δ) (he : ∀ i, 0 ≤ ε i) :
    feasible τ v δ ε ↔ ‖τ - ∑ i, v i‖ ≤ δ + ∑ i, ε i := by
  constructor
  · rintro ⟨a,w,hw,ha,hi⟩
    have e : τ - ∑ i, v i = (τ-a) + ∑ i, (w i - v i) := by
      rw [Finset.sum_sub_distrib, (full_iff a w).mp hw]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ha
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hi i))))
  · intro h
    obtain ⟨t,ht,ht'⟩ := distribute _ _ h
    refine ⟨τ-wrapTurn (δ*t), fun i => v i + wrapTurn (ε i*t), ?_,?_,?_⟩
    · rw [full_iff,Finset.sum_add_distrib,← map_sum,← Finset.sum_mul]
      rw [add_mul,map_add] at ht
      calc
        _ = (τ - ∑ i, v i) - wrapTurn (δ*t) + ∑ i, v i := by abel
        _ = _ := by rw [← ht]; abel
    · simpa only [sub_sub_cancel] using controlled δ t hd ht'
    · intro i
      simpa only [add_sub_cancel_left] using controlled (ε i) t (he i) ht'

theorem exact_threshold (I : Type*) [Fintype I] [DecidableEq I] (ε : ℝ) (he : 0 ≤ ε) :
    feasible ((1/2 : ℝ) : Phase) (fun _ : I => 0) ε (fun _ => ε) ↔
      1/2 ≤ (Fintype.card I + 1 : ℝ) * ε := by
  rw [tolerance_iff _ _ _ _ he (fun _ => he)]
  rw [Finset.sum_const_zero, sub_zero, AddCircle.norm_half_period_eq]
  simp [add_mul,add_comm]
end Error
end AnchorMonodromy
