import GravityConjectures
import Symmetry

/- The cross-model identification of the gravitational strength is an
   additional input. Data are intervals on actual contrasts, with
   independent errors across readings. The result is a scalar fit only. -/
noncomputable section
namespace JointBounds

structure Box where
  d : ℝ
  D : ℝ
  y : ℝ
  Y : ℝ
  pos : 0 < d
  width : d ≤ D
  ordered : y ≤ Y

def lower (r : Box) := r.y/r.D
def upper (r : Box) := r.Y/r.d
def fits (r : Box) (c : ℝ) :=
  ∃ x : ℝ, r.d ≤ x ∧ x ≤ r.D ∧ r.y ≤ c*x ∧ c*x ≤ r.Y

theorem interval (r : Box) (c : ℝ) (hc : 0 < c) :
    fits r c ↔ lower r ≤ c ∧ c ≤ upper r := by
  have hp := r.pos.trans_le r.width
  rw [lower,upper,div_le_iff₀ hp,le_div_iff₀ r.pos]
  constructor
  · rintro ⟨x,hx,xh,yh,hy⟩
    exact ⟨yh.trans (mul_le_mul_of_nonneg_left xh hc.le),
      (mul_le_mul_of_nonneg_left hx hc.le).trans hy⟩
  · rintro ⟨h1,h2⟩
    refine ⟨max r.d (r.y/c),le_max_left _ _,max_le r.width ?_,?_,?_⟩
    · rw [div_le_iff₀ hc,mul_comm]
      exact h1
    · rw [mul_comm,← div_le_iff₀ hc]
      exact le_max_right _ _
    · rw [mul_comm,← le_div_iff₀ hc]
      exact max_le ((le_div_iff₀ hc).mpr (by rwa [mul_comm])) (div_le_div_of_nonneg_right r.ordered hc.le)

variable {I : Type*}

theorem common_cap (o : I) (r : I → Box) (cap : ℝ) (hc : 0 < cap) :
    (∃ c : ℝ, 0 < c ∧ c ≤ cap ∧ ∀ i, fits (r i) c) ↔
      (∀ i j, lower (r i) ≤ upper (r j)) ∧ (∀ i, lower (r i) ≤ cap) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ upper (r i) := by
  constructor
  · rintro ⟨c,hc',hcap,h⟩
    have B := fun i => (interval _ _ hc').mp (h i)
    exact ⟨fun i j => (B i).1.trans (B j).2,fun i => (B i).1.trans hcap,c,hc',fun i => (B i).2⟩
  · rintro ⟨all,capBound,ε,hε,u⟩
    let lows := Set.range (fun i => lower (r i))
    have ne : lows.Nonempty := ⟨_,o,rfl⟩
    have top : ∀ x ∈ lows, x ≤ cap := by
      rintro x ⟨i,rfl⟩
      exact capBound i
    have b : BddAbove lows := ⟨cap,top⟩
    let c := max (min ε cap) (sSup lows)
    have pos : 0 < c := (lt_min hε hc).trans_le (le_max_left _ _)
    refine ⟨c,pos,max_le (min_le_right _ _) (csSup_le ne top),fun i => (interval _ _ pos).mpr ?_⟩
    refine ⟨(le_csSup b ⟨i,rfl⟩).trans (le_max_right _ _),
      max_le ((min_le_left _ _).trans (u i)) (csSup_le ne ?_)⟩
    rintro x ⟨j,rfl⟩
    exact all j i

-- Bring in a distinct conjectural restriction only through explicit K and m₀.
theorem directions_and_contrasts {J : Type*} [Fintype J] [Nonempty J]
    (o : I) (r : I → Box) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (e m : J → ℝ) (he : ∀ j, 0 < e j) (hm : ∀ j, 0 < m j) :
    let S := ∑ j, (m j)^2 / (2 * e j)
    (∃ K : ℝ, 0 < K ∧ GravityConjectures.directions (fun j => 2 * e j / (K * (m j)^2)) ∧
      ∀ i, fits (r i) (K*m₀)) ↔
      (∀ i j, lower (r i) ≤ upper (r j)) ∧ (∀ i, lower (r i) ≤ m₀/S) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ upper (r i) := by
  intro S
  have hs : 0 < S := Finset.sum_pos
    (fun j _ => div_pos (sq_pos_of_pos (hm j)) (mul_pos (by norm_num) (he j))) Finset.univ_nonempty
  rw [← common_cap o r (m₀/S) (div_pos hm₀ hs)]
  constructor
  · rintro ⟨K,hK,dir,fit⟩
    have z : K*S ≤ 1 := (GravityConjectures.shared_bound K hK e m he hm).mp dir
    refine ⟨K*m₀,mul_pos hK hm₀,(le_div_iff₀ hs).mpr ?_,fit⟩
    rw [mul_right_comm]
    exact mul_le_of_le_one_left hm₀.le z
  · rintro ⟨c,hc,cap,fit⟩
    have hk := div_pos hc hm₀
    refine ⟨c/m₀,hk,(GravityConjectures.shared_bound _ hk e m he hm).mpr ?_,?_⟩
    · change c/m₀*S ≤ 1
      rw [div_mul_eq_mul_div,div_le_iff₀ hm₀,one_mul]
      exact (le_div_iff₀ hs).mp cap
    · rwa [div_mul_cancel₀ _ hm₀.ne']

-- Finite batches. Maximum discrepancy is computed without a Cartesian table.
theorem worst_two (a b c d : ℝ) :
    max a b + max c d = max (max (a+c) (a+d)) (max (b+c) (b+d)) := by
  rw [max_add_add_left, max_add_add_left, max_add_add_right]

-- One interval for the gravitational product c=K*m₀, with m₀=1/2.
-- The two equal orthogonal channels at e=1/30 pass separately, never jointly.
def trial : Box := ⟨99/100,101/100,24/1000,26/1000,by norm_num,by norm_num,by norm_num⟩

theorem individual_only :
    fits trial ((1/20)*(1/2)) ∧ (1:ℝ) < 2*(1/30)/(1/20) ∧
    ¬ ∃ K : ℝ, 0 < K ∧ fits trial (K*(1/2)) ∧
      GravityConjectures.directions (fun _ : Bool => 2*(1/30)/(K*1^2)) := by
  refine ⟨⟨1,by norm_num [trial]⟩,by norm_num,?_⟩
  rintro ⟨K,hK,fit,dir⟩
  have H := (GravityConjectures.shared_bound K hK (fun _ : Bool => 1/30)
    (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)).mp dir
  have B := ((interval _ _ (by positivity : 0 < K*((1:ℝ)/2))).mp fit).1
  norm_num [Fintype.sum_bool,lower,trial] at H B
  linarith

theorem enlarged :
    fits trial ((1/20)*(1/2)) ∧
    GravityConjectures.directions (fun _ : Bool => 2*(1/10)/((1/20)*1^2)) := by
  refine ⟨individual_only.1,?_⟩
  rw [GravityConjectures.directions_iff _ (fun _ => by norm_num)]
  norm_num [Fintype.sum_bool]

end JointBounds
