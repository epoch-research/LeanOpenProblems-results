import Submission.Plucker4
import Submission.HopfFiberMass

/-! # Removing all rich circles in one coherent Hopf fibration -/
namespace Erdos1083.HopfFiberMass

open Matrix Hopf4

/-- Pinned-dot theorem for `S²`, with the integer bound supplied by the planar partition. -/
def PinnedSphereBound : Prop := ∀ (W : Finset (V 3)), W.Nonempty →
  (∀ x ∈ W, x ⬝ᵥ x = 1) → ∃ v ∈ W, W.card^2 ≤ 1061208*(W.image (fun x ↦ v ⬝ᵥ x)).card^3

def commonPole (left : Bool) (F : Frame) := if left then F.u else F.v

def basePole (left : Bool) (F : Frame) := if left then F.v else F.u

lemma base_unit (l) (F : Frame) : basePole l F ⬝ᵥ basePole l F = 1 := by
  cases l <;> simp [basePole]

lemma proj_norm {F G : Frame} {l : Bool} (hC : commonPole l F = commonPole l G) (t : V 2) :
    (proj F G *ᵥ t) ⬝ᵥ (proj F G *ᵥ t) = ((1 + basePole l F ⬝ᵥ basePole l G)/2) * (t ⬝ᵥ t) := by
  cases l
  · exact projected_sq_of_shared_right F G hC t
  · exact projected_sq_of_shared_left F G hC t

lemma proj_inj {F G : Frame} {l : Bool} (hC : commonPole l F = commonPole l G)
    (h : basePole l F ⬝ᵥ basePole l G ≠ -1) : Function.Injective (proj F G).mulVec := by
  intro a b e
  have := proj_norm hC (a-b)
  rw [mulVec_sub,e,sub_self,zero_dotProduct] at this
  have hc : ((1+basePole l F ⬝ᵥ basePole l G)/2) ≠ 0 := by intro hn; apply h; linarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left hc))

/-- The ambient range of the circle is uniquely specified by its two coherently
oriented poles. In particular one may deduplicate even a list with repeated bases. -/
lemma point_in_plane_of_poles {F G : Frame} {l : Bool}
    (hC : commonPole l F = commonPole l G) (hB : basePole l F = basePole l G) (t : V 2) :
    F.point (F.coords (G.point t)) = G.point t := by
  have h := proj_norm hC t
  rw [hB,base_unit, show ((1 + 1 : ℝ)/2) = 1 by norm_num, one_mul, ← coords_point] at h
  apply sub_eq_zero.mp; apply dotProduct_self_eq_zero.mp
  simp only [dotProduct_sub,sub_dotProduct,point_dot_point_self]
  rw [dotProduct_comm (G.point t),dot_point_left,h]
  ring

/-- Points of the input cloud in the two-plane of the frame. -/
noncomputable def bag (P : Finset (V 4)) (F : Frame) : Finset (V 4) := by
  classical exact P.filter fun x ↦ ∃ t, F.point t = x

noncomputable def params (P : Finset (V 4)) (F : Frame) := (bag P F).image F.coords

lemma mem_params_iff (P : Finset (V 4)) (F : Frame) (a : V 2) :
    a ∈ params P F ↔ F.point a ∈ P := by
  classical
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hxP, t, rfl⟩ := Finset.mem_filter.mp hx
    rwa [coords_point_self]
  · intro hx
    exact Finset.mem_image.mpr ⟨F.point a, Finset.mem_filter.mpr ⟨hx,a,rfl⟩,coords_point_self _ _⟩

@[simp] lemma card_params (P : Finset (V 4)) (F : Frame) : (params P F).card = (bag P F).card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy e
  obtain ⟨_,a,rfl⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,b,rfl⟩ := Finset.mem_filter.mp hy
  rw [coords_point_self,coords_point_self] at e; rw [e]

lemma bag_eq_of_poles (P : Finset (V 4)) {F G : Frame} {l : Bool}
    (hC : commonPole l F = commonPole l G) (hB : basePole l F = basePole l G) :
    bag P F = bag P G := by
  ext x
  simp only [bag, Finset.mem_filter]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨_,point_in_plane_of_poles hC.symm hB.symm t⟩
  · rintro ⟨t,rfl⟩; exact ⟨_,point_in_plane_of_poles hC hB t⟩

/-- `q` coherently oriented rich fibers with distinct poles in one Hopf fibration
satisfy `q m³ ≤ C s³`, where `s` counts the dot palette of the original cloud. -/
theorem framed_rich (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    (l : Bool) (W : Finset Frame) (hC : ∀ i ∈ W, ∀ j ∈ W, commonPole l i = commonPole l j)
    (hI : Set.InjOn (basePole l) ↑W) {m : ℕ} (hm : 128 ≤ m) (hW : ∀ j ∈ W, m ≤ (bag P j).card) :
    W.card * m^3 ≤ massConstant * S.card^3 := by
  classical
  let d : Frame → Frame → ℝ := fun i j ↦ basePole l i ⬝ᵥ basePole l j
  apply fixed_family_bound hPP W (params P) d (fun i j ↦ (proj i j).mulVec) S hm
  · simpa only [card_params] using hW
  · intro j _ x hx
    have := hP (j.point x) ((mem_params_iff P j x).mp hx)
    rw [point_dot_point_self] at this
    simpa only [dot, dotProduct, Fin.sum_univ_two] using this
  · intro j _; exact base_unit l j
  · intro i hi j hj x hx
    have hx' : x ⬝ᵥ x = 1 := by
      simpa only [point_dot_point_self] using hP (j.point x) ((mem_params_iff P j x).mp hx)
    have := proj_norm (hC i hi j hj) x
    rw [hx',mul_one] at this
    change 2*dot _ _ = 1 + basePole l i ⬝ᵥ basePole l j
    have e : (proj i j *ᵥ x) ⬝ᵥ (proj i j *ᵥ x) = dot (proj i j *ᵥ x) (proj i j *ᵥ x) := by
      simp only [dotProduct, dot, Fin.sum_univ_two]
    linarith
  · intro i hi j hj hd; exact (proj_inj (hC i hi j hj) hd).injOn
  · intro i hi j hj a ha b hb
    have h := hS _ ((mem_params_iff _ _ _).mp ha) _ ((mem_params_iff _ _ _).mp hb)
    rw [point_dot_point] at h
    simpa only [dot, dotProduct, Fin.sum_univ_two] using h
  · intro hw
    obtain ⟨v,hv,hb⟩ := hPin (W.image (basePole l)) (hw.image _) (by
      intro v hv; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv; exact base_unit _ _)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨j,hj,?_⟩
    simpa only [Finset.card_image_of_injOn hI,Finset.image_image,Function.comp_def] using hb

/-- All points of `P` lying in a frame of the listed family. -/
noncomputable def footprint (P : Finset (V 4)) (W : Finset Frame) : Finset (V 4) :=
  W.biUnion (bag P)

/-- Uniformly over any finite coherent family (even with duplicate parametrizations),
all of whose fibers carry at least `m` of the original points, their UNION has size
`O(|S|³/m²)`. No dyadic losses or bounds on the largest fiber are required. -/
theorem coherent_mass (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    (l : Bool) (W : Finset Frame) (hC : ∀ i ∈ W, ∀ j ∈ W, commonPole l i = commonPole l j)
    {m : ℕ} (hm : 128 ≤ m) (hW : ∀ j ∈ W, m ≤ (bag P j).card) :
    m^2 * (footprint P W).card ≤ 4*(massConstant * S.card^3) := by
  classical
  obtain ⟨T,hT,hI,himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := basePole l)
    (↑W : Set Frame) (W.image (basePole l)) (by rw [Finset.coe_image]; exact Set.surjOn_image _ _)
  have hsub : footprint P W ⊆ T.biUnion (bag P) := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx
    have hmj : basePole l j ∈ T.image (basePole l) := by
      rw [himg]; exact Finset.mem_image_of_mem _ hj
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hmj
    exact Finset.mem_biUnion.mpr ⟨i,hi,by rwa [bag_eq_of_poles _ (hC i (hT hi) j hj) he]⟩
  let w := fun F ↦ (bag P F).card
  have hsz := heavy_mass_of_cubic_tail T w (C := massConstant*S.card^3) (M := m) (by omega) (by
    intro t htm
    let U := T.filter fun F ↦ t ≤ w F
    have hUT : U ⊆ T := Finset.filter_subset _ _
    exact framed_rich hPP hPin P hP S hS l U (fun i hi j hj ↦ hC _ (hT (hUT hi)) _ (hT (hUT hj)))
      (hI.mono hUT) (hm.trans htm) (fun i hi ↦ (Finset.mem_filter.mp hi).2))
  have e : T.filter (fun i ↦ m ≤ w i) = T := Finset.filter_true_of_mem fun i hi ↦ hW i (hT hi)
  rw [e] at hsz
  exact (Nat.mul_le_mul_left (m^2) ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans hsz

/-- Swapping the two basis axes changes neither the actual plane nor its input cloud. -/
lemma bag_flip (P : Finset (V 4)) (F : Frame) : bag P F.flip = bag P F := by
  ext x
  simp only [bag, Finset.mem_filter]
  apply and_congr_right; intro _
  constructor <;> rintro ⟨t,rfl⟩ <;> refine ⟨![t 1,t 0],?_⟩ <;>
    simp [Frame.flip,Frame.point,add_comm]

@[simp] lemma commonPole_flip (l : Bool) (F : Frame) :
    commonPole l F.flip = -commonPole l F := by cases l <;> simp [commonPole]

/-- A fixed unoriented Hopf pole still satisfies the same bound, by individually
flipping frames. `center` may be represented by either sign. -/
theorem one_family_mass (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    (l : Bool) (W : Finset Frame) (center : V 3) (hC : ∀ i ∈ W, SamePole (commonPole l i) center)
    {m : ℕ} (hm : 128 ≤ m) (hW : ∀ j ∈ W, m ≤ (bag P j).card) :
    m^2 * (footprint P W).card ≤ 4*(massConstant*S.card^3) := by
  classical
  let orient := fun F : Frame ↦ if commonPole l F = center then F else F.flip
  let U := W.image orient
  have same (F) (hF : F ∈ U) : commonPole l F = center := by
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
    dsimp [orient]; split_ifs with e
    · exact e
    · rw [commonPole_flip,(hC G hG).resolve_left e,neg_neg]
  have bag_orient (G : Frame) : bag P (orient G) = bag P G := by
    dsimp [orient]; split_ifs <;> simp [bag_flip]
  have hsz := coherent_mass hPP hPin P hP S hS l U
    (fun i hi j hj ↦ (same i hi).trans (same j hj).symm) hm (by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      rw [bag_orient]; exact hW _ hj)
  have hsub : footprint P W ⊆ footprint P U := by
    intro y hy
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_biUnion.mpr ⟨orient i,Finset.mem_image_of_mem _ hi,bag_orient i ▸ hx⟩
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans hsz

end Erdos1083.HopfFiberMass
