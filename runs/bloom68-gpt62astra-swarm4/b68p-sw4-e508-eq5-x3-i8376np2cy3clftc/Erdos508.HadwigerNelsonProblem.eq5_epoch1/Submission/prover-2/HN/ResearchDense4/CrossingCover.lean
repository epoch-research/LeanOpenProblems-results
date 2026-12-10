import Submission.HN.ResearchDense4.CrossingRect
import Mathlib.Data.Set.Card


namespace HN4.Crossing
open Set


def TripleAt {X ι : Type*} (F : ι → Set X) (x : X) : Prop :=
  ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ F i ∧ x ∈ F j ∧ x ∈ F k


theorem finite_closed_cover_crossing {ι : Type*} [Finite ι] (F : ι → Set Square)
    (hf : ∀ i, IsClosed (F i)) (hc : ∀ x, ∃ i, x ∈ F i) :
    (∃ x, TripleAt F x) ∨ ∃ i, Crosses (F i) leftSide rightSide ∨
      Crosses (F i) bottomSide topSide := by
  classical
  by_cases ht : ∃ x, TripleAt F x
  · exact Or.inl ht
  right
  by_cases h : ∃ i, Crosses (F i) leftSide rightSide
  · obtain ⟨i, hi⟩ := h; exact ⟨i, Or.inl hi⟩
  choose A B hA hB hu hd hAr hBl using fun i => closed_partition_of_not_crosses
    (hf i).isCompact isClosed_leftSide isClosed_rightSide (fun hx => h ⟨i, hx⟩)
  have hAF (i) : A i ⊆ F i := hu i ▸ subset_union_left
  have hBF (i) : B i ⊆ F i := hu i ▸ subset_union_right
  have cover (x) : (x ∈ ⋃ i, A i) ∨ (x ∈ ⋃ i, B i) := by
    obtain ⟨i, hi⟩ := hc x
    rw [← hu i] at hi
    exact hi.elim (fun hx => Or.inl (mem_iUnion.mpr ⟨i, hx⟩))
      (fun hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩))
  obtain ⟨K, hk, hcon, hK, hbot, htop⟩ := crosses_inter_of_closed_cover
    (isClosed_iUnion_of_finite hA) (isClosed_iUnion_of_finite hB) cover (by
      intro x hx
      apply (cover x).resolve_right
      intro hB'
      obtain ⟨i, hi⟩ := mem_iUnion.mp hB'
      exact disjoint_left.mp (hBl i) hi hx) (by
      intro x hx
      apply (cover x).resolve_left
      intro hA'
      obtain ⟨i, hi⟩ := mem_iUnion.mp hA'
      exact disjoint_left.mp (hAr i) hi hx)
  have unique {x} (hx : x ∈ K) {i j} (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
    by_contra hij
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hK hx).2
    have n (a) (ha : x ∈ A a) : a ≠ k := by rintro rfl; exact disjoint_left.mp (hd a) ha hxk
    exact ht ⟨x, i, j, k, hij, n i hi, n j hj, hAF _ hi, hAF _ hj, hBF _ hxk⟩
  obtain ⟨p, hp⟩ := hcon.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hK hp).1
  let others : Set Square := ⋃ j : {j // j ≠ i}, A j
  have disj {x} (hx : x ∈ K) (hxi : x ∈ A i) : x ∉ others := by
    intro ho
    obtain ⟨j,hj⟩ := mem_iUnion.mp ho
    exact j.property (unique hx hj hxi)
  have sub : K ⊆ A i ∪ others := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hK hx).1
    by_cases ji : j = i
    · exact Or.inl (ji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, ji⟩, hj⟩)
  have hcase := isPreconnected_iff_subset_of_disjoint_closed.mp hcon.isPreconnected
    (A i) others (hA i) (isClosed_iUnion_of_finite fun j => hA j.val) sub
    (eq_empty_iff_forall_notMem.mpr fun _ hx => disj hx.1 hx.2.1 hx.2.2)
  exact ⟨i, Or.inr ⟨K, hk, hcon, (hcase.resolve_right (fun h' => disj hp hi (h' hp))).trans
    (hAF i), hbot, htop⟩⟩


def squarePoint (o : Plane) (s : ℝ) (x : Square) : Plane := o + ⟨s * x.1, s * x.2⟩

@[fun_prop] theorem continuous_squarePoint (o : Plane) (s : ℝ) : Continuous (squarePoint o s) := by
  unfold squarePoint; simp only [Complex.mk_eq_add_mul_I]; fun_prop

private theorem dist_ge_side {o : Plane} {s : ℝ} {x y : Square}
    (h : (x ∈ leftSide ∧ y ∈ rightSide) ∨ (x ∈ bottomSide ∧ y ∈ topSide)) :
    s ≤ dist (squarePoint o s x) (squarePoint o s y) := by
  rw [dist_comm, Complex.dist_eq]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · apply le_trans _ (Complex.re_le_norm _)
    simp [squarePoint, show x.1 = 0 from hx, show y.1 = 1 from hy]
  · apply le_trans _ (Complex.im_le_norm _)
    simp [squarePoint, show x.2 = 0 from hx, show y.2 = 1 from hy]


theorem square_cover_triple_or_long_color {ι : Type*} [Finite ι] (F : ι → Set Plane)
    (o : Plane) (s : ℝ) (hf : ∀ i, IsClosed (squarePoint o s ⁻¹' F i))
    (hc : ∀ z ∈ range (squarePoint o s), ∃ i, z ∈ F i) :
    (∃ z ∈ range (squarePoint o s), TripleAt F z) ∨
      ∃ (i : ι) (K : Set Plane), IsCompact K ∧ IsConnected K ∧ K ⊆ range (squarePoint o s) ∧
        K ⊆ F i ∧ ∃ x ∈ K, ∃ y ∈ K, s ≤ dist x y := by
  let e := squarePoint o s
  rcases finite_closed_cover_crossing (fun i => e ⁻¹' F i) hf
      (fun x => hc _ (mem_range_self x)) with ⟨x,hx⟩ | ⟨i,hi⟩
  · exact Or.inl ⟨e x, mem_range_self x, hx⟩
  right
  have H {S T : Set Square} (h : Crosses (e ⁻¹' F i) S T)
      (hs : ∀ x ∈ S, ∀ y ∈ T, s ≤ dist (e x) (e y)) :
      ∃ (K : Set Plane), IsCompact K ∧ IsConnected K ∧ K ⊆ range e ∧ K ⊆ F i ∧
        ∃ x ∈ K, ∃ y ∈ K, s ≤ dist x y := by
    obtain ⟨K, hk, hcon, hsub, ⟨x,hx,hx'⟩, y,hy,hy'⟩ := h
    exact ⟨e '' K, hk.image (continuous_squarePoint _ _),
      hcon.image e (continuous_squarePoint _ _).continuousOn, image_subset_range _ _,
      image_subset_iff.mpr hsub, e x, mem_image_of_mem _ hx, e y, mem_image_of_mem _ hy,
      hs x hx' y hy'⟩
  exact ⟨i, hi.elim (fun h => H h (fun _ hx _ hy => dist_ge_side (Or.inl ⟨hx,hy⟩)))
    (fun h => H h (fun _ hx _ hy => dist_ge_side (Or.inr ⟨hx,hy⟩)))⟩


theorem three_le_multiplicity_of_diam {ι : Type*} [Finite ι] (F : ι → Set Plane)
    (o : Plane) {d s : ℝ} (hds : d < s) (hf : ∀ i, IsClosed (squarePoint o s ⁻¹' F i))
    (hc : ∀ z ∈ range (squarePoint o s), ∃ i, z ∈ F i)
    (hd : ∀ i (K : Set Plane), IsCompact K → IsConnected K → K ⊆ range (squarePoint o s) →
      K ⊆ F i → Metric.diam K ≤ d) :
    ∃ z ∈ range (squarePoint o s), 3 ≤ {i | z ∈ F i}.ncard := by
  rcases square_cover_triple_or_long_color F o s hf hc with ⟨z,hz,i,j,k,hij,hik,hjk,hi,hj,hk⟩ |
    ⟨i,K,hK,ht,hKS,hKi,x,hx,y,hy,hxy⟩
  · exact ⟨z,hz,(two_lt_ncard_iff (Set.toFinite _)).mpr ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩⟩
  · exact (hds.not_ge (hxy.trans ((Metric.dist_le_diam_of_mem hK.isBounded hx hy).trans
      (hd i K hK ht hKS hKi)))).elim


theorem triple_of_small_connected_cover {ι : Type*} [Finite ι] (F : ι → Set Plane)
    (o : Plane) {s : ℝ} (hs : 1 < s) (hf : ∀ i, IsClosed (F i))
    (hc : ∀ z ∈ range (squarePoint o s), ∃ i, z ∈ F i)
    (hsmall : ∀ i (K : Set Plane), IsConnected K → K ⊆ F i →
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) : ∃ z ∈ range (squarePoint o s), TripleAt F z := by
  apply (square_cover_triple_or_long_color F o s
    (fun i => (hf i).preimage (continuous_squarePoint _ _)) hc).resolve_right
  rintro ⟨i, K, -, hK, -, hi, x, hx, y, hy, hxy⟩
  exact hs.not_ge (hxy.trans (hsmall _ _ hK hi _ hx _ hy))

end HN4.Crossing
