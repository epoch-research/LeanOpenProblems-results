import Mathlib

open Set

namespace HN4

theorem neighborhood_partition {K : Set ℂ} (hK : IsClosed K) (hTD : IsTotallyDisconnected K)
    (R : (x : K) → ℝ) (pos : ∀ x, 0 < R x) :
    ∃ (ι : Type) (_ : Countable ι) (p : ι → K) (C : ι → Set ℂ),
      (∀ i, IsCompact (C i)) ∧ LocallyFinite C ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ i, C i ⊆ Metric.ball (p i).val (R (p i))) ∧ (⋃ i, C i) = K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Empty, inferInstance, Empty.elim, fun _ => ∅, fun _ => isCompact_empty,
      locallyFinite_of_finite _, fun i => i.elim, fun i => i.elim, by simp⟩
  have : Nonempty K := hne.to_subtype
  have : LocallyCompactSpace K := hK.locallyCompactSpace
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.mpr hTD
  have hnb (x : K) : ∃ V : Set K, IsClopen V ∧ x ∈ V ∧ V ⊆ Metric.ball x (R x) :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp (Metric.ball_mem_nhds x (pos x))
  choose V hV hxV hsub using hnb
  obtain ⟨p, hp⟩ := isLindelof_univ.indexed_countable_subcover V (fun x => (hV x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  -- Give each point to the first member of the subcover containing it.
  let D := disjointed (fun n => V (p n))
  have hD (n : ℕ) : IsClopen (D n) :=
    disjointedRec (f := fun n => V (p n)) (p := IsClopen)
      (fun {t i} ht => ht.diff (hV (p i))) (hV (p n))
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := disjoint_disjointed _
  have hc : (⋃ n, D n) = univ := iUnion_disjointed.trans (univ_subset_iff.mp hp)
  let C (n : ℕ) : Set ℂ := Subtype.val '' D n
  have hball (n : ℕ) : C n ⊆ Metric.ball (p n).val (R (p n)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsub (p n) (disjointed_subset _ n hz)
  refine ⟨ℕ, inferInstance, p, C, ?_, ?_, ?_, hball, ?_⟩
  · intro n
    exact Metric.isCompact_of_isClosed_isBounded (hK.isClosedMap_subtype_val _ (hD n).isClosed)
      (Metric.isBounded_ball.subset (hball n))
  · intro x
    by_cases hx : x ∈ K
    · -- An ambient open set inducing the piece on K meets no other piece.
      have hx' : (⟨x, hx⟩ : K) ∈ ⋃ n, D n := hc.symm ▸ mem_univ _
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
      obtain ⟨U, hU, hUD⟩ := isOpen_induced_iff.mp (hD n).isOpen
      have hu (z : K) : z.val ∈ U ↔ z ∈ D n := Set.ext_iff.mp hUD z
      refine ⟨U, hU.mem_nhds ((hu ⟨x, hx⟩).mpr hn), (finite_singleton n).subset ?_⟩
      rintro m ⟨_, ⟨z, hz, rfl⟩, hzU⟩
      change m = n
      by_contra hmn
      exact (Set.disjoint_left.mp (hd hmn)) hz ((hu z).mp hzU)
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx, (finite_empty : (∅ : Set ℕ).Finite).subset ?_⟩
      rintro m ⟨_, ⟨z, _, rfl⟩, hz⟩
      exact (hz z.property).elim
  · exact fun _ _ hij => disjoint_image_of_injective Subtype.val_injective (hd hij)
  · change (⋃ n, Subtype.val '' D n) = K
    rw [← image_iUnion, hc, image_univ, Subtype.range_coe]

end HN4
