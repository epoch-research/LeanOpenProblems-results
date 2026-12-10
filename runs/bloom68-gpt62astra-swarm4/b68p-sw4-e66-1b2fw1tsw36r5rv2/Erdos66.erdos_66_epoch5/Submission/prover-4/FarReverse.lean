import Submission.FarCore

/-! Reversing actual ordered pairs: edge mass and parallel copies count edges,
whereas a nonfree star counts distinct neighbors regardless of orientation. -/

namespace Erdos66.Far.Global
open Geom Geom.Remote Assembly Finset Filter
open scoped unitInterval

section TwoWay

variable (A : Layout) {Q R : Finset Pair}

/-- Use different comparison pools when the two orientations have different fibers. -/
private theorem subset_union_swap {S T X : Finset Pair}
    (h : ∀ z ∈ X, z ∈ S ∨ z.swap ∈ T) : X ⊆ S ∪ T.image Prod.swap := by
  intro z hz
  exact mem_union.mpr ((h z hz).imp_right fun he => mem_image.mpr ⟨z.swap, he, rfl⟩)

/-- An edge and its reverse have the same set of endpoints, even for a loop. -/
theorem two_way_mass (θ : Layout.Key → I) (hR : ∀ z ∈ R, z ∈ Q ∨ z.swap ∈ Q) :
    edgeMass A θ R ≤ 2 * edgeMass A θ Q := by
  classical
  let ends := Seam.endsOf (left A) (right A)
  have hends (z : Pair) : ends z.swap = ends z := pair_comm _ _
  have hswap : Seam.mass θ ends (Q.image Prod.swap) = Seam.mass θ ends Q := by
    simp only [Seam.mass, sum_image Prod.swap_injective.injOn, hends]
  calc
    _ ≤ Seam.mass θ ends (Q ∪ Q.image Prod.swap) := Seam.mass_mono θ ends (subset_union_swap hR)
    _ ≤ Seam.mass θ ends Q + Seam.mass θ ends (Q.image Prod.swap) :=
      (le_add_of_nonneg_right (Seam.mass_nonneg θ ends (Q ∩ Q.image Prod.swap))).trans_eq
        sum_union_inter
    _ = _ := by rw [hswap, two_mul]

/-- Reversal adds no distinct neighbor, and the same `free A n v` is removed on both sides. -/
theorem two_way_star (θ : Layout.Key → I) (n : ℕ) (hR : ∀ z ∈ R, z ∈ Q ∨ z.swap ∈ Q)
    (v : Layout.Key) : starMass A θ n R v ≤ starMass A θ n Q v := by
  classical
  have hN : Seam.nbrs (left A) (right A) R v ⊆ Seam.nbrs (left A) (right A) Q v := by
    intro w
    simp only [Seam.nbrs, mem_union, mem_image, mem_filter]
    rintro (⟨z, ⟨hz, hv⟩, hw⟩ | ⟨z, ⟨hz, hv⟩, hw⟩)
    · rcases hR z hz with h | h
      · exact Or.inl ⟨z, ⟨h, hv⟩, hw⟩
      · exact Or.inr ⟨z.swap, ⟨h, hv⟩, hw⟩
    · rcases hR z hz with h | h
      · exact Or.inr ⟨z, ⟨h, hv⟩, hw⟩
      · exact Or.inl ⟨z.swap, ⟨h, hv⟩, hw⟩
  exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff_left (free A n v) hN) fun w _ _ => (θ w).2.1

open Classical in
/-- An ordered fiber is covered by the forward fiber and the reverse of the opposite fiber. -/
theorem two_way_copies (hR : ∀ z ∈ R, z ∈ Q ∨ z.swap ∈ Q) (a b : Layout.Key) :
    Seam.parallelCount (left A) (right A) R a b ≤
      Seam.parallelCount (left A) (right A) Q a b + Seam.parallelCount (left A) (right A) Q b a := by
  let fiber (X : Finset Pair) (v u : Layout.Key) := X.filter fun z => left A z = v ∧ right A z = u
  have hs : fiber R a b ⊆ fiber Q a b ∪ (fiber Q b a).image Prod.swap := by
    apply subset_union_swap
    intro z hz
    obtain ⟨he, ha, hb⟩ := mem_filter.mp hz
    exact (hR z he).elim (fun h => Or.inl (mem_filter.mpr ⟨h, ha, hb⟩))
      (fun h => Or.inr (mem_filter.mpr ⟨h, hb, ha⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

end TwoWay

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}

open Classical in
/-- On the ascending pool a nonempty ordered fiber belongs to a single pair of
stages, read off its keys. Thus the width bound is not multiplied by the number of bins. -/
theorem asc_copies (W : Design E r charge) : ∀ᶠ n : ℕ in atTop, ∀ v u : Layout.Key,
    Seam.parallelCount (left W.lay) (right W.lay) (asc W.lay n) v u ≤ Far.width (k W n) := by
  filter_upwards [(W.S.tendsto_occ 32).eventually W.aligned.eventually_copies_le_width] with n hn v u
  let X := (asc W.lay n).filter fun z => left W.lay z = v ∧ right W.lay z = u
  rcases X.eq_empty_or_nonempty with hX | ⟨z, hz⟩
  · change X.card ≤ _
    simp [hX]
  · obtain ⟨hz, hl, hr⟩ := mem_filter.mp hz
    obtain ⟨hsum, hsep, _, _⟩ := mem_asc.mp hz
    have hs : W.lay.stage z.1 = v.stage := congrArg Layout.Key.stage hl
    have ht : W.lay.stage z.2 = u.stage := congrArg Layout.Key.stage hr
    have hst : v.stage < u.stage := by omega
    have htj : u.stage ≤ j W n := ht.ge.trans (W.S.occ_mono 32 (show z.2 ≤ n by omega))
    calc
      _ ≤ Seam.parallelCount (left W.lay) (right W.lay) (W.lay.edges v.stage u.stage n) v u :=
        GraphCover.parallelCount_le_tagged (left W.lay) (right W.lay) Layout.Key.stage Layout.Key.stage
          (fun s t => W.lay.edges s t n) (fun _ he => asc_edges he) v u
      _ ≤ copies W.lay v.stage u.stage four := Remote.parallel_le (W.aligned.windows hst.le)
          W.far_localBounds Subset.rfl v u
      _ ≤ Far.width (k W n) := hn v.stage u.stage hst.le htj

end Erdos66.Far.Global
