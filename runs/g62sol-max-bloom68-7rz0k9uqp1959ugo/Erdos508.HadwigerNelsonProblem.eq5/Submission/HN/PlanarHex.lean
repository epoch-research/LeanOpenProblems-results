import Submission.HN.Core
import Submission.HN.PlanarCompact
import Submission.HN.PlanarSquare
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous Hex

A compact cut with no component across two opposite sides can be split into two compact
pieces. Urysohn's lemma then gives a separating function that does not vanish on the cut.
The square sign theorem guarantees a dual crossing in the zero set of that function.
-/

open Set Topology

namespace HN.Planar

private theorem exists_sign_separator {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {K A B : Set X} (hK : IsClosed K) (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B)
    (h : ¬ ∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧ (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty) :
    ∃ f : C(X, ℝ), (∀ x ∈ A, f x = -1) ∧ (∀ x ∈ B, f x = 1) ∧ ∀ x ∈ K, f x ≠ 0 := by
  obtain ⟨L, R, hL, hR, hLR, hdis, hLB, hRA⟩ := exists_compact_partition hK.isCompact hA hB
    (fun x hx => by
      by_contra hxb
      exact h ⟨_, connectedComponentIn_subset K x, isCompact_connectedComponentIn hK.isCompact x,
        isConnected_connectedComponentIn_iff.mpr hx.1, ⟨x, mem_connectedComponentIn hx.1, hx.2⟩,
        not_disjoint_iff_nonempty_inter.mp hxb⟩)
  have hd' : Disjoint (A ∪ L) (B ∪ R) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hd, hRA.symm⟩, hLB, hdis⟩
  obtain ⟨v, hv₀, hv₁, _⟩ := exists_continuous_zero_one_of_isClosed
    (hA.union hL.isClosed) (hB.union hR.isClosed) hd'
  let f : C(X, ℝ) := ⟨fun x => 2 * v x - 1, (continuous_const.mul v.continuous).sub continuous_const⟩
  have hf₀ (x) (hx : x ∈ A ∪ L) : f x = -1 := by
    change 2 * v x - 1 = -1
    have hv : v x = 0 := hv₀ hx
    norm_num [hv]
  have hf₁ (x) (hx : x ∈ B ∪ R) : f x = 1 := by
    change 2 * v x - 1 = 1
    have hv : v x = 1 := hv₁ hx
    norm_num [hv]
  refine ⟨f, fun x hx => hf₀ x (Or.inl hx), fun x hx => hf₁ x (Or.inl hx), ?_⟩
  intro x hx
  rw [← hLR] at hx
  rcases hx with hx | hx
  · rw [hf₀ x (Or.inr hx)]
    norm_num
  · rw [hf₁ x (Or.inr hx)]
    norm_num

/-- A continuous function strictly negative on the left and positive on the right has a
compact connected set of zeros meeting both horizontal sides. -/
theorem square_zero_set_crossing {f : Square → ℝ} (hf : Continuous f)
    (hl : ∀ x ∈ leftSide, f x < 0) (hr : ∀ x ∈ rightSide, 0 < f x) :
    ∃ C ⊆ {x | f x = 0}, IsCompact C ∧ IsConnected C ∧
      (C ∩ bottomSide).Nonempty ∧ (C ∩ topSide).Nonempty := by
  by_contra h
  obtain ⟨g, hg₀, hg₁, hgn⟩ := exists_sign_separator (isClosed_eq hf continuous_const)
    isClosed_bottomSide isClosed_topSide disjoint_bottom_top h
  obtain ⟨x, hx, h'x⟩ := square_intermediate_value hf g.continuous
    (fun x hx => (hl x hx).le) (fun x hx => (hr x hx).le)
    (fun x hx => by rw [hg₀ x hx]; norm_num) (fun x hx => by rw [hg₁ x hx]; norm_num)
  exact hgn x hx h'x

/-- Closed/open continuous Hex, with compact continua in either alternative. -/
theorem continuous_hex_compact {K : Set Square} (hK : IsClosed K) :
    (∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧ (C ∩ leftSide).Nonempty ∧ (C ∩ rightSide).Nonempty) ∨
    (∃ C ⊆ Kᶜ, IsCompact C ∧ IsConnected C ∧ (C ∩ bottomSide).Nonempty ∧ (C ∩ topSide).Nonempty) := by
  classical
  by_cases h : ∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧
      (C ∩ leftSide).Nonempty ∧ (C ∩ rightSide).Nonempty
  · exact Or.inl h
  · obtain ⟨f, hf₀, hf₁, hfn⟩ :=
      exists_sign_separator hK isClosed_leftSide isClosed_rightSide disjoint_left_right h
    obtain ⟨C, hC, hc, hconn, hb, ht⟩ := square_zero_set_crossing f.continuous
      (fun x hx => by rw [hf₀ x hx]; norm_num) (fun x hx => by rw [hf₁ x hx]; norm_num)
    exact Or.inr ⟨C, fun x hx hxK => hfn x hxK (hC hx), hc, hconn, hb, ht⟩

/-- Closed/open continuous Hex; the open-complement crossing can be taken to be a path. -/
theorem continuous_hex {K : Set Square} (hK : IsClosed K) :
    (∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧ (C ∩ leftSide).Nonempty ∧ (C ∩ rightSide).Nonempty) ∨
    (∃ x ∈ bottomSide, ∃ y ∈ topSide, JoinedIn Kᶜ x y) := by
  rcases continuous_hex_compact hK with hc | ⟨C, hC, _, hc, ⟨x, hx, hb⟩, ⟨y, hy, ht⟩⟩
  · exact Or.inl hc
  · right
    have hs := hc.isPreconnected.subset_connectedComponentIn hx hC
    have hpc : IsPathConnected (connectedComponentIn Kᶜ x) :=
      (hK.isOpen_compl.connectedComponentIn (x := x)).isConnected_iff_isPathConnected.mp
        (isConnected_connectedComponentIn_iff.mpr (hC hx))
    exact ⟨x, hb, y, ht, (hpc.joinedIn _ (hs hx) _ (hs hy)).mono (connectedComponentIn_subset _ _)⟩

/-- Transport continuous Hex along a chart of the square. The cut need only be closed
when pulled back to the square. -/
theorem continuous_hex_image {X : Type*} [TopologicalSpace X] {f : Square → X}
    (hf : Continuous f) {K : Set X} (hK : IsClosed (f ⁻¹' K)) :
    (∃ C ⊆ range f ∩ K, IsCompact C ∧ IsConnected C ∧
      (C ∩ f '' leftSide).Nonempty ∧ (C ∩ f '' rightSide).Nonempty) ∨
    (∃ x ∈ f '' bottomSide, ∃ y ∈ f '' topSide, JoinedIn (range f \ K) x y) := by
  rcases continuous_hex hK with ⟨C, hC, hcomp, hc, ⟨x, hx, hl⟩, ⟨y, hy, hr⟩⟩ |
    ⟨x, hx, y, hy, hj⟩
  · exact Or.inl ⟨f '' C, (by rintro _ ⟨z, hz, rfl⟩; exact ⟨mem_range_self z, hC hz⟩),
      hcomp.image hf, hc.image f hf.continuousOn,
      ⟨f x, mem_image_of_mem _ hx, mem_image_of_mem _ hl⟩,
      ⟨f y, mem_image_of_mem _ hy, mem_image_of_mem _ hr⟩⟩
  · exact Or.inr ⟨f x, mem_image_of_mem _ hx, f y, mem_image_of_mem _ hy, (hj.map hf).mono
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨mem_range_self z, hz⟩)⟩

end HN.Planar
