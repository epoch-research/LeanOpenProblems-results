import Submission.Cores
import Submission.Clusters
import Submission.Cost

/-! # Bookkeeping for the two-threshold reduction

The tight core `K` sits inside a buffer `T`. Only edges outside the induced
buffer are collapsed, and only edges wholly inside `K` are used for lifting.
-/

namespace EG.GeneralAux
open Finset

theorem on_inside {S : Vert} {E : Edges} (hOn : On S E) (T : Vert) : On T (inside E T) := by
  classical
  intro e he
  exact ⟨(hOn e (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩

/-- Restricting edges does not change a neighborhood tested wholly within the restriction. -/
theorem nb_inside {E : Edges} {X T : Vert} {x : ℕ} (hx : x ∈ T) (hXT : X ⊆ T) :
    nb (inside E T) X x = nb E X x := by
  classical
  exact filter_congr fun y hy => ⟨fun he => (mem_filter.mp he).1,
    fun he => mem_filter.mpr ⟨he, Sym2.ball.mpr ⟨hx, hXT hy⟩⟩⟩

/-- Use the degree threshold *relative to the tight core* when clustering. Thus
part sizes are bounded below on the original `N` scale, not on the `K.card` scale. -/
theorem tight_parts {E : Edges} {K T : Vert} {N c : ℝ} (hKT : K ⊆ T)
    (hKN : (K.card : ℝ) ≤ N) (hk : 0 < (K.card : ℝ)) (hc : 0 < c)
    (hdeg : CoreDegree E K (N * c)) :
    ∃ P : Finset Vert, (P : Set Vert).PairwiseDisjoint id ∧ P.biUnion id = K ∧
      (∀ A ∈ P, N * c / 2 ≤ A.card ∧ CutDense (inside E T) A (2 * (c / 8))) ∧
      (P.card : ℝ) ≤ 2 / c := by
  let r := N * c / K.card
  have hcr : c ≤ r := (le_div_iff₀ hk).mpr ((mul_comm c _).le.trans (mul_le_mul_of_nonneg_right hKN hc.le))
  have hr : r * K.card = N * c := div_mul_cancel₀ _ hk.ne'
  obtain ⟨P, hdisj, hcover, hpart, hq⟩ := clusters_half (hc.trans_le hcr)
    (E := inside E T) (S := K) (by
      intro x hx; rw [hr, nb_inside (hKT hx) hKT]; exact hdeg x hx)
    (card_pos.mp (Nat.cast_pos.mp hk))
  refine ⟨P, hdisj, hcover, ?_, hq.trans (div_le_div_of_nonneg_left (by norm_num) hc hcr)⟩
  intro A hA
  refine ⟨by simpa only [hr] using (hpart A hA).1.le, ?_⟩
  have ha : 2 * (c / 8) ≤ r / 2 := by linarith only [hc, hcr]
  intro X hX
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans ((hpart A hA).2 X hX)

/-- At a low tight-core vertex all incidences of the off-buffer graph go outside `T`. -/
theorem low_off_degree {S K T : Vert} {E : Edges} {d : ℝ} (hKT : K ⊆ T) {x : ℕ}
    (hx : x ∈ K \ coreExceptional S E K T d) : (nb (E \ inside E T) S x).card ≤ ⌊d⌋₊ := by
  classical
  obtain ⟨hxK, hxH⟩ := mem_sdiff.mp hx
  have hout : ((nb E (S \ T) x).card : ℝ) ≤ d := le_of_not_gt fun h => hxH (mem_filter.mpr ⟨hxK, h⟩)
  have sub : nb (E \ inside E T) S x ⊆ nb E (S \ T) x := by
    intro y hy
    obtain ⟨hyS, hxy⟩ := mem_filter.mp hy
    obtain ⟨he, ho⟩ := mem_sdiff.mp hxy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyS, fun hyT => ho (mem_filter.mpr
      ⟨he, Sym2.ball.mpr ⟨hKT hxK, hyT⟩⟩)⟩, he⟩
  exact Nat.le_floor ((Nat.cast_le.mpr (card_le_card sub)).trans hout)

/-- Charge *all* nonexceptional vertices of the tight core in the bulk size estimate. -/
theorem quotient_order {S K W H : Vert} {P : Finset Vert} (hHK : H ⊆ K)
    (hcover : P.biUnion id = K)
    (hW : W.card + (∑ A ∈ P, (A \ H).card) ≤ S.card + P.card) :
    W.card + K.card ≤ S.card + H.card + P.card := by
  have sub : K \ H ⊆ P.biUnion (fun A => A \ H) := by
    intro x hx
    obtain ⟨hxK, hxH⟩ := mem_sdiff.mp hx
    rw [← hcover] at hxK
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hxK
    exact mem_biUnion.mpr ⟨A, hA, mem_sdiff.mpr ⟨hxA, hxH⟩⟩
  have low := (card_le_card sub).trans card_biUnion_le
  have total := card_sdiff_add_card_eq_card hHK
  omega

/-- A tight-core vertex can afford the lifting loss. Other buffer vertices lose
no neighbors at all, since both ends of every lifting edge are in the tight core. -/
theorem buffer_degree {E U : Edges} {K T : Vert} {strong weak loss : ℝ}
    (hKT : K ⊆ T) (hstrong : CoreDegree E K strong) (hweak : CoreDegree E T weak)
    (hsupp : ∀ e ∈ U, ∀ v ∈ e, v ∈ K) (hdeg : ∀ x, ((nb U T x).card : ℝ) ≤ loss)
    (hgap : weak + loss ≤ strong) : CoreDegree (inside E T \ U) T weak := by
  classical
  intro x hx
  have diff : nb (inside E T \ U) T x = nb (inside E T) T x \ nb U T x := by
    ext y; simp only [nb, mem_filter, mem_sdiff]; tauto
  rw [diff, nb_inside hx (Subset.refl T)]
  by_cases hxK : x ∈ K
  · have hsub : nb E K x ⊆ nb E T x := filter_subset_filter _ hKT
    have hhi := (hstrong x hxK).trans (Nat.cast_le.mpr (card_le_card hsub))
    have count : ((nb E T x).card : ℝ) ≤ ((nb E T x \ nb U T x).card : ℝ) + (nb U T x).card := by
      exact_mod_cast card_le_card_sdiff_add_card
    linarith only [hhi, count, hdeg x, hgap]
  · have hu : nb U T x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hxK (hsupp _ (mem_filter.mp hy).2 x (Sym2.mem_mk_left x y))
    simpa only [hu, sdiff_empty] using hweak x hx

/-- Lifted boundary pieces and unused buffer pieces together pay for exactly the original edges. -/
theorem reassemble {E J U : Edges} (hJ : J ⊆ E) (hU : U ⊆ J) :
    cost E ≤ cost ((E \ J) ∪ U) + cost (J \ U) := by
  have hd : Disjoint ((E \ J) ∪ U) (J \ U) := Finset.disjoint_union_left.mpr
    ⟨(sdiff_disjoint : Disjoint (E \ J) J).mono_right sdiff_subset, disjoint_sdiff⟩
  have cover : ((E \ J) ∪ U) ∪ (J \ U) = E := by
    rw [Finset.union_assoc, union_sdiff_of_subset hU, sdiff_union_of_subset hJ]
  exact (congrArg cost cover.symm).le.trans (cost_union_le hd)

end EG.GeneralAux
