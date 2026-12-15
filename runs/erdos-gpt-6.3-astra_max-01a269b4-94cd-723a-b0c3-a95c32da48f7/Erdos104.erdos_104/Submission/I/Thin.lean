import Submission.I.Base

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι}

theorem avoid {K : Set (TrioV ι)} (hc : IsCompact K) {S : ℕ → Set (TrioV ι)}
    (hs : ∀ n, thin h (S n)) (hp : ∀ x ∈ K, ∃ n, x ∈ S n) : thin h K := by
  intro δ hd
  let f (n : ℕ) := δ / ((n : ℝ) + 1)
  have hp' (n : ℕ) : 0 < f n - f (n + 1) := by
    exact sub_pos.mpr (div_lt_div_of_pos_left hd (by positivity) (by push_cast; linarith))
  choose U ho hsU hbad using fun n => hs n _ (hp' n)
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U ho fun x hx => by
    obtain ⟨n,hn⟩ := hp x hx
    exact Set.mem_iUnion.mpr ⟨n,hsU n hn⟩
  obtain ⟨N,hN⟩ := t.exists_nat_subset_range
  refine ⟨⋃ n ∈ Finset.range N, U n, isOpen_iUnion fun n => isOpen_iUnion fun _ => ho n, ?_, ?_⟩
  · intro x hx
    obtain ⟨n,hn,hu⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion₂.mpr ⟨n,hN hn,hu⟩
  intro hm
  have hall : ∀ᶠ i in Y.U, ∀ n ∈ Finset.range N,
      ¬ (f n - f (n + 1)) * Y.size i ^ 2 ≤ (labelsAt h (U n) i).card :=
    (eventually_all_finset _).mpr fun n _ => Ultrafilter.eventually_not.mpr (hbad n)
  obtain ⟨i,hi,hi'⟩ := (hm.and hall).exists
  have hs' : labelsAt h (⋃ n ∈ Finset.range N, U n) i ⊆
      (Finset.range N).biUnion (fun n => labelsAt h (U n) i) := by
    intro e he
    obtain ⟨he,hu⟩ := Finset.mem_filter.mp he
    obtain ⟨n,hn,hn'⟩ := Set.mem_iUnion₂.mp hu
    exact Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_filter.mpr ⟨he,hn'⟩⟩
  apply not_lt_of_ge hi
  calc
    _ ≤ ((∑ n ∈ Finset.range N, (labelsAt h (U n) i).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hs').trans Finset.card_biUnion_le)
    _ ≤ ∑ n ∈ Finset.range N, (f n - f (n + 1)) * Y.size i ^ 2 := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun n hn => (lt_of_not_ge (hi' n hn)).le
    _ < _ := by
      rw [← Finset.sum_mul, Finset.sum_range_sub', show f 0 = δ by simp [f]]
      exact mul_lt_mul_of_pos_right (sub_lt_self _ (by unfold f; positivity))
        (sq_pos_of_pos (Y.pos i))

omit [Fintype ι] in
private lemma label_of_mem {S : Set (TrioV ι)} {i : ℕ} {e : Edge}
    (he : e ∈ Y.E i) (hs : h.tag i e ∈ S) : e ∈ labelsAt h S i :=
  Finset.mem_filter.mpr ⟨he,hs⟩

theorem thickC {x : TrioV ι} (hx : x ∈ loci h) {ε : ℝ} (he : 0 < ε)
    (hc : IsCompact (loci h))
    (hit : ∀ K : Set (TrioV ι), IsCompact K → ∀ δ, 0 < δ → mass h K δ → ∃ x ∈ K, x ∈ loci h) :
    ¬ thin h (loci h ∩ Metric.closedBall x ε) := by
  intro ht
  obtain ⟨δ,hd,hm⟩ := hx ε he
  obtain ⟨U,ho,hs,hu⟩ := ht _ (half_pos hd)
  let K := Metric.closedBall x ε \ U
  have hk : mass h K (δ / 2) := by
    filter_upwards [hm, Ultrafilter.eventually_not.mpr hu] with i hi hi'
    have hsub : labelsAt h (Metric.ball x ε) i ⊆ labelsAt h U i ∪ labelsAt h K i := by
      intro e he
      obtain ⟨he,hb⟩ := Finset.mem_filter.mp he
      apply Finset.mem_union.mpr
      by_cases hU : h.tag i e ∈ U
      · exact Or.inl (label_of_mem he hU)
      · exact Or.inr (label_of_mem he ⟨Metric.ball_subset_closedBall hb,hU⟩)
    have hle : δ * Y.size i ^ 2 ≤ (labelsAt h U i).card + (labelsAt h K i).card := by
      apply hi.trans
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    linarith only [hle, lt_of_not_ge hi']
  obtain ⟨y,⟨hy,hny⟩,hl⟩ := hit K ((isCompact_closedBall x ε).diff ho) _ (half_pos hd) hk
  exact hny (hs ⟨hl,hy⟩)

end Erdos104.I
