import Submission.T.Base

/-! Distinct marked edges have disjoint sets of dots. -/
noncomputable section
namespace Erdos104.T
open Erdos104 D A M W Filter Topology

theorem dots_iff {e : Edge} {p : Pair} : p ∈ dots e ↔ ∃ i j : R, i ≠ j ∧ p = (v e i, v e j) := by
  constructor
  · intro hp
    rcases p with ⟨a, b⟩
    obtain ⟨ha, hb, hne⟩ := mem_pairs.mp hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨i, j, hne, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact mem_pairs.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_image_of_mem _ (Finset.mem_univ j), hij⟩

theorem dotted {D : ℝ} {n : Net D} {E : System} (h : Marks n E) :
    (marked E ⊆ n.P) ∧ (∀ e ∈ E, ∀ p ∈ dots e, n.x p = n.p e) ∧
    (∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ dots e, p ∈ dots f → e = f) := by
  have hit : ∀ e ∈ E, ∀ p ∈ dots e, n.x p = n.p e := by
    intro e he p hp
    obtain ⟨i, j, hij, rfl⟩ := dots_iff.mp hp
    exact h.hit e he i j hij
  refine ⟨?_, hit, ?_⟩
  · intro p hp
    obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, j, hij, rfl⟩ := dots_iff.mp hpe
    exact h.pair he hij
  · intro e he f hf p hpe hpf
    exact h.unique he hf ((hit e he p hpe).symm.trans (hit f hf p hpf))

theorem prune_cost {D : ℝ} {n : Net D} {E : System} (h : Marks n E) {P : Finset Pair}
    (hp : P = n.P) (a b : Finset Pair) (hs : a ⊆ P) (ht : b ⊆ P) :
    ((E.filter (fun e => dots e ⊆ a)).card:ℝ) ≤ (E.filter (fun e => dots e ⊆ a \ b)).card +
      ∑ p ∈ P, flag b p * flag (marked (E.filter (fun e => dots e ⊆ a))) p := by
  subst P
  have hP : a ∪ b ⊆ n.P := Finset.union_subset hs ht
  let F := E.filter (fun e => dots e ⊆ a)
  let G := E.filter (fun e => dots e ⊆ a \ b)
  let S := n.P.filter (fun p => p ∈ b ∧ p ∈ marked F)
  have hGF : G ⊆ F := by
    intro e he
    obtain ⟨he, hsub⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he, hsub.trans Finset.sdiff_subset⟩
  -- Charge each removed edge to one of its dots in b.
  have witness : ∀ e ∈ F \ G, ∃ p, p ∈ dots e ∧ p ∈ S := by
    intro e he
    obtain ⟨hef, heg⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hee, hea⟩ := Finset.mem_filter.mp hef
    have hn : ¬dots e ⊆ a \ b := fun hsub => heg (Finset.mem_filter.mpr ⟨hee, hsub⟩)
    obtain ⟨p, hpe, hpn⟩ := Finset.not_subset.mp hn
    have hpb : p ∈ b := by
      by_contra hnb
      exact hpn (Finset.mem_sdiff.mpr ⟨hea hpe, hnb⟩)
    exact ⟨p, hpe, Finset.mem_filter.mpr ⟨hP (Finset.mem_union_right _ hpb),
      hpb, Finset.mem_biUnion.mpr ⟨e, hef, hpe⟩⟩⟩
  choose! f hd hf using witness
  have bound : (F \ G).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn f hf ?_
    intro e he g hg heq
    have disj := (dotted (h.sub (show F ⊆ E from Finset.filter_subset _ _))).2.2
    apply disj e (Finset.mem_sdiff.mp he).1 g (Finset.mem_sdiff.mp hg).1 (f e) (hd e he)
    rw [heq]
    exact hd g hg
  have hsum : (∑ p ∈ n.P, flag b p * flag (marked F) p) = (S.card : ℝ) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl ?_
    intro p _
    by_cases hb : p ∈ b <;> simp [flag, hb]
  rw [hsum, ← Nat.cast_add]
  apply Nat.cast_le.mpr
  have eq := Finset.card_sdiff_add_card_eq_card hGF
  change F.card ≤ G.card + S.card
  omega

end Erdos104.T
