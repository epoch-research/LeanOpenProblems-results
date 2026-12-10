import Submission.ClustersCut

/-! Split every nonexpanding piece at a sparse cut. Only the smaller side
pays for a split, so the total cut incident to the singleton leaves is
bounded using a binary-logarithm potential. -/

namespace EG.Clustering
open Finset
variable {V : Type*} (G : SimpleGraph V)

open Classical in
/-- The clusters retained from a recursive decomposition. `loss` counts
ordered pairs from uncovered vertices to the entire original set. -/
structure ClusterCover (U : Finset V) (h : ℕ) (C : Finset (Finset V)) : Prop where
  sub : ∀ R ∈ C, R ⊆ U
  separate : (C : Set (Finset V)).PairwiseDisjoint id
  large : ∀ R ∈ C, h ≤ R.card
  expands : ∀ R ∈ C, Expands G R h
  loss : cutSize G (U \ C.biUnion id) U ≤ 2 * h * U.card * Nat.log 2 U.card

private theorem charge_split {a b u h : ℕ} (ht : a + b = u) (ha : a ≠ 0) (hhalf : 2*a ≤ u) :
    2*h*a*Nat.log 2 a + 2*h*b*Nat.log 2 b + 2*(h*a) ≤ 2*h*u*Nat.log 2 u := by
  have h₁ : Nat.log 2 a + 1 ≤ Nat.log 2 u := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) ha]
    exact Nat.log_mono_right (by omega)
  have h₂ : Nat.log 2 b ≤ Nat.log 2 u := Nat.log_mono_right (by omega)
  calc
    _ = 2*h*a*(Nat.log 2 a + 1) + 2*h*b*Nat.log 2 b := by ring
    _ ≤ 2*h*a*Nat.log 2 u + 2*h*b*Nat.log 2 u :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ = _ := by rw [← ht]; ring

open Classical in
private theorem merge_cover {U A B : Finset V} {P Q : Finset (Finset V)} {h : ℕ}
    (hd : Disjoint A B) (hu : A ∪ B = U) (ha : A.card ≠ 0) (hhalf : 2 * A.card ≤ U.card)
    (hcut : cutSize G A B ≤ h * A.card)
    (p : ClusterCover G A h P) (q : ClusterCover G B h Q) : ClusterCover G U h (P ∪ Q) := by
  classical
  have hA : A ⊆ U := hu ▸ subset_union_left
  have hB : B ⊆ U := hu ▸ subset_union_right
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    exact (mem_union.mp hR).elim (fun hR => (p.sub R hR).trans hA) (fun hR => (q.sub R hR).trans hB)
  · rw [coe_union]
    exact p.separate.union q.separate (fun i hi j hj _ => hd.mono (p.sub i hi) (q.sub j hj))
  · intro R hR; exact (mem_union.mp hR).elim (p.large R) (q.large R)
  · intro R hR; exact (mem_union.mp hR).elim (p.expands R) (q.expands R)
  let L := A \ P.biUnion id
  let M := B \ Q.biUnion id
  have hl : L ⊆ A := sdiff_subset
  have hm : M ⊆ B := sdiff_subset
  have hsub : U \ (P ∪ Q).biUnion id ⊆ L ∪ M := by
    rw [← hu, union_biUnion]
    intro v hv
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
    rcases mem_union.mp hv with h | h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun hm => hn (mem_union_left _ hm)⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h, fun hm => hn (mem_union_right _ hm)⟩)
  have hcostL : cutSize G L A ≤ _ := p.loss
  have hcostM : cutSize G M B ≤ _ := q.loss
  have hcrossL := (cut_mono_left G hl B).trans hcut
  have hcrossM := (cut_mono_left G hm A).trans ((cut_comm G B A).le.trans hcut)
  have hcard : A.card + B.card = U.card := hu ▸ (card_union_of_disjoint hd).symm
  calc
    _ ≤ cutSize G (L ∪ M) U := cut_mono_left G hsub U
    _ = (cutSize G L A + cutSize G L B) + (cutSize G M A + cutSize G M B) := by
      rw [cut_union_left G (hd.mono hl hm), ← hu, cut_union_right G L hd, cut_union_right G M hd]
    _ ≤ 2*h*A.card*Nat.log 2 A.card + 2*h*B.card*Nat.log 2 B.card + 2*(h*A.card) := by omega
    _ ≤ _ := charge_split hcard ha hhalf

private theorem small_cut {U : Finset V} (h : U.card ≤ 1) : cutSize G U U = 0 := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · rw [card_eq_zero.mp h]; simp [cutSize]
  · obtain ⟨v, rfl⟩ := card_eq_one.mp h
    simp [cutSize, degIn]

private theorem large_of_expands {U : Finset V} {h : ℕ} (hn : 2 ≤ U.card)
    (he : Expands G U h) : h ≤ U.card := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < U.card by omega)
  have ha := he {v} (singleton_subset_iff.mpr hv) (by simpa using hn)
  have hb : h ≤ degIn G (U \ {v}) v := by simpa [cutSize] using ha
  exact hb.trans ((degree_le_card G _ _).trans (card_le_card sdiff_subset))

/-- The nonsingleton leaves form a cluster cover with logarithmic loss. -/
theorem expanding_cover (U : Finset V) (h : ℕ) : ∃ C, ClusterCover G U h C := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hn : 2 ≤ U.card
    · by_cases he : Expands G U h
      · refine ⟨{U}, ⟨by simp, by simp, ?_, by simpa using he, ?_⟩⟩
        · simpa using large_of_expands G hn he
        · simp [cutSize]
      · unfold Expands at he
        push Not at he
        obtain ⟨A, hA, hhalf, hcut⟩ := he
        let B := U \ A
        have hB : B ⊆ U := sdiff_subset
        have ha : A.card ≠ 0 := fun hz => by simp [hz] at hcut
        have hcard : B.card + A.card = U.card := card_sdiff_add_card_eq_card hA
        have hltA : A.card < U.card := by omega
        have hltB : B.card < U.card := by omega
        obtain ⟨P, p⟩ := ih A (Finset.ssubset_iff_subset_ne.mpr ⟨hA, fun he => hltA.ne (congrArg card he)⟩)
        obtain ⟨Q, q⟩ := ih B (Finset.ssubset_iff_subset_ne.mpr ⟨hB, fun he => hltB.ne (congrArg card he)⟩)
        exact ⟨P ∪ Q, merge_cover G disjoint_sdiff (union_sdiff_of_subset hA) ha hhalf hcut.le p q⟩
    · refine ⟨∅, ⟨by simp, by simp, by simp, by simp, ?_⟩⟩
      simp [small_cut G (show U.card ≤ 1 by omega)]

/-- A disjoint family of clusters each of order at least `h`. -/
theorem ClusterCover.packed {U : Finset V} {h : ℕ} {C : Finset (Finset V)}
    (p : ClusterCover G U h C) : C.card * h ≤ U.card := by
  classical
  calc
    _ = ∑ _R ∈ C, h := by simp
    _ ≤ ∑ R ∈ C, R.card := sum_le_sum p.large
    _ = (C.biUnion id).card := (card_biUnion p.separate).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr p.sub)

end EG.Clustering
