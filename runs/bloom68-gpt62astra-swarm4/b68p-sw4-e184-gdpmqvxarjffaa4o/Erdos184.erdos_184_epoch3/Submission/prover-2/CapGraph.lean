import Submission.DenseDef

/-! # Capped intercluster approximation

Choose a capped supply once per unordered pair of distinct clusters. Rich pairs
keep all their edges. In a poor pair keep just the supply, or no edges at all
if the supply is tiny. The exceptional sets are unions over ordered cluster
pairs, so the accounting applies to either orientation of a deleted edge.
-/

namespace Erdos184
noncomputable section
open Finset

variable {W K : Type*}

private def revLinks (F : Finset (W × W)) : Finset (W × W) :=
  F.map (Equiv.prodComm W W).toEmbedding

@[simp] private theorem mem_revLinks {F : Finset (W × W)} {x y : W} :
    (x,y) ∈ revLinks F ↔ (y,x) ∈ F := mem_map_equiv

@[simp] private theorem card_revLinks (F : Finset (W × W)) :
    (revLinks F).card = F.card := card_map _

@[simp] private theorem revLinks_empty : revLinks (∅ : Finset (W × W)) = ∅ := map_empty _

@[simp] private theorem revLinks_revLinks (F : Finset (W × W)) : revLinks (revLinks F) = F := by
  ext ⟨x,y⟩; simp only [mem_revLinks]

private theorem load_revLinks {U : Type*} (f : W × W → U) (F : Finset (W × W)) (x : U) :
    linkLoad f (revLinks F) x = linkLoad (fun p => f p.swap) F x := by
  classical
  unfold linkLoad revLinks
  rw [filter_map, card_map]
  exact congrArg Finset.card (filter_congr fun _ _ => Iff.rfl)

private theorem revCap {C F : Finset (W × W)} {M L : ℕ} {U V : Finset W}
    (h : CapSupply C F M L U V) : CapSupply (revLinks C) (revLinks F) M L V U := by
  constructor
  · rintro ⟨x,y⟩ hp
    exact mem_revLinks.mpr (h.sub (mem_revLinks.mp hp))
  · simpa only [card_revLinks] using h.size
  · intro x
    rw [load_revLinks]; exact h.rightBound x
  · intro y
    rw [load_revLinks]; exact h.leftBound y
  · simpa only [card_revLinks] using h.smallRight
  · simpa only [card_revLinks] using h.smallLeft
  · rintro hlt ⟨x,y⟩ hc hf
    rw [card_revLinks] at hlt
    exact (h.poorCover hlt (y,x) (mem_revLinks.mp hc) (fun hp => hf (mem_revLinks.mpr hp))).symm

variable [Fintype W]

/-- The diagonal is empty: internal edges are not subject to a supply cap. -/
private def crossLinks (H : SimpleGraph W) (cl : W → K) (i j : K) : Finset (W × W) := by
  classical exact if i = j then ∅ else clusterLinks H (cell cl i) (cell cl j)

private theorem mem_crossLinks {H : SimpleGraph W} {cl : W → K} {i j : K} {x y : W} :
    (x,y) ∈ crossLinks H cl i j ↔ cl x = i ∧ cl y = j ∧ H.Adj x y ∧ i ≠ j := by
  by_cases h : i = j <;> simp [crossLinks, h]

private theorem rev_crossLinks (H : SimpleGraph W) (cl : W → K) (i j : K) :
    revLinks (crossLinks H cl i j) = crossLinks H cl j i := by
  ext ⟨x,y⟩
  simp only [mem_revLinks, mem_crossLinks]
  exact ⟨fun ⟨hy,hx,ha,hij⟩ => ⟨hx,hy,ha.symm,hij.symm⟩,
    fun ⟨hx,hy,ha,hji⟩ => ⟨hy,hx,ha.symm,hji.symm⟩⟩

/-- `sat i j` is the exceptional set on the `i` shore of the pair `i,j`.
Reversing the pair interchanges the two exceptional sets. -/
private theorem symmetric_caps [Fintype K] (H : SimpleGraph W) (cl : W → K) (M L : ℕ) :
    ∃ (raw : K → K → Finset (W × W)) (sat : K → K → Finset W),
      (∀ i j, CapSupply (crossLinks H cl i j) (raw i j) M L (sat i j) (sat j i)) ∧
      (∀ i j, raw j i = revLinks (raw i j)) := by
  classical
  let : LinearOrder K := (Fintype.equivFin K).linearOrder
  let P := {p : K × K // p.1 < p.2}
  have caps (p : P) := capped_links (crossLinks H cl p.val.1 p.val.2) M L
  choose F U V hF using caps
  let raw (i j : K) := if h : i < j then F ⟨(i,j),h⟩ else
    if h : j < i then revLinks (F ⟨(j,i),h⟩) else ∅
  let sat (i j : K) := if h : i < j then U ⟨(i,j),h⟩ else
    if h : j < i then V ⟨(j,i),h⟩ else ∅
  refine ⟨raw, sat, ?_, ?_⟩
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simpa only [raw, sat, dif_pos h, dif_neg h.not_gt] using hF ⟨(i,j),h⟩
    · simp only [raw, sat, lt_irrefl, ↓reduceDIte, crossLinks]
      constructor <;> simp [linkLoad]
    · simpa only [rev_crossLinks, raw, sat, dif_pos h, dif_neg h.not_gt] using
        revCap (hF ⟨(j,i),h⟩)
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [raw, dif_pos h, dif_neg h.not_gt]
    · simp [raw]
    · simp only [raw, dif_pos h, dif_neg h.not_gt, revLinks_revLinks]

private theorem load_le_of_subset {U D : Type*} (f : U → D) {B C : Finset U}
    (h : B ⊆ C) (x : D) : linkLoad f B x ≤ linkLoad f C x := by
  classical exact card_le_card (filter_subset_filter _ h)

/-- Summing weighted cardinality bounds does not require dividing by the weight. -/
private theorem weighted_union {I U : Type*} [Fintype I] [DecidableEq U] (S : I → Finset U) (w b : ℕ)
    (h : ∀ i, w * (S i).card ≤ b) :
    w * (univ.biUnion S).card ≤ Fintype.card I * b := by
  calc
    w * (univ.biUnion S).card ≤ w * ∑ i, (S i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, w * (S i).card := mul_sum ..
    _ ≤ ∑ _i : I, b := sum_le_sum fun i _ => h i
    _ = Fintype.card I * b := by simp

/-- Approximate a graph with sturdy nonsingleton clusters by symmetric capped
supplies, paying only saturated vertices and the ordered links of tiny pairs. -/
theorem cluster_approximation {W K : Type*} [Fintype W] [Fintype K] (H : SimpleGraph W)
    (cl : W → K) (s L M T : ℕ) (hT : T ≤ M)
    (hr : ∀ k, ClusterSturdy H s (cell cl k)) (hs : ∀ k, 2 ≤ (cell cl k).card) :
    ∃ (A : SimpleGraph W) (supply : K → K → Finset (W × W))
      (Z : Finset W) (E : Finset (W × W)),
      A ≤ H ∧ ClusterApprox A cl s L M T supply ∧
      L * Z.card ≤ 2 * (Fintype.card K)^2 * M ∧
      E.card ≤ 2 * (Fintype.card K)^2 * T ∧
      (∀ x y, H.Adj x y → ¬ A.Adj x y → x ∈ Z ∨ y ∈ Z ∨ (x,y) ∈ E) := by
  classical
  obtain ⟨raw, sat, cap, flip⟩ := symmetric_caps H cl M L
  let supply (i j : K) := if T ≤ (raw i j).card then raw i j else ∅
  let tiny (i j : K) := if T ≤ (raw i j).card then ∅ else raw i j
  have sub (i j : K) : supply i j ⊆ raw i j := by dsimp only [supply]; split_ifs <;> simp
  have rev (i j : K) : supply j i = revLinks (supply i j) := by
    dsimp only [supply]
    rw [flip i j, card_revLinks]; split_ifs <;> simp
  have sym (i j : K) (x y : W) : (x,y) ∈ supply i j ↔ (y,x) ∈ supply j i := by
    rw [rev i j, mem_revLinks]
  let A : SimpleGraph W := {
    Adj x y := H.Adj x y ∧ (cl x = cl y ∨ M ≤ (supply (cl x) (cl y)).card ∨
      (x,y) ∈ supply (cl x) (cl y))
    symm := ⟨by
      rintro x y ⟨hxy, h | h | h⟩
      · exact ⟨hxy.symm, Or.inl h.symm⟩
      · exact ⟨hxy.symm, Or.inr (Or.inl (by rwa [rev (cl x) (cl y), card_revLinks]))⟩
      · exact ⟨hxy.symm, Or.inr (Or.inr ((sym _ _ _ _).mp h))⟩⟩
    loopless := ⟨fun _ h => H.irrefl h.1⟩ }
  let Z := univ.biUnion fun p : K × K => sat p.1 p.2
  let E := univ.biUnion fun p : K × K => tiny p.1 p.2
  have budget (b : ℕ) : Fintype.card (K × K) * b ≤ 2 * (Fintype.card K)^2 * b := by
    simp only [Fintype.card_prod, pow_two, mul_assoc]; omega
  refine ⟨A, supply, Z, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; exact h.1
  · constructor
    · intro i S hS
      apply (hr i S hS).trans
      apply card_le_card
      rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy,h⟩ := mem_clusterLinks.mp hxy
      have hcl : cl x = cl y := (mem_cell.mp (hS hx)).trans (mem_cell.mp (mem_sdiff.mp hy).1).symm
      exact mem_clusterLinks.mpr ⟨hx,hy,h,Or.inl hcl⟩
    · exact hs
    · rintro i j ⟨x,y⟩ hp
      obtain ⟨hx,hy,h,hij⟩ := mem_crossLinks.mp ((cap i j).sub (sub i j hp))
      refine ⟨hx,hy,⟨h,Or.inr (Or.inr ?_)⟩,hij⟩
      rwa [hx,hy]
    · intro i
      have h := (sub i i).trans (cap i i).sub
      simpa [crossLinks] using h
    · exact sym
    · intro i j; exact (card_le_card (sub i j)).trans (cap i j).size
    · intro i j; dsimp only [supply]; split_ifs with h
      · exact Or.inr h
      · exact Or.inl rfl
    · intro i j x; exact (load_le_of_subset _ (sub i j) x).trans ((cap i j).leftBound x)
    · intro i j y; exact (load_le_of_subset _ (sub i j) y).trans ((cap i j).rightBound y)
    · intro i j hij
      by_cases hrich : M ≤ (supply i j).card
      · exact Or.inl hrich
      · refine Or.inr ?_
        intro x y hx hy ha
        simpa only [hx, hy, hij, hrich, false_or] using ha.2
  · apply le_trans _ (budget M)
    exact weighted_union (fun p : K × K => sat p.1 p.2) L M
      (fun p => (cap p.1 p.2).smallLeft.trans (cap p.1 p.2).size)
  · have bound (p : K × K) : 1 * (tiny p.1 p.2).card ≤ T := by
      dsimp only [tiny]; split_ifs with h
      · simp
      · simp only [one_mul]; omega
    apply le_trans _ (budget T)
    simpa only [one_mul, E] using weighted_union (fun p : K × K => tiny p.1 p.2) 1 T bound
  · intro x y hxy hdel
    have hne : cl x ≠ cl y := fun h => hdel ⟨hxy, Or.inl h⟩
    have hnrich : ¬ M ≤ (supply (cl x) (cl y)).card := fun h => hdel ⟨hxy, Or.inr (Or.inl h)⟩
    have hns : (x,y) ∉ supply (cl x) (cl y) := fun h => hdel ⟨hxy, Or.inr (Or.inr h)⟩
    have hpoor : (raw (cl x) (cl y)).card < M := by
      apply lt_of_not_ge
      intro h
      exact hnrich (by simpa only [supply, if_pos (hT.trans h)] using h)
    by_cases hp : (x,y) ∈ raw (cl x) (cl y)
    · have ht : ¬ T ≤ (raw (cl x) (cl y)).card := fun h => hns (by simpa [supply, h] using hp)
      refine Or.inr (Or.inr (mem_biUnion.mpr ⟨(cl x,cl y), mem_univ _, ?_⟩))
      simpa only [tiny, if_neg ht] using hp
    · have hc : (x,y) ∈ crossLinks H cl (cl x) (cl y) := mem_crossLinks.mpr ⟨rfl,rfl,hxy,hne⟩
      rcases (cap (cl x) (cl y)).poorCover hpoor (x,y) hc hp with h | h
      · exact Or.inl (mem_biUnion.mpr ⟨(cl x,cl y), mem_univ _, h⟩)
      · exact Or.inr (Or.inl (mem_biUnion.mpr ⟨(cl y,cl x), mem_univ _, h⟩))

end
end Erdos184
