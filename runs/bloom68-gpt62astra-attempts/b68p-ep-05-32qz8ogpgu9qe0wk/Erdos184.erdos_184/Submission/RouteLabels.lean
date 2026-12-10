import Submission.Stages

/-! # Port owners and the label budget

A class at `i` uses the groups of the entire marked prefix. These groups
are disjoint even across levels, and each still has its original width.
-/
namespace EG184.Routing
open Finset

variable {l b : ℕ} {s : Scales l b} {m : Marks l} {E : ES} {A : Block}

lemma price_pos (hb : 64 ≤ b) (i : Fin l) : 0 < s.p i :=
  (by omega : 0 < b).trans_le (s.low i)

lemma price_halves (sep : ScaleSep) (hb : 64 ≤ b) {i j : Fin l} (hij : i < j) :
    2 * s.p j ≤ s.p i :=
  (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 20 ≠ 0) (s.p j))).trans (sep s hb i j hij)

lemma price_anti (sep : ScaleSep) (hb : 64 ≤ b) : Antitone s.p := by
  intro i j hij
  rcases hij.lt_or_eq with h | rfl
  · have := price_halves (s := s) sep hb h; omega
  · exact le_rfl

lemma cap_halves (sep : ScaleSep) (hb : 64 ≤ b) {i j : Fin l} (hij : i < j) :
    2 * (s.p j)^4 ≤ (s.p i)^4 := calc
  _ ≤ 2 * (s.p j)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (price_pos hb j) (by decide))
  _ ≤ s.p i := sep s hb i j hij
  _ ≤ _ := Nat.le_self_pow (by decide) _

def labels (m : Marks l) (i : Fin l) : Family := (Iic i).biUnion m.gr

lemma group_sub {i : Fin l} {B : Block} (hB : B ∈ m.gr i) : B ⊆ m.U i :=
  subset_biUnion_of_mem id hB

lemma owner_unique (hm : MarkOK s m E A) {x : ℕ} {k j : Fin l}
    (hxk : x ∈ m.U k) (hxj : x ∈ m.U j) : k = j :=
  hm.disU.elim (Set.mem_univ k) (Set.mem_univ j) (not_disjoint_iff.mpr ⟨x,hxk,hxj⟩)

lemma owner_le (hm : MarkOK s m E A) {x : ℕ} {k i : Fin l}
    (hxk : x ∈ m.U k) (hxi : x ∈ m.Z i) : k ≤ i := by
  obtain ⟨j,hji,hxj⟩ := mem_biUnion.mp hxi
  exact (owner_unique hm hxk hxj).trans_le (mem_Iic.mp hji)

lemma labels_dis (hm : MarkOK s m E A) (i : Fin l) :
    (labels m i : Set Block).PairwiseDisjoint id := by
  intro B hB D hD hne
  obtain ⟨k,_,hBk⟩ := mem_biUnion.mp hB
  obtain ⟨j,_,hDj⟩ := mem_biUnion.mp hD
  by_cases hkj : k = j
  · subst j; exact hm.disG k hBk hDj hne
  · exact (hm.disU (Set.mem_univ k) (Set.mem_univ j) hkj).mono (group_sub hBk) (group_sub hDj)

private lemma grouped {i : Fin l} {x : ℕ} (hx : x ∈ m.Z i) : ∃ B ∈ labels m i, x ∈ B := by
  obtain ⟨k,hki,hxk⟩ := mem_biUnion.mp hx
  obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hxk
  exact ⟨B, mem_biUnion.mpr ⟨k,hki,hB⟩, hxB⟩

/-- Choose the (unique) prefix group of a marked vertex. The default is
irrelevant: the lift only queries labels at terminals. -/
noncomputable def lab (m : Marks l) (i : Fin l) (x : ℕ) : Block :=
  if hx : x ∈ m.Z i then (grouped hx).choose else ∅

lemma lab_spec {i : Fin l} {x : ℕ} (hx : x ∈ m.Z i) :
    lab m i x ∈ labels m i ∧ x ∈ lab m i x := by
  rw [lab, dif_pos hx]; exact (grouped hx).choose_spec

lemma labels_count (sep : ScaleSep) (hb : 64 ≤ b) (hm : MarkOK s m E A) (i : Fin l) :
    (labels m i).card * (s.p i)^16 ≤ A.card := calc
  _ = ∑ _ ∈ labels m i, (s.p i)^16 := by simp
  _ ≤ ∑ B ∈ labels m i, B.card := by
    apply sum_le_sum; intro B hB
    obtain ⟨k,hki,hBk⟩ := mem_biUnion.mp hB
    rw [hm.width k B hBk]
    exact Nat.pow_le_pow_left (price_anti sep hb (mem_Iic.mp hki)) _
  _ = ((labels m i).biUnion id).card := (card_biUnion (labels_dis hm i)).symm
  _ ≤ A.card := by
    apply card_le_card; apply biUnion_subset.mpr; intro B hB
    obtain ⟨k,_,hBk⟩ := mem_biUnion.mp hB
    exact (group_sub hBk).trans (hm.subU k)

lemma exc_mono : Monotone m.exc := by
  intro k i hki x hx
  obtain ⟨j,hjk,hxj⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j,mem_Iic.mpr ((mem_Iic.mp hjk).trans hki),hxj⟩

lemma pool_sub_exc {k i : Fin l} (hki : k ≤ i) : m.pool k ⊆ m.exc i :=
  fun _ hx => mem_biUnion.mpr ⟨k,mem_Iic.mpr hki,mem_union_left _ hx⟩

lemma ends_sub_foot (P : Finset (Path ℕ)) : endsOf P ⊆ footOf P := by
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp hx
  refine mem_biUnion.mpr ⟨z,hz, List.mem_toFinset.mpr ?_⟩
  rcases (show x = z.first ∨ x = z.last by simpa [Path.ends] using hxz) with rfl | rfl <;> simp [Path.vs]

end EG184.Routing
