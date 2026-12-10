import Submission.KernelCertificate413
import Submission.Shifting

/-!
# The non-boundary case `(n,r,k) = (13,4,3)`

This is a single checked parameter case, not a proof of the general Erdős
matching conjecture. Certificate vertices `1..12` are translated to `0..11`;
the remaining vertex of `Fin 13` is `12`.
-/
namespace Erdos1020.Kernel413

open EMCKernelCertificate
open Shifting

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tuple_bounds : ∀ a : Code,
    1 ≤ (edge a).1 ∧ (edge a).1 < (edge a).2.1 ∧
      (edge a).2.1 < (edge a).2.2.1 ∧ (edge a).2.2.1 < (edge a).2.2.2 ∧
      (edge a).2.2.2 ≤ 12 := by
  decide

def v₁ (a : Code) : Fin 13 := ⟨(edge a).1 - 1, by have := tuple_bounds a; omega⟩
def v₂ (a : Code) : Fin 13 := ⟨(edge a).2.1 - 1, by have := tuple_bounds a; omega⟩
def v₃ (a : Code) : Fin 13 := ⟨(edge a).2.2.1 - 1, by have := tuple_bounds a; omega⟩
def v₄ (a : Code) : Fin 13 := ⟨(edge a).2.2.2 - 1, by have := tuple_bounds a; omega⟩

/-- The one-based certificate edge, decoded on the first twelve vertices. -/
def decode (a : Code) : Finset (Fin 13) := {v₁ a, v₂ a, v₃ a, v₄ a}

lemma vertices_ordered (a : Code) :
    v₁ a < v₂ a ∧ v₂ a < v₃ a ∧ v₃ a < v₄ a ∧ v₄ a < 12 := by
  have := tuple_bounds a
  change (edge a).1 - 1 < (edge a).2.1 - 1 ∧
    (edge a).2.1 - 1 < (edge a).2.2.1 - 1 ∧
    (edge a).2.2.1 - 1 < (edge a).2.2.2 - 1 ∧ (edge a).2.2.2 - 1 < 12
  omega

lemma decode_image (a : Code) :
    (decode a).image (fun x : Fin 13 ↦ x.val + 1) = edgeSet a := by
  have h := tuple_bounds a
  simp only [decode, Finset.image_insert, Finset.image_singleton, v₁, v₂, v₃, v₄,
    edgeSet]
  change {(edge a).1 - 1 + 1, (edge a).2.1 - 1 + 1,
    (edge a).2.2.1 - 1 + 1, (edge a).2.2.2 - 1 + 1} = _
  rw [Nat.sub_add_cancel h.1,
    Nat.sub_add_cancel (show 1 ≤ (edge a).2.1 by omega),
    Nat.sub_add_cancel (show 1 ≤ (edge a).2.2.1 by omega),
    Nat.sub_add_cancel (show 1 ≤ (edge a).2.2.2 by omega)]

lemma successor_injective : Function.Injective (fun x : Fin 13 ↦ x.val + 1) := by
  intro x y h
  exact Fin.ext (Nat.add_right_cancel h)

lemma decode_card (a : Code) : (decode a).card = 4 := by
  rw [← Finset.card_image_of_injective _ successor_injective, decode_image]
  exact (codes_are_four_sets a).2

lemma outside_notMem_decode (a : Code) : (12 : Fin 13) ∉ decode a := by
  have h := vertices_ordered a
  simp only [decode, Finset.mem_insert, Finset.mem_singleton]
  intro he
  rcases he with he | he | he | he <;> omega

lemma decode_injective : Function.Injective decode := by
  intro a b h
  apply codes_injective
  rw [← decode_image a, ← decode_image b, h]

/-- Exactly the 495 four-sets on `0..11`, with no identification of vertices. -/
lemma decode_enumerates :
    (Finset.univ : Finset Code).image decode =
      (Finset.univ.erase (12 : Fin 13)).powersetCard 4 := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_powersetCard.mpr ⟨?_, decode_card a⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he ↦ outside_notMem_decode a (he ▸ hx), Finset.mem_univ x⟩
  · rw [Finset.card_image_of_injective _ decode_injective]
    norm_num [Finset.card_powersetCard]
    decide

lemma exists_decode {s : Finset (Fin 13)} (hc : s.card = 4) (ho : (12 : Fin 13) ∉ s) :
    ∃ a : Code, decode a = s := by
  have hs : s ∈ (Finset.univ.erase (12 : Fin 13)).powersetCard 4 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, hc⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he ↦ ho (he ▸ hx), Finset.mem_univ x⟩
  rw [← decode_enumerates] at hs
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hs
  exact ⟨a, ha⟩

/-- A weak downward replacement, including the case in which nothing moves. -/
lemma lower_insert {n : ℕ} {G : Finset (Finset (Fin n))} (hG : Shifted G)
    {s : Finset (Fin n)} {i j : Fin n} (hij : i ≤ j)
    (hi : i ∉ s) (hj : j ∉ s) (hs : insert j s ∈ G) : insert i s ∈ G := by
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact hs
  · have h := hG i j hij (insert j s) hs (by simp) (by simp [ne_of_lt hij, hi])
    simpa only [Finset.erase_insert hj] using h

/-- Replace the four coordinates, from smallest to largest. Sortedness ensures
that every nontrivial replacement is a legal singleton shift. -/
lemma four_coordinate_lower {n : ℕ} {G : Finset (Finset (Fin n))} (hG : Shifted G)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin n)
    (ha : a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄)
    (hb : b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < b₄)
    (hle : a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ a₃ ≤ b₃ ∧ a₄ ≤ b₄)
    (he : ({b₁,b₂,b₃,b₄} : Finset (Fin n)) ∈ G) :
    ({a₁,a₂,a₃,a₄} : Finset (Fin n)) ∈ G := by
  have h₁ : ({a₁,b₂,b₃,b₄} : Finset (Fin n)) ∈ G := by
    apply lower_insert hG hle.1 (s := {b₂,b₃,b₄}) _ _ he <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  have h₂ : ({a₁,a₂,b₃,b₄} : Finset (Fin n)) ∈ G := by
    have h := lower_insert hG hle.2.1 (s := {a₁,b₃,b₄})
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by
        convert h₁ using 1
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto)
    convert h using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h₃ : ({a₁,a₂,a₃,b₄} : Finset (Fin n)) ∈ G := by
    have h := lower_insert hG hle.2.2.1 (s := {a₁,a₂,b₄})
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by
        convert h₂ using 1
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto)
    convert h using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h := lower_insert hG hle.2.2.2 (s := {a₁,a₂,a₃})
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    (by
      convert h₃ using 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto)
  convert h using 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma decode_mem_of_below {G : Finset (Finset (Fin 13))} (hG : Shifted G)
    {a b : Code} (hab : below a b) (hb : decode b ∈ G) : decode a ∈ G := by
  have ha' := vertices_ordered a
  have hb' := vertices_ordered b
  apply four_coordinate_lower hG (v₁ a) (v₂ a) (v₃ a) (v₄ a)
    (v₁ b) (v₂ b) (v₃ b) (v₄ b) ⟨ha'.1, ha'.2.1, ha'.2.2.1⟩
    ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩ _ hb
  change (edge a).1 - 1 ≤ (edge b).1 - 1 ∧
    (edge a).2.1 - 1 ≤ (edge b).2.1 - 1 ∧
    (edge a).2.2.1 - 1 ≤ (edge b).2.2.1 - 1 ∧
    (edge a).2.2.2 - 1 ≤ (edge b).2.2.2 - 1
  unfold below at hab
  omega

/-- The kernel consists of the decoded edges which belong to the shifted family. -/
def kernel (G : Finset (Finset (Fin 13))) : Finset Code :=
  Finset.univ.filter (fun a ↦ decode a ∈ G)

@[simp] lemma mem_kernel {G : Finset (Finset (Fin 13))} {a : Code} :
    a ∈ kernel G ↔ decode a ∈ G := by
  simp [kernel]

lemma kernel_down {G : Finset (Finset (Fin 13))} (hs : Shifted G) :
    ∀ a b, below a b → b ∈ kernel G → a ∈ kernel G := by
  intro a b hab hb
  exact mem_kernel.mpr (decode_mem_of_below hs hab (mem_kernel.mp hb))

lemma decode_disjoint {a b : Code} (h : Disjoint (edgeSet a) (edgeSet b)) :
    Disjoint (decode a) (decode b) := by
  apply (Finset.disjoint_image successor_injective).mp
  rwa [decode_image, decode_image]

lemma ne_of_decode_disjoint {a b : Code} (h : Disjoint (decode a) (decode b)) :
    decode a ≠ decode b := by
  intro he
  rw [he] at h
  have hzero : decode b = ∅ := disjoint_self.mp h
  have hc := decode_card b
  rw [hzero, Finset.card_empty] at hc
  omega

/-- Three forbidden codes would give three *distinct* disjoint edges of `G`.
The size-four checks rule out any collapse in this matching translation. -/
lemma kernel_free {G : Finset (Finset (Fin 13))} (hm : MatchingFree 3 G) :
    ∀ a b c, forbidden a b c → a ∈ kernel G → b ∈ kernel G →
      c ∈ kernel G → False := by
  intro a b c hd ha hb hc
  have hab := decode_disjoint hd.1
  have hac := decode_disjoint hd.2.1
  have hbc := decode_disjoint hd.2.2
  have hnab := ne_of_decode_disjoint hab
  have hnac := ne_of_decode_disjoint hac
  have hnbc := ne_of_decode_disjoint hbc
  apply hm
  refine ⟨{decode a, decode b, decode c}, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact mem_kernel.mp ha
    · exact mem_kernel.mp hb
    · exact mem_kernel.mp hc
  · simp [hnab, hnac, hnbc]
  · intro s hs t ht hst
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · exact (hst rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hst rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hst rfl).elim

/-- Potential extensions of a kernel edge: the edge itself, or replace a
vertex in its terminal consecutive run (ending at `11`) by outside vertex `12`.
The largest-missing-vertex cap sends each original edge into such a fibre. -/
def extensions (s : Finset (Fin 13)) : Finset (Finset (Fin 13)) :=
  insert s ((s.filter (fun i ↦ ∀ j : Fin 13, i < j → j < 12 → j ∈ s)).image
    (fun i ↦ insert 12 (s.erase i)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Ordinary kernel reduction over the 495 codes, not native evaluation. -/
lemma extensions_card : ∀ a : Code, (extensions (decode a)).card =
    EMCKernelCertificate.weight a := by
  decide

/-- Cap an edge containing `12` by replacing it with the greatest missing
vertex below `12`. This is one legal shift; all larger kernel vertices are
then present, which puts the original edge in the corresponding extension fibre. -/
lemma exists_extension {G : Finset (Finset (Fin 13))}
    (hu : Uniform 4 G) (hshift : Shifted G) {s : Finset (Fin 13)} (hs : s ∈ G) :
    ∃ a : Code, a ∈ kernel G ∧ s ∈ extensions (decode a) := by
  by_cases ho : (12 : Fin 13) ∈ s
  · let missing := (Finset.univ : Finset (Fin 13)).filter (fun i ↦ i < 12 ∧ i ∉ s)
    have hmissing : missing.Nonempty := by
      obtain ⟨i, hi, his⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := s) (t := Finset.univ.erase (12 : Fin 13)) (by rw [hu s hs]; decide)
      have hi12 : i < 12 := by
        have hne := (Finset.mem_erase.mp hi).1
        have hlt := i.isLt
        change i.val < 12
        have hne' : i.val ≠ 12 := fun h ↦ hne (Fin.ext h)
        omega
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi12, his⟩⟩
    let v := missing.max' hmissing
    have hv := (Finset.mem_filter.mp (Finset.max'_mem missing hmissing)).2
    have hvlt : v < 12 := hv.1
    have hvnot : v ∉ s := hv.2
    let t := insert v (s.erase 12)
    have ht : t ∈ G := hshift v 12 hvlt s hs ho hvnot
    have ht12 : (12 : Fin 13) ∉ t := by
      simp only [t, Finset.mem_insert, Finset.mem_erase]
      intro h
      rcases h with h | h
      · exact (ne_of_lt hvlt) h.symm
      · exact h.1 rfl
    obtain ⟨a, ha⟩ := exists_decode (hu t ht) ht12
    refine ⟨a, mem_kernel.mpr (ha.symm ▸ ht), ?_⟩
    rw [ha]
    have hvt : v ∈ t := Finset.mem_insert_self _ _
    have hterminal : ∀ j : Fin 13, v < j → j < 12 → j ∈ t := by
      intro j hvj hj12
      by_cases hjs : j ∈ s
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne_of_lt hj12, hjs⟩)
      · have hjm : j ∈ missing :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj12, hjs⟩
        have hjv : j ≤ v := Finset.le_max' missing j hjm
        exact (not_lt_of_ge hjv hvj).elim
    have hv_erase : v ∉ s.erase 12 := fun h ↦ hvnot (Finset.mem_of_mem_erase h)
    have hrecover : insert (12 : Fin 13) (t.erase v) = s := by
      rw [Finset.erase_insert hv_erase, Finset.insert_erase ho]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvt, hterminal⟩, hrecover⟩
  · obtain ⟨a, ha⟩ := exists_decode (hu s hs) ho
    refine ⟨a, mem_kernel.mpr (ha.symm ▸ hs), ?_⟩
    rw [ha]
    exact Finset.mem_insert_self _ _

set_option maxRecDepth 4000 in
/-- Capping covers `G` by fibres of total size equal to the certified weight. -/
theorem card_le_kernel_weight {G : Finset (Finset (Fin 13))}
    (hu : Uniform 4 G) (hs : Shifted G) :
    G.card ≤ (kernel G).sum EMCKernelCertificate.weight := by
  have hsub : G ⊆ (kernel G).biUnion (fun a ↦ extensions (decode a)) := by
    intro s hmem
    obtain ⟨a, ha, hext⟩ := exists_extension (G := G) (s := s) hu hs hmem
    apply Finset.mem_biUnion.mpr
    exact ⟨a, ha, hext⟩
  calc
    G.card ≤ ((kernel G).biUnion (fun a ↦ extensions (decode a))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ a ∈ kernel G, (extensions (decode a)).card := Finset.card_biUnion_le
    _ = (kernel G).sum EMCKernelCertificate.weight :=
      Finset.sum_congr rfl (fun a _ ↦ extensions_card a)

/-- The weighted certificate now bounds every shifted four-uniform family
on thirteen vertices with no three-edge matching. -/
theorem shifted_card_le {G : Finset (Finset (Fin 13))}
    (hu : Uniform 4 G) (hm : MatchingFree 3 G) (hs : Shifted G) : G.card ≤ 385 :=
  (card_le_kernel_weight hu hs).trans
    (weighted_kernel_4_3_13 (kernel G) (kernel_down hs) (kernel_free hm))

end Erdos1020.Kernel413

namespace Erdos1020

/-- The sharp upper bound for the single non-boundary case `(n,r,k) = (13,4,3)`.
No condition on `H.vertexSet` is required. This does not assert general EMC. -/
theorem edge_count_le_13_4_3 (H : Hypergraph (Fin 13))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = 4)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 3 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ 385 := by
  obtain ⟨G, hc, huG, hmG, hsG⟩ := Shifting.exists_shifted_of_hypergraph H hu hm
  rw [← hc]
  exact Kernel413.shifted_card_le huG hmG hsG

/-- The extremal count at `(13,4,3)`. The reverse inequality is the previously
proved cover lower construction, via `max_lower_bound`. No `Spec` import is used. -/
theorem sSup_admissibleEdgeCounts_13_4_3 :
    sSup (admissibleEdgeCounts 13 4 3) = 385 := by
  apply le_antisymm
  · apply csSup_le'
    rintro m ⟨H, _, hu, hm, rfl⟩
    exact edge_count_le_13_4_3 H hu hm
  · have h := max_lower_bound 13 4 3 (by decide) (by decide) (by decide)
    have hval : max ((4 * 3 - 1).choose 4)
        ((13 : ℕ).choose 4 - (13 - 3 + 1).choose 4) = 385 := by decide
    rwa [hval] at h

end Erdos1020
