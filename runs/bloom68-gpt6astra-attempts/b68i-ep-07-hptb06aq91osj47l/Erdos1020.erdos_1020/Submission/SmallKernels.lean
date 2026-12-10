import Submission.SmallKernelCertificates
import Submission.Shifting

/-!
# Two small non-boundary matching cases

Sharp upper bounds for actual hypergraphs at `(n,r,k) = (7,2,3)` and
`(10,3,3)`, and the corresponding `sSup admissibleEdgeCounts` equalities.
These are individual parameter cases, not a proof of general EMC.

The finite certificate vertices `1..Q` are decoded as `0..Q-1` in `Fin (Q+1)`.
For a shifted family, cap an edge containing `Q` by replacing it with the
largest missing vertex below `Q`. The resulting extension fibre has cardinality
one plus the terminal run ending at `Q-1`, exactly the certified weight.
-/
namespace Erdos1020.SmallKernels

open Shifting

/-- A weak downward replacement, including the case in which nothing moves. -/
lemma lower_insert {n : ℕ} {G : Finset (Finset (Fin n))} (hG : Shifted G)
    {s : Finset (Fin n)} {i j : Fin n} (hij : i ≤ j)
    (hi : i ∉ s) (hj : j ∉ s) (hs : insert j s ∈ G) : insert i s ∈ G := by
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact hs
  · have h := hG i j hij (insert j s) hs (by simp) (by simp [ne_of_lt hij, hi])
    simpa only [Finset.erase_insert hj] using h

/-- Coordinatewise lowering of a sorted 2-set by legal singleton shifts. -/
lemma two_coordinate_lower {n : ℕ} {G : Finset (Finset (Fin n))} (hG : Shifted G)
    (a₁ a₂ b₁ b₂ : Fin n)
    (ha : a₁ < a₂)
    (hb : b₁ < b₂)
    (hle : a₁ ≤ b₁ ∧ a₂ ≤ b₂)
    (he : ({b₁, b₂} : Finset (Fin n)) ∈ G) :
    ({a₁, a₂} : Finset (Fin n)) ∈ G := by
  have h1 : ({a₁, b₂} : Finset (Fin n)) ∈ G := by
    exact lower_insert hG hle.1 (s := {b₂})
      (by simp only [Finset.mem_singleton]; omega)
      (by simp only [Finset.mem_singleton]; omega) he
  have h2 : ({a₁, a₂} : Finset (Fin n)) ∈ G := by
    have h := lower_insert hG hle.2 (s := {a₁})
      (by simp only [Finset.mem_singleton]; omega)
      (by simp only [Finset.mem_singleton]; omega)
      (by
        convert h1 using 1
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto)
    convert h using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact h2

/-- Coordinatewise lowering of a sorted 3-set by legal singleton shifts. -/
lemma three_coordinate_lower {n : ℕ} {G : Finset (Finset (Fin n))} (hG : Shifted G)
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (ha : a₁ < a₂ ∧ a₂ < a₃)
    (hb : b₁ < b₂ ∧ b₂ < b₃)
    (hle : a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ a₃ ≤ b₃)
    (he : ({b₁, b₂, b₃} : Finset (Fin n)) ∈ G) :
    ({a₁, a₂, a₃} : Finset (Fin n)) ∈ G := by
  have h1 : ({a₁, b₂, b₃} : Finset (Fin n)) ∈ G := by
    exact lower_insert hG hle.1 (s := {b₂, b₃})
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) he
  have h2 : ({a₁, a₂, b₃} : Finset (Fin n)) ∈ G := by
    have h := lower_insert hG hle.2.1 (s := {a₁, b₃})
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by
        convert h1 using 1
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto)
    convert h using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h3 : ({a₁, a₂, a₃} : Finset (Fin n)) ∈ G := by
    have h := lower_insert hG hle.2.2 (s := {a₁, a₂})
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (by
        convert h2 using 1
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto)
    convert h using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact h3

namespace RankTwo

open EMCSmallKernelCertificate.RankTwo

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tuple_bounds : ∀ a : Code,
    1 ≤ (edge a).1 ∧ (edge a).1 < (edge a).2 ∧ (edge a).2 ≤ 6 := by
  decide

def v₁ (a : Code) : Fin 7 := ⟨(edge a).1 - 1, by have := tuple_bounds a; omega⟩
def v₂ (a : Code) : Fin 7 := ⟨(edge a).2 - 1, by have := tuple_bounds a; omega⟩

/-- Decode the one-based certificate edge, keeping the outside vertex distinct. -/
def decode (a : Code) : Finset (Fin 7) := {v₁ a, v₂ a}

lemma vertices_ordered (a : Code) :
    v₁ a < v₂ a ∧ v₂ a < 6 := by
  have := tuple_bounds a
  change (edge a).1 - 1 < (edge a).2 - 1 ∧ (edge a).2 - 1 < 6
  omega

lemma decode_image (a : Code) :
    (decode a).image (fun x : Fin 7 ↦ x.val + 1) = edgeSet a := by
  have h := tuple_bounds a
  simp only [decode, Finset.image_insert, Finset.image_singleton, v₁, v₂,
    edgeSet]
  change {(edge a).1 - 1 + 1, (edge a).2 - 1 + 1} = _
  rw [Nat.sub_add_cancel h.1,
    Nat.sub_add_cancel (show 1 ≤ (edge a).2 by omega)]

lemma successor_injective : Function.Injective (fun x : Fin 7 ↦ x.val + 1) := by
  intro x y h
  exact Fin.ext (Nat.add_right_cancel h)

lemma decode_card (a : Code) : (decode a).card = 2 := by
  rw [← Finset.card_image_of_injective _ successor_injective, decode_image]
  exact (codes_are_sets a).2

lemma outside_notMem_decode (a : Code) : (6 : Fin 7) ∉ decode a := by
  have h := vertices_ordered a
  simp only [decode, Finset.mem_insert, Finset.mem_singleton]
  intro he
  rcases he with he | he <;> omega

lemma decode_injective : Function.Injective decode := by
  intro a b h
  apply codes_injective
  rw [← decode_image a, ← decode_image b, h]

/-- Exactly the 15 2-sets on `0..5`, with no identification of vertices. -/
lemma decode_enumerates :
    (Finset.univ : Finset Code).image decode =
      (Finset.univ.erase (6 : Fin 7)).powersetCard 2 := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_powersetCard.mpr ⟨?_, decode_card a⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he ↦ outside_notMem_decode a (he ▸ hx), Finset.mem_univ x⟩
  · rw [Finset.card_image_of_injective _ decode_injective]
    norm_num [Finset.card_powersetCard]
    decide

lemma exists_decode {s : Finset (Fin 7)} (hc : s.card = 2) (ho : (6 : Fin 7) ∉ s) :
    ∃ a : Code, decode a = s := by
  have hs : s ∈ (Finset.univ.erase (6 : Fin 7)).powersetCard 2 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, hc⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he ↦ ho (he ▸ hx), Finset.mem_univ x⟩
  rw [← decode_enumerates] at hs
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hs
  exact ⟨a, ha⟩

lemma decode_mem_of_below {G : Finset (Finset (Fin 7))} (hG : Shifted G)
    {a b : Code} (hab : below a b) (hb : decode b ∈ G) : decode a ∈ G := by
  have ha' := vertices_ordered a
  have hb' := vertices_ordered b
  apply two_coordinate_lower hG (v₁ a) (v₂ a)
    (v₁ b) (v₂ b) ha'.1 hb'.1 _ hb
  change (edge a).1 - 1 ≤ (edge b).1 - 1 ∧ (edge a).2 - 1 ≤ (edge b).2 - 1
  unfold below at hab
  omega

/-- The kernel consists of the decoded edges which belong to the shifted family. -/
def kernel (G : Finset (Finset (Fin 7))) : Finset Code :=
  Finset.univ.filter (fun a ↦ decode a ∈ G)

@[simp] lemma mem_kernel {G : Finset (Finset (Fin 7))} {a : Code} :
    a ∈ kernel G ↔ decode a ∈ G := by
  simp [kernel]

lemma kernel_down {G : Finset (Finset (Fin 7))} (hs : Shifted G) :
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
The size-2 checks rule out any collapse in this matching translation. -/
lemma kernel_free {G : Finset (Finset (Fin 7))} (hm : MatchingFree 3 G) :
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
vertex in its terminal consecutive run (ending at `5`) by outside vertex `6`.
The largest-missing-vertex cap sends each original edge into such a fibre. -/
def extensions (s : Finset (Fin 7)) : Finset (Finset (Fin 7)) :=
  insert s ((s.filter (fun i ↦ ∀ j : Fin 7, i < j → j < 6 → j ∈ s)).image
    (fun i ↦ insert 6 (s.erase i)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Ordinary kernel reduction over the 15 codes, not native evaluation. -/
lemma extensions_card : ∀ a : Code, (extensions (decode a)).card =
    EMCSmallKernelCertificate.RankTwo.weight a := by
  decide

/-- Cap an edge containing `6` by replacing it with the greatest missing
vertex below `6`. This is one legal shift; all larger kernel vertices are
then present, which puts the original edge in the corresponding extension fibre. -/
lemma exists_extension {G : Finset (Finset (Fin 7))}
    (hu : Uniform 2 G) (hshift : Shifted G) {s : Finset (Fin 7)} (hs : s ∈ G) :
    ∃ a : Code, a ∈ kernel G ∧ s ∈ extensions (decode a) := by
  by_cases ho : (6 : Fin 7) ∈ s
  · let missing := (Finset.univ : Finset (Fin 7)).filter (fun i ↦ i < 6 ∧ i ∉ s)
    have hmissing : missing.Nonempty := by
      obtain ⟨i, hi, his⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := s) (t := Finset.univ.erase (6 : Fin 7)) (by rw [hu s hs]; decide)
      have hi12 : i < 6 := by
        have hne := (Finset.mem_erase.mp hi).1
        have hlt := i.isLt
        change i.val < 6
        have hne' : i.val ≠ 6 := fun h ↦ hne (Fin.ext h)
        omega
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi12, his⟩⟩
    let v := missing.max' hmissing
    have hv := (Finset.mem_filter.mp (Finset.max'_mem missing hmissing)).2
    have hvlt : v < 6 := hv.1
    have hvnot : v ∉ s := hv.2
    let t := insert v (s.erase 6)
    have ht : t ∈ G := hshift v 6 hvlt s hs ho hvnot
    have ht12 : (6 : Fin 7) ∉ t := by
      simp only [t, Finset.mem_insert, Finset.mem_erase]
      intro h
      rcases h with h | h
      · exact (ne_of_lt hvlt) h.symm
      · exact h.1 rfl
    obtain ⟨a, ha⟩ := exists_decode (hu t ht) ht12
    refine ⟨a, mem_kernel.mpr (ha.symm ▸ ht), ?_⟩
    rw [ha]
    have hvt : v ∈ t := Finset.mem_insert_self _ _
    have hterminal : ∀ j : Fin 7, v < j → j < 6 → j ∈ t := by
      intro j hvj hj12
      by_cases hjs : j ∈ s
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne_of_lt hj12, hjs⟩)
      · have hjm : j ∈ missing :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj12, hjs⟩
        have hjv : j ≤ v := Finset.le_max' missing j hjm
        exact (not_lt_of_ge hjv hvj).elim
    have hv_erase : v ∉ s.erase 6 := fun h ↦ hvnot (Finset.mem_of_mem_erase h)
    have hrecover : insert (6 : Fin 7) (t.erase v) = s := by
      rw [Finset.erase_insert hv_erase, Finset.insert_erase ho]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvt, hterminal⟩, hrecover⟩
  · obtain ⟨a, ha⟩ := exists_decode (hu s hs) ho
    refine ⟨a, mem_kernel.mpr (ha.symm ▸ hs), ?_⟩
    rw [ha]
    exact Finset.mem_insert_self _ _

set_option maxRecDepth 4000 in
/-- Capping covers `G` by fibres of total size equal to the certified weight. -/
theorem card_le_kernel_weight {G : Finset (Finset (Fin 7))}
    (hu : Uniform 2 G) (hs : Shifted G) :
    G.card ≤ (kernel G).sum EMCSmallKernelCertificate.RankTwo.weight := by
  have hsub : G ⊆ (kernel G).biUnion (fun a ↦ extensions (decode a)) := by
    intro s hmem
    obtain ⟨a, ha, hext⟩ := exists_extension (G := G) (s := s) hu hs hmem
    apply Finset.mem_biUnion.mpr
    exact ⟨a, ha, hext⟩
  calc
    G.card ≤ ((kernel G).biUnion (fun a ↦ extensions (decode a))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ a ∈ kernel G, (extensions (decode a)).card := Finset.card_biUnion_le
    _ = (kernel G).sum EMCSmallKernelCertificate.RankTwo.weight :=
      Finset.sum_congr rfl (fun a _ ↦ extensions_card a)

/-- The weighted certificate now bounds every shifted 2-uniform family
on 7 vertices with no three-edge matching. -/
theorem shifted_card_le {G : Finset (Finset (Fin 7))}
    (hu : Uniform 2 G) (hm : MatchingFree 3 G) (hs : Shifted G) : G.card ≤ 11 :=
  (card_le_kernel_weight hu hs).trans
    (weighted_kernel (kernel G) (kernel_down hs) (kernel_free hm))

end RankTwo

namespace RankThree

open EMCSmallKernelCertificate.RankThree

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tuple_bounds : ∀ a : Code,
    1 ≤ (edge a).1 ∧ (edge a).1 < (edge a).2.1 ∧ (edge a).2.1 < (edge a).2.2 ∧ (edge a).2.2 ≤ 9 := by
  decide

def v₁ (a : Code) : Fin 10 := ⟨(edge a).1 - 1, by have := tuple_bounds a; omega⟩
def v₂ (a : Code) : Fin 10 := ⟨(edge a).2.1 - 1, by have := tuple_bounds a; omega⟩
def v₃ (a : Code) : Fin 10 := ⟨(edge a).2.2 - 1, by have := tuple_bounds a; omega⟩

/-- Decode the one-based certificate edge, keeping the outside vertex distinct. -/
def decode (a : Code) : Finset (Fin 10) := {v₁ a, v₂ a, v₃ a}

lemma vertices_ordered (a : Code) :
    v₁ a < v₂ a ∧ v₂ a < v₃ a ∧ v₃ a < 9 := by
  have := tuple_bounds a
  change (edge a).1 - 1 < (edge a).2.1 - 1 ∧ (edge a).2.1 - 1 < (edge a).2.2 - 1 ∧ (edge a).2.2 - 1 < 9
  omega

lemma decode_image (a : Code) :
    (decode a).image (fun x : Fin 10 ↦ x.val + 1) = edgeSet a := by
  have h := tuple_bounds a
  simp only [decode, Finset.image_insert, Finset.image_singleton, v₁, v₂, v₃,
    edgeSet]
  change {(edge a).1 - 1 + 1, (edge a).2.1 - 1 + 1, (edge a).2.2 - 1 + 1} = _
  rw [Nat.sub_add_cancel h.1,
    Nat.sub_add_cancel (show 1 ≤ (edge a).2.1 by omega), Nat.sub_add_cancel (show 1 ≤ (edge a).2.2 by omega)]

lemma successor_injective : Function.Injective (fun x : Fin 10 ↦ x.val + 1) := by
  intro x y h
  exact Fin.ext (Nat.add_right_cancel h)

lemma decode_card (a : Code) : (decode a).card = 3 := by
  rw [← Finset.card_image_of_injective _ successor_injective, decode_image]
  exact (codes_are_sets a).2

lemma outside_notMem_decode (a : Code) : (9 : Fin 10) ∉ decode a := by
  have h := vertices_ordered a
  simp only [decode, Finset.mem_insert, Finset.mem_singleton]
  intro he
  rcases he with he | he | he <;> omega

lemma decode_injective : Function.Injective decode := by
  intro a b h
  apply codes_injective
  rw [← decode_image a, ← decode_image b, h]

/-- Exactly the 84 3-sets on `0..8`, with no identification of vertices. -/
lemma decode_enumerates :
    (Finset.univ : Finset Code).image decode =
      (Finset.univ.erase (9 : Fin 10)).powersetCard 3 := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_powersetCard.mpr ⟨?_, decode_card a⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he ↦ outside_notMem_decode a (he ▸ hx), Finset.mem_univ x⟩
  · rw [Finset.card_image_of_injective _ decode_injective]
    norm_num [Finset.card_powersetCard]
    decide

lemma exists_decode {s : Finset (Fin 10)} (hc : s.card = 3) (ho : (9 : Fin 10) ∉ s) :
    ∃ a : Code, decode a = s := by
  have hs : s ∈ (Finset.univ.erase (9 : Fin 10)).powersetCard 3 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, hc⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he ↦ ho (he ▸ hx), Finset.mem_univ x⟩
  rw [← decode_enumerates] at hs
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hs
  exact ⟨a, ha⟩

lemma decode_mem_of_below {G : Finset (Finset (Fin 10))} (hG : Shifted G)
    {a b : Code} (hab : below a b) (hb : decode b ∈ G) : decode a ∈ G := by
  have ha' := vertices_ordered a
  have hb' := vertices_ordered b
  apply three_coordinate_lower hG (v₁ a) (v₂ a) (v₃ a)
    (v₁ b) (v₂ b) (v₃ b) ⟨ha'.1, ha'.2.1⟩ ⟨hb'.1, hb'.2.1⟩ _ hb
  change (edge a).1 - 1 ≤ (edge b).1 - 1 ∧ (edge a).2.1 - 1 ≤ (edge b).2.1 - 1 ∧ (edge a).2.2 - 1 ≤ (edge b).2.2 - 1
  unfold below at hab
  omega

/-- The kernel consists of the decoded edges which belong to the shifted family. -/
def kernel (G : Finset (Finset (Fin 10))) : Finset Code :=
  Finset.univ.filter (fun a ↦ decode a ∈ G)

@[simp] lemma mem_kernel {G : Finset (Finset (Fin 10))} {a : Code} :
    a ∈ kernel G ↔ decode a ∈ G := by
  simp [kernel]

lemma kernel_down {G : Finset (Finset (Fin 10))} (hs : Shifted G) :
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
The size-3 checks rule out any collapse in this matching translation. -/
lemma kernel_free {G : Finset (Finset (Fin 10))} (hm : MatchingFree 3 G) :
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
vertex in its terminal consecutive run (ending at `8`) by outside vertex `9`.
The largest-missing-vertex cap sends each original edge into such a fibre. -/
def extensions (s : Finset (Fin 10)) : Finset (Finset (Fin 10)) :=
  insert s ((s.filter (fun i ↦ ∀ j : Fin 10, i < j → j < 9 → j ∈ s)).image
    (fun i ↦ insert 9 (s.erase i)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Ordinary kernel reduction over the 84 codes, not native evaluation. -/
lemma extensions_card : ∀ a : Code, (extensions (decode a)).card =
    EMCSmallKernelCertificate.RankThree.weight a := by
  decide

/-- Cap an edge containing `9` by replacing it with the greatest missing
vertex below `9`. This is one legal shift; all larger kernel vertices are
then present, which puts the original edge in the corresponding extension fibre. -/
lemma exists_extension {G : Finset (Finset (Fin 10))}
    (hu : Uniform 3 G) (hshift : Shifted G) {s : Finset (Fin 10)} (hs : s ∈ G) :
    ∃ a : Code, a ∈ kernel G ∧ s ∈ extensions (decode a) := by
  by_cases ho : (9 : Fin 10) ∈ s
  · let missing := (Finset.univ : Finset (Fin 10)).filter (fun i ↦ i < 9 ∧ i ∉ s)
    have hmissing : missing.Nonempty := by
      obtain ⟨i, hi, his⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := s) (t := Finset.univ.erase (9 : Fin 10)) (by rw [hu s hs]; decide)
      have hi12 : i < 9 := by
        have hne := (Finset.mem_erase.mp hi).1
        have hlt := i.isLt
        change i.val < 9
        have hne' : i.val ≠ 9 := fun h ↦ hne (Fin.ext h)
        omega
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi12, his⟩⟩
    let v := missing.max' hmissing
    have hv := (Finset.mem_filter.mp (Finset.max'_mem missing hmissing)).2
    have hvlt : v < 9 := hv.1
    have hvnot : v ∉ s := hv.2
    let t := insert v (s.erase 9)
    have ht : t ∈ G := hshift v 9 hvlt s hs ho hvnot
    have ht12 : (9 : Fin 10) ∉ t := by
      simp only [t, Finset.mem_insert, Finset.mem_erase]
      intro h
      rcases h with h | h
      · exact (ne_of_lt hvlt) h.symm
      · exact h.1 rfl
    obtain ⟨a, ha⟩ := exists_decode (hu t ht) ht12
    refine ⟨a, mem_kernel.mpr (ha.symm ▸ ht), ?_⟩
    rw [ha]
    have hvt : v ∈ t := Finset.mem_insert_self _ _
    have hterminal : ∀ j : Fin 10, v < j → j < 9 → j ∈ t := by
      intro j hvj hj12
      by_cases hjs : j ∈ s
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne_of_lt hj12, hjs⟩)
      · have hjm : j ∈ missing :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj12, hjs⟩
        have hjv : j ≤ v := Finset.le_max' missing j hjm
        exact (not_lt_of_ge hjv hvj).elim
    have hv_erase : v ∉ s.erase 9 := fun h ↦ hvnot (Finset.mem_of_mem_erase h)
    have hrecover : insert (9 : Fin 10) (t.erase v) = s := by
      rw [Finset.erase_insert hv_erase, Finset.insert_erase ho]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvt, hterminal⟩, hrecover⟩
  · obtain ⟨a, ha⟩ := exists_decode (hu s hs) ho
    refine ⟨a, mem_kernel.mpr (ha.symm ▸ hs), ?_⟩
    rw [ha]
    exact Finset.mem_insert_self _ _

set_option maxRecDepth 4000 in
/-- Capping covers `G` by fibres of total size equal to the certified weight. -/
theorem card_le_kernel_weight {G : Finset (Finset (Fin 10))}
    (hu : Uniform 3 G) (hs : Shifted G) :
    G.card ≤ (kernel G).sum EMCSmallKernelCertificate.RankThree.weight := by
  have hsub : G ⊆ (kernel G).biUnion (fun a ↦ extensions (decode a)) := by
    intro s hmem
    obtain ⟨a, ha, hext⟩ := exists_extension (G := G) (s := s) hu hs hmem
    apply Finset.mem_biUnion.mpr
    exact ⟨a, ha, hext⟩
  calc
    G.card ≤ ((kernel G).biUnion (fun a ↦ extensions (decode a))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ a ∈ kernel G, (extensions (decode a)).card := Finset.card_biUnion_le
    _ = (kernel G).sum EMCSmallKernelCertificate.RankThree.weight :=
      Finset.sum_congr rfl (fun a _ ↦ extensions_card a)

/-- The weighted certificate now bounds every shifted 3-uniform family
on 10 vertices with no three-edge matching. -/
theorem shifted_card_le {G : Finset (Finset (Fin 10))}
    (hu : Uniform 3 G) (hm : MatchingFree 3 G) (hs : Shifted G) : G.card ≤ 64 :=
  (card_le_kernel_weight hu hs).trans
    (weighted_kernel (kernel G) (kernel_down hs) (kernel_free hm))

end RankThree

end Erdos1020.SmallKernels

namespace Erdos1020

/-- Sharp upper bound for an arbitrary 2-uniform finite family, without a shiftedness assumption. -/
theorem family_card_le_7_2_3 (F : Finset (Finset (Fin 7)))
    (hu : Shifting.Uniform 2 F) (hm : Shifting.MatchingFree 3 F) : F.card ≤ 11 := by
  obtain ⟨G, hc, huG, hmG, hsG⟩ := Shifting.exists_shifted F hu hm
  rw [← hc]
  exact SmallKernels.RankTwo.shifted_card_le huG hmG hsG

/-- The sharp hypergraph upper bound at `(n,r,k) = (7,2,3)`.
No condition on `H.vertexSet` is required. -/
theorem edge_count_le_7_2_3 (H : Hypergraph (Fin 7))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = 2)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 3 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ 11 := by
  simpa only [Shifting.card_edgeFamily] using
    family_card_le_7_2_3 (Shifting.edgeFamily H)
      (Shifting.uniform_edgeFamily hu) (Shifting.matchingFree_edgeFamily hm)

/-- The exact extremal count, with the reverse inequality supplied by the
independently proved lower constructions in `ExtremalBasics`. -/
theorem sSup_admissibleEdgeCounts_7_2_3 :
    sSup (admissibleEdgeCounts 7 2 3) = 11 := by
  apply le_antisymm
  · apply csSup_le'
    rintro m ⟨H, _, hu, hm, rfl⟩
    exact edge_count_le_7_2_3 H hu hm
  · have h := max_lower_bound 7 2 3 (by decide) (by decide) (by decide)
    have hval : max ((2 * 3 - 1).choose 2)
        ((7 : ℕ).choose 2 - (7 - 3 + 1).choose 2) = 11 := by decide
    rwa [hval] at h

/-- Sharp upper bound for an arbitrary 3-uniform finite family, without a shiftedness assumption. -/
theorem family_card_le_10_3_3 (F : Finset (Finset (Fin 10)))
    (hu : Shifting.Uniform 3 F) (hm : Shifting.MatchingFree 3 F) : F.card ≤ 64 := by
  obtain ⟨G, hc, huG, hmG, hsG⟩ := Shifting.exists_shifted F hu hm
  rw [← hc]
  exact SmallKernels.RankThree.shifted_card_le huG hmG hsG

/-- The sharp hypergraph upper bound at `(n,r,k) = (10,3,3)`.
No condition on `H.vertexSet` is required. -/
theorem edge_count_le_10_3_3 (H : Hypergraph (Fin 10))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = 3)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 3 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ 64 := by
  simpa only [Shifting.card_edgeFamily] using
    family_card_le_10_3_3 (Shifting.edgeFamily H)
      (Shifting.uniform_edgeFamily hu) (Shifting.matchingFree_edgeFamily hm)

/-- The exact extremal count, with the reverse inequality supplied by the
independently proved lower constructions in `ExtremalBasics`. -/
theorem sSup_admissibleEdgeCounts_10_3_3 :
    sSup (admissibleEdgeCounts 10 3 3) = 64 := by
  apply le_antisymm
  · apply csSup_le'
    rintro m ⟨H, _, hu, hm, rfl⟩
    exact edge_count_le_10_3_3 H hu hm
  · have h := max_lower_bound 10 3 3 (by decide) (by decide) (by decide)
    have hval : max ((3 * 3 - 1).choose 3)
        ((10 : ℕ).choose 3 - (10 - 3 + 1).choose 3) = 64 := by decide
    rwa [hval] at h

end Erdos1020
