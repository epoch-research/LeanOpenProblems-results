import Submission.PathConcatenation8
import Submission.AnchoredPaths18

/-!
# Lifting heavy chains and fixed tails to an anchored subdivision

For each old edge, concatenate `m` selected simple paths of length `j` and
one prescribed tail of length `r`.  All selection and separation hypotheses
concern primitive pieces, never the resulting concatenation.  The link paths
are selected using the canonical greedy disjoint-choice theorem.

The ambient vertex type need not be finite.  Only the old vertices and the
edge labels are finite.  The last junction is an internal vertex precisely
when `r > 0`, as encoded by `PathConcatenation8.Junction m r`.
-/

namespace Erdos571.HeavyChainLift8

open Function SimpleGraph
open PathConcatenation8

variable {U E V : Type*} {m j r : ℕ}

/-- The internal vertices of a sequence, with its two endpoints omitted. -/
def internalSupport [DecidableEq V] (p : Sequence V j) : Finset V :=
  Finset.univ.image (fun i : Interior j => p i.val)

@[simp] theorem mem_internalSupport [DecidableEq V] (p : Sequence V j) (v : V) :
    v ∈ internalSupport p ↔ ∃ i : Interior j, p i.val = v := by
  simp [internalSupport]

/-- The deliberately loose support bound used in the uniform selection budget. -/
theorem internalSupport_card_le [DecidableEq V] (p : Sequence V j) :
    (internalSupport p).card ≤ j + 1 := by
  calc
    (internalSupport p).card ≤ Fintype.card (Interior j) :=
      Finset.card_image_le.trans (by simp)
    _ ≤ Fintype.card (Fin (j + 1)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = j + 1 := Fintype.card_fin _

/-- A simple path joining the consecutive junctions specified by a link label. -/
structure IsLinkPath (G : SimpleGraph V) (q : E → Fin (m + 1) → V)
    (z : E × Fin m) (p : Sequence V j) : Prop where
  simple : Injective p
  start : p 0 = q z.1 z.2.castSucc
  finish : p (Fin.last j) = q z.1 z.2.succ
  step : ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

/-- Choose every link at once.  Within-link simplicity and disjoint supports
are combined here into global injectivity on all link-interior coordinates. -/
theorem exists_link_paths [Fintype E] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (q : E → Fin (m + 1) → V) (j : ℕ) (Z : Finset V)
    (havoid : ∀ (z : E × Fin m) (S : Finset V),
      S.card ≤ Z.card + (Fintype.card E * m) * (j + 1) →
      ∃ p : Sequence V j, IsLinkPath G q z p ∧
        ∀ i : Interior j, p i.val ∉ S) :
    ∃ p : E → Fin m → Sequence V j,
      (∀ e h, IsLinkPath G q (e, h) (p e h)) ∧
      (∀ e h (i : Interior j), p e h i.val ∉ Z) ∧
      Injective (fun z : E × (Fin m × Interior j) => p z.1 z.2.1 z.2.2.val) := by
  classical
  let : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨p, hp, hav, hpair⟩ :=
    DisjointChoices.exists_pairwise_disjoint_of_avoids
      (internalSupport (j := j)) (IsLinkPath G q) (j + 1) Z
      (fun _ p _ => internalSupport_card_le p)
      (by
        intro z S hS
        obtain ⟨p, hp, hav⟩ := havoid z S
          (by simpa only [Fintype.card_prod, Fintype.card_fin] using hS)
        refine ⟨p, hp, Finset.disjoint_left.mpr ?_⟩
        intro v hv hvS
        obtain ⟨i, rfl⟩ := (mem_internalSupport p v).mp hv
        exact hav i hvS)
  have hmem (z : E × Fin m) (i : Interior j) : p z i.val ∈ internalSupport (p z) :=
    (mem_internalSupport _ _).mpr ⟨i, rfl⟩
  refine ⟨fun e h => p (e, h), fun e h => hp (e, h), ?_, ?_⟩
  · intro e h i
    exact Finset.disjoint_left.mp (hav (e, h)) (hmem (e, h) i)
  · rintro ⟨e, h, i⟩ ⟨d, l, u⟩ heq
    by_cases hlabel : (e, h) = (d, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlabel
      exact Prod.ext rfl (Prod.ext rfl (Subtype.ext ((hp (e, h)).simple heq)))
    · exact False.elim (Finset.disjoint_left.mp (hpair hlabel) (hmem (e, h) i)
        (by simpa only [heq] using hmem (d, l) u))

section Forbidden

variable [Fintype U] [Fintype E] [DecidableEq V]

/-- Images of the old vertices and the two anchors. -/
def branchAnchors (f : U ↪ V) (x y : V) : Finset V :=
  Finset.univ.image f ∪ {x, y}

@[simp] theorem mem_branchAnchors (f : U ↪ V) (x y v : V) :
    v ∈ branchAnchors f x y ↔ (∃ u, f u = v) ∨ v = x ∨ v = y := by
  simp [branchAnchors, or_comm, or_assoc]

/-- The fixed forbidden set contains *all* junction and tail values, including
endpoints.  Avoidance is required only for the interiors of the selected links. -/
def fixedForbidden (f : U ↪ V) (q : E → Fin (m + 1) → V)
    (t : E → Sequence V r) (x y : V) : Finset V :=
  branchAnchors f x y ∪
    Finset.univ.image (fun z : E × Fin (m + 1) => q z.1 z.2) ∪
    Finset.univ.image (fun z : E × Fin (r + 1) => t z.1 z.2)

theorem branchAnchors_subset_fixedForbidden (f : U ↪ V)
    (q : E → Fin (m + 1) → V) (t : E → Sequence V r) (x y : V) :
    branchAnchors f x y ⊆ fixedForbidden f q t x y := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)

theorem junction_mem_fixedForbidden (f : U ↪ V)
    (q : E → Fin (m + 1) → V) (t : E → Sequence V r) (x y : V)
    (e : E) (h : Fin (m + 1)) : q e h ∈ fixedForbidden f q t x y := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(e, h), Finset.mem_univ _, rfl⟩))

theorem tail_mem_fixedForbidden (f : U ↪ V)
    (q : E → Fin (m + 1) → V) (t : E → Sequence V r) (x y : V)
    (e : E) (i : Fin (r + 1)) : t e i ∈ fixedForbidden f q t x y := by
  exact Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(e, i), Finset.mem_univ _, rfl⟩)

/-- Exact sufficient budget: the fixed forbidden set and room for all link
paths, charging at most `j + 1` vertices to each of the `card E * m` links. -/
def selectionBudget (f : U ↪ V) (q : E → Fin (m + 1) → V)
    (t : E → Sequence V r) (x y : V) (j : ℕ) : ℕ :=
  (fixedForbidden f q t x y).card + (Fintype.card E * m) * (j + 1)

/-- A value-independent upper bound for `selectionBudget`. -/
def cardinalityBudget (U E : Type*) [Fintype U] [Fintype E] (m j r : ℕ) : ℕ :=
  Fintype.card U + 2 + Fintype.card E * (m + 1) + Fintype.card E * (r + 1) +
    (Fintype.card E * m) * (j + 1)

theorem branchAnchors_card_le (f : U ↪ V) (x y : V) :
    (branchAnchors f x y).card ≤ Fintype.card U + 2 := by
  calc
    (branchAnchors f x y).card ≤ (Finset.univ.image f).card + ({x, y} : Finset V).card :=
      Finset.card_union_le _ _
    _ ≤ Fintype.card U + 2 := by
      exact Nat.add_le_add (Finset.card_image_le.trans (by simp)) Finset.card_le_two

theorem fixedForbidden_card_le (f : U ↪ V) (q : E → Fin (m + 1) → V)
    (t : E → Sequence V r) (x y : V) :
    (fixedForbidden f q t x y).card ≤
      Fintype.card U + 2 + Fintype.card E * (m + 1) + Fintype.card E * (r + 1) := by
  calc
    (fixedForbidden f q t x y).card ≤
        (branchAnchors f x y ∪
          Finset.univ.image (fun z : E × Fin (m + 1) => q z.1 z.2)).card +
        (Finset.univ.image (fun z : E × Fin (r + 1) => t z.1 z.2)).card :=
      Finset.card_union_le _ _
    _ ≤ ((branchAnchors f x y).card +
          (Finset.univ.image (fun z : E × Fin (m + 1) => q z.1 z.2)).card) +
        (Finset.univ.image (fun z : E × Fin (r + 1) => t z.1 z.2)).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ Fintype.card U + 2 + Fintype.card E * (m + 1) + Fintype.card E * (r + 1) := by
      exact Nat.add_le_add
        (Nat.add_le_add (branchAnchors_card_le f x y)
          (Finset.card_image_le.trans (by simp)))
        (Finset.card_image_le.trans (by simp))

theorem selectionBudget_le_cardinalityBudget (f : U ↪ V)
    (q : E → Fin (m + 1) → V) (t : E → Sequence V r) (x y : V) (j : ℕ) :
    selectionBudget f q t x y j ≤ cardinalityBudget U E m j r :=
  Nat.add_le_add_right (fixedForbidden_card_le f q t x y) _

/-- Primitive reservoir/tail certificate.  No field refers to a chosen link
or to the concatenated family.  Endpoints may be shared between old edges. -/
structure JunctionTailCertificate (f : U ↪ V) (q : E → Fin (m + 1) → V)
    (t : E → Sequence V r) (x y : V) : Prop where
  junction_injective : Injective (fun z : E × Junction m r => q z.1 z.2.val)
  tail_injective : Injective (fun z : E × Interior r => t z.1 z.2.val)
  junction_tail : ∀ (e d : E) (a : Junction m r) (b : Interior r), q e a.val ≠ t d b.val
  junction_avoids : ∀ (e : E) (a : Junction m r), q e a.val ∉ branchAnchors f x y
  tail_avoids : ∀ (e : E) (b : Interior r), t e b.val ∉ branchAnchors f x y

omit [Fintype E] in
/-- Pointwise avoidance is often the natural output of a reservoir argument. -/
theorem JunctionTailCertificate.of_pointwise (f : U ↪ V)
    (q : E → Fin (m + 1) → V) (t : E → Sequence V r) (x y : V)
    (hq : Injective (fun z : E × Junction m r => q z.1 z.2.val))
    (ht : Injective (fun z : E × Interior r => t z.1 z.2.val))
    (hqt : ∀ (e d : E) (a : Junction m r) (b : Interior r), q e a.val ≠ t d b.val)
    (hqold : ∀ (e : E) (a : Junction m r) (u : U), q e a.val ≠ f u)
    (htold : ∀ (e : E) (b : Interior r) (u : U), t e b.val ≠ f u)
    (hqanchor : ∀ (e : E) (a : Junction m r), q e a.val ≠ x ∧ q e a.val ≠ y)
    (htanchor : ∀ (e : E) (b : Interior r), t e b.val ≠ x ∧ t e b.val ≠ y) :
    JunctionTailCertificate f q t x y := by
  refine ⟨hq, ht, hqt, ?_, ?_⟩
  · intro e a hv
    rcases (mem_branchAnchors _ _ _ _).mp hv with ⟨u, hu⟩ | hx | hy
    · exact hqold e a u hu.symm
    · exact (hqanchor e a).1 hx
    · exact (hqanchor e a).2 hy
  · intro e b hv
    rcases (mem_branchAnchors _ _ _ _).mp hv with ⟨u, hu⟩ | hx | hy
    · exact htold e b u hu.symm
    · exact (htanchor e b).1 hx
    · exact (htanchor e b).2 hy

/-- Link-interior avoidance supplies both cross-piece separation fields that
involve links; the remaining primitive fields come from the certificate. -/
theorem internallySeparated_of_links (f : U ↪ V)
    (q : E → Fin (m + 1) → V) (t : E → Sequence V r) (x y : V)
    (p : E → Fin m → Sequence V j)
    (hstart : ∀ e a, p e a 0 = q e a.castSucc)
    (htail : ∀ e, t e 0 = q e (Fin.last m))
    (hcert : JunctionTailCertificate f q t x y)
    (hpinj : Injective (fun z : E × (Fin m × Interior j) => p z.1 z.2.1 z.2.2.val))
    (hpavoid : ∀ e a (b : Interior j), p e a b.val ∉ fixedForbidden f q t x y) :
    InternallySeparated p t := by
  refine InternallySeparated.of_junctions p t q hstart htail hpinj
    hcert.junction_injective hcert.tail_injective ?_ ?_ hcert.junction_tail
  · intro e d a b c heq
    apply hpavoid e a b
    rw [heq]
    exact junction_mem_fixedForbidden f q t x y d c.val
  · intro e d a b c heq
    apply hpavoid e a b
    rw [heq]
    exact tail_mem_fixedForbidden f q t x y d c.val

end Forbidden

section Anchored

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq V] {k : ℕ}

open scoped Classical in
/-- Full anchored copy from the selected primitive link paths.  In particular,
no injectivity or avoidance assumption is made on the concatenated paths. -/
def copyOfSelectedLinks
    (F : SimpleGraph (A ⊕ B)) (G : SimpleGraph V) (f : (A ⊕ B) ↪ V) (x y : V)
    (q : AnchoredPaths.Edge F → Fin (m + 1) → V)
    (t : AnchoredPaths.Edge F → Sequence V r)
    (p : AnchoredPaths.Edge F → Fin m → Sequence V j)
    (hm : 0 < m) (hj : 0 < j) (hk : m * j + r = k + 1)
    (hxy : x ≠ y) (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (hq_start : ∀ e, q e 0 = f (.inl e.val.1))
    (ht_start : ∀ e, t e 0 = q e (Fin.last m))
    (ht_end : ∀ e, t e (Fin.last r) = f (.inr e.val.2))
    (ht_step : ∀ e (i : Fin r), G.Adj (t e i.castSucc) (t e i.succ))
    (hcert : JunctionTailCertificate f q t x y)
    (hp : ∀ e a, IsLinkPath G q (e, a) (p e a))
    (hpavoid : ∀ e a (b : Interior j), p e a b.val ∉ fixedForbidden f q t x y)
    (hpinj : Injective (fun z : AnchoredPaths.Edge F × (Fin m × Interior j) =>
      p z.1 z.2.1 z.2.2.val)) :
    SimpleGraph.Copy (AnchoredPaths.graph F k) G := by
  classical
  let P : AnchoredPaths.Edge F → Fin (k + 2) → V :=
    fun e => concatOfLength hk (p e) (t e)
  have hsep : InternallySeparated p t :=
    internallySeparated_of_links f q t x y p (fun e a => (hp e a).start)
      ht_start hcert hpinj hpavoid
  have hav (e : AnchoredPaths.Edge F) (i : Fin k) :
      P e (AnchoredPaths.internalPosition i) ∉ branchAnchors f x y := by
    apply concatOfLength_internal_property_fin hk hm hj (p e) (t e)
      (fun v => v ∉ branchAnchors f x y)
    · intro a b hb
      exact hpavoid e a b (branchAnchors_subset_fixedForbidden f q t x y hb)
    · intro a
      rw [junctionValue_eq (p e) (t e) (q e) (fun a => (hp e a).start) (ht_start e)]
      exact hcert.junction_avoids e a
    · exact hcert.tail_avoids e
  refine AnchoredPaths.copyOfPaths F k G f P x y hxy ?_ ?_ h_old_anchor ?_
    h_left h_right ?_ ?_ ?_
  · exact family_internal_injective_fin hk hm hj p t hsep
  · intro v e i heq
    exact hav e i ((mem_branchAnchors _ _ _ _).mpr (Or.inl ⟨v, heq⟩))
  · intro e i
    constructor
    · intro heq
      exact hav e i ((mem_branchAnchors _ _ _ _).mpr (Or.inr (Or.inl heq)))
    · intro heq
      exact hav e i ((mem_branchAnchors _ _ _ _).mpr (Or.inr (Or.inr heq)))
  · intro e
    change concatOfLength hk (p e) (t e) 0 = _
    rw [concatOfLength_first hk hm hj, (hp e ⟨0, hm⟩).start]
    exact hq_start e
  · intro e
    exact (concatOfLength_last hk (p e) (t e)).trans (ht_end e)
  · intro e i
    exact concatOfLength_step hk hj G.Adj (p e) (t e)
      (joins_of_junctions (p e) (t e) (q e)
        (fun a => (hp e a).start) (fun a => (hp e a).finish) (ht_start e))
      (fun a => (hp e a).step) (ht_step e) i

open scoped Classical in
/-- Main assembly theorem.  A uniform ability to avoid any small set internally
selects all heavy links and embeds the actual canonical anchored graph.
The sufficient avoidance threshold is the explicit `selectionBudget`. -/
theorem isContained_of_avoiding_links
    (F : SimpleGraph (A ⊕ B)) (G : SimpleGraph V) (f : (A ⊕ B) ↪ V) (x y : V)
    (q : AnchoredPaths.Edge F → Fin (m + 1) → V)
    (t : AnchoredPaths.Edge F → Sequence V r) (j k : ℕ)
    (hm : 0 < m) (hj : 0 < j) (hk : m * j + r = k + 1)
    (hxy : x ≠ y) (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (hq_start : ∀ e, q e 0 = f (.inl e.val.1))
    (ht_start : ∀ e, t e 0 = q e (Fin.last m))
    (ht_end : ∀ e, t e (Fin.last r) = f (.inr e.val.2))
    (ht_step : ∀ e (i : Fin r), G.Adj (t e i.castSucc) (t e i.succ))
    (hcert : JunctionTailCertificate f q t x y)
    (havoid : ∀ (z : AnchoredPaths.Edge F × Fin m) (S : Finset V),
      S.card ≤ selectionBudget f q t x y j →
      ∃ p : Sequence V j, IsLinkPath G q z p ∧ ∀ i : Interior j, p i.val ∉ S) :
    AnchoredPaths.graph F k ⊑ G := by
  classical
  let : Nonempty V := ⟨x⟩
  obtain ⟨p, hp, hpavoid, hpinj⟩ :=
    exists_link_paths G q j (fixedForbidden f q t x y) havoid
  exact ⟨copyOfSelectedLinks F G f x y q t p hm hj hk hxy h_old_anchor
    h_left h_right hq_start ht_start ht_end ht_step hcert hp hpavoid hpinj⟩

open scoped Classical in
/-- The main theorem with a budget depending only on the finite source sizes
and the three lengths, not on overlaps in the prescribed vertex values. -/
theorem isContained_of_avoiding_links_card
    (F : SimpleGraph (A ⊕ B)) (G : SimpleGraph V) (f : (A ⊕ B) ↪ V) (x y : V)
    (q : AnchoredPaths.Edge F → Fin (m + 1) → V)
    (t : AnchoredPaths.Edge F → Sequence V r) (j k : ℕ)
    (hm : 0 < m) (hj : 0 < j) (hk : m * j + r = k + 1)
    (hxy : x ≠ y) (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (hq_start : ∀ e, q e 0 = f (.inl e.val.1))
    (ht_start : ∀ e, t e 0 = q e (Fin.last m))
    (ht_end : ∀ e, t e (Fin.last r) = f (.inr e.val.2))
    (ht_step : ∀ e (i : Fin r), G.Adj (t e i.castSucc) (t e i.succ))
    (hcert : JunctionTailCertificate f q t x y)
    (havoid : ∀ (z : AnchoredPaths.Edge F × Fin m) (S : Finset V),
      S.card ≤ cardinalityBudget (A ⊕ B) (AnchoredPaths.Edge F) m j r →
      ∃ p : Sequence V j, IsLinkPath G q z p ∧ ∀ i : Interior j, p i.val ∉ S) :
    AnchoredPaths.graph F k ⊑ G := by
  apply isContained_of_avoiding_links F G f x y q t j k hm hj hk hxy h_old_anchor
    h_left h_right hq_start ht_start ht_end ht_step hcert
  intro z S hS
  exact havoid z S (hS.trans (selectionBudget_le_cardinalityBudget f q t x y j))

end Anchored

end Erdos571.HeavyChainLift8
