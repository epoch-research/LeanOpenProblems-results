import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# A clique-free graph realizing small one-point extensions

Use pairs `(level, label)` from the initial ordinal of `κ = 2 ^ m`. A label
codes a set of raw vertices; it gives edges to the members of that set at
strictly lower levels. Retain vertices whose coded set contains no raw
triangle. In a four-clique, the other three vertices would form such a
triangle in the code of a highest vertex.

Every set of at most `m` raw vertices has a label since `κ ^ m = κ`. Also
`cf κ > m`, so one can place the label for `A` strictly above *all* of `S`.
-/

namespace Mask595

open Cardinal Set

private def TriangleFreeOn {W : Type} (G : SimpleGraph W) (B : Set W) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, G.Adj x y → G.Adj x z → G.Adj y z → False

section Graph

variable {L : Type} [LinearOrder L] (decode : L → Set (L × L))

private def rawGraph : SimpleGraph (L × L) where
  Adj p q := (q.1 < p.1 ∧ q ∈ decode p.2) ∨ (p.1 < q.1 ∧ p ∈ decode q.2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p ↦ by simp⟩

private def admissible : Set (L × L) :=
  {p | TriangleFreeOn (rawGraph decode) (decode p.2)}

private abbrev hostGraph := (rawGraph decode).induce (admissible decode)

private theorem host_cliqueFree : (hostGraph decode).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image (fun w : admissible decode ↦ w.val.1)
    (Finset.card_pos.mp (by rw [hs.card_eq]; decide))
  have hmem (w : admissible decode) (hw : w ∈ s.erase p) : w.val ∈ decode p.val.2 := by
    obtain ⟨hne, hs'⟩ := Finset.mem_erase.mp hw
    rcases hs.isClique hp hs' hne.symm with h | h
    · exact h.2
    · exact ((hmax w hs').not_gt h.1).elim
  have h3 : (hostGraph decode).IsNClique 3 (s.erase p) := hs.erase_of_mem hp
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := SimpleGraph.is3Clique_iff.mp h3
  exact p.property _ (hmem x (by simp [he])) _ (hmem y (by simp [he]))
    _ (hmem z (by simp [he])) hxy hxz hyz

private theorem host_extend {m : Cardinal} (hcof : m < Order.cof L)
    (hdecode : ∀ B : Set (L × L), #B ≤ m → ∃ l, decode l = B)
    (S A : Set (admissible decode)) (hS : #S ≤ m) (hAS : A ⊆ S)
    (hA : TriangleFreeOn (hostGraph decode) A) :
    ∃ t : admissible decode, t ∉ S ∧ ∀ v ∈ S, (hostGraph decode).Adj t v ↔ v ∈ A := by
  let level (v : admissible decode) : L := v.val.1
  have hsmall : #(level '' S) < Order.cof L := (mk_image_le.trans hS).trans_lt hcof
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp (fun h ↦ hsmall.not_ge (Order.cof_le h))
  have hlevel (v : admissible decode) (hv : v ∈ S) : v.val.1 < i :=
    hi _ (mem_image_of_mem level hv)
  obtain ⟨l, hl⟩ := hdecode (Subtype.val '' A)
    (mk_image_le.trans ((mk_le_mk_of_subset hAS).trans hS))
  have hgood : (i, l) ∈ admissible decode := by
    change TriangleFreeOn (rawGraph decode) (decode l)
    rw [hl]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact hA x hx y hy z hz
  let t : admissible decode := ⟨(i, l), hgood⟩
  refine ⟨t, fun ht ↦ (lt_irrefl i) (hlevel t ht), ?_⟩
  intro v hv
  change ((v.val.1 < i ∧ v.val ∈ decode l) ∨ (i < v.val.1 ∧ (i, l) ∈ decode v.val.2)) ↔ _
  simp [hlevel v hv, (hlevel v hv).asymm, hl]

end Graph

/-- Labels for all small subsets of the fixed raw vertex universe. -/
private theorem exists_decoder (m : Cardinal) (hm : ℵ₀ ≤ m) (L : Type) (hL : #L = 2 ^ m) :
    ∃ decode : L → Set (L × L), ∀ B : Set (L × L), #B ≤ m → ∃ l, decode l = B := by
  let C := {B : Set (L × L) // #B ≤ m}
  have hω : ℵ₀ ≤ #L := hL ▸ hm.trans (cantor m).le
  have hLL : #(L × L) = #L := by rw [mk_prod, lift_id, mul_eq_self hω]
  have hC : #C ≤ #L := calc
    #C ≤ (max #(L × L) ℵ₀) ^ m := mk_bounded_set_le _ _
    _ = #L := by rw [hLL, max_eq_left hω, hL, ← power_mul, mul_eq_self hm]
  obtain ⟨e⟩ := (le_def C L).mp hC
  have : Nonempty C := ⟨⟨∅, by simp⟩⟩
  refine ⟨fun l ↦ (Function.invFun e l).val, fun B hB ↦ ?_⟩
  exact ⟨e ⟨B, hB⟩, congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨B, hB⟩)⟩

/-- An infinite `K₄`-free graph realizing every triangle-free adjacency
pattern on a prescribed set of at most `m` vertices. -/
theorem exists_host (m : Cardinal.{0}) (hm : Cardinal.aleph0 ≤ m) :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ (S A : Set V), Cardinal.mk S ≤ m → A ⊆ S →
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z → G.Adj y z → False) →
        ∃ t : V, t ∉ S ∧ ∀ v ∈ S, G.Adj t v ↔ v ∈ A := by
  let κ : Cardinal := 2 ^ m
  let L := κ.ord.ToType
  have hL : #L = κ := mk_ord_toType _
  have hcof : m < Order.cof L := by
    change m < Order.cof κ.ord.ToType
    rw [Ordinal.cof_toType]
    exact lt_cof_ord_power hm one_lt_two
  obtain ⟨decode, hdecode⟩ := exists_decoder m hm L hL
  have extend := host_extend decode hcof hdecode
  refine ⟨admissible decode, ?_, hostGraph decode, host_cliqueFree decode, extend⟩
  -- A finite host would have to realize the empty pattern outside its entire vertex set.
  apply not_finite_iff_infinite.mp
  intro hfin
  obtain ⟨t, ht, _⟩ := extend univ ∅ (by rw [mk_univ]; exact (lt_aleph0_iff_finite.2 hfin).le.trans hm)
    (empty_subset _) (by simp [TriangleFreeOn])
  exact ht (mem_univ t)

end Mask595
