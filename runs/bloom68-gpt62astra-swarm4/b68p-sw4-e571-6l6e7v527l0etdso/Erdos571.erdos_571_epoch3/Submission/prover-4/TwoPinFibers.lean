import Submission.TwoPinInterface
import Submission.UpperExtraction

/-!
# Large endpoint fibers of paths

With ordered endpoints and one marked coordinate fixed, a segment injects into the product
of the endpoint fibers for its prefix and suffix. For an internal coordinate, both lengths
are positive and proper. Bounds at shorter lengths thus control the number of paths sharing
an internal vertex with any one path, allowing extraction of internally disjoint paths.
-/

open Finset Erdos571.UpperPathCount Erdos571.UpperThetaAssembly

namespace Erdos571.TwoPin

variable {V : Type*} [Fintype V] {m j : ℕ} {P : Finset (Fin (m + 1) → V)}

/-- Slicing a member of the original family gives a member of its segment finset. -/
theorem slice_mem_segments {p : Fin (m + 1) → V} (hp : p ∈ P) (s : ℕ) (h : s + j ≤ m) :
    slice p s h ∈ segments P j :=
  mem_segments.mpr ⟨p, hp, s, h, rfl⟩

/-- A subsegment of a segment still comes from the original path family. -/
theorem slice_mem_segments_of_mem {a : ℕ} {p : Fin (j + 1) → V} (hp : p ∈ segments P j)
    (s : ℕ) (h : s + a ≤ j) : slice p s h ∈ segments P a := by
  obtain ⟨q, hq, t, ht, rfl⟩ := mem_segments.mp hp
  rw [slice_slice]
  exact slice_mem_segments hq _ _

/-- All segments of simple paths are simple paths. -/
theorem segments_subset_pathSet {G : SimpleGraph V} (hP : P ⊆ pathSet G m) :
    segments P j ⊆ pathSet G j := by
  intro p hp
  obtain ⟨q, hq, s, hs, rfl⟩ := mem_segments.mp hp
  exact slice_mem_pathSet G (hP hq) s hs

/-- Pinned-coordinate product bound. Cutting at `i` is injective, and the two pieces lie
in the prefix and suffix endpoint fibers. This holds without any path hypothesis on `P`. -/
theorem card_le_split_fibers {x y z : V} (i : Fin (j + 1))
    {Q : Finset (Fin (j + 1) → V)} (hQ : Q ⊆ ends (segments P j) x y)
    (hz : ∀ q ∈ Q, q i = z) :
    Q.card ≤ (ends (segments P i.val) x z).card * (ends (segments P (j - i.val)) z y).card := by
  have hi : i.val ≤ j := Nat.le_of_lt_succ i.isLt
  have hl : 0 + i.val ≤ j := by omega
  have hr : i.val + (j - i.val) ≤ j := by omega
  let cut (q : Fin (j + 1) → V) := (slice q 0 hl, slice q i.val hr)
  rw [← card_product]
  apply card_le_card_of_injOn cut
  · intro q hq
    obtain ⟨hqP, hx, hy⟩ := mem_ends.mp (hQ hq)
    have el : slot 0 hl (Fin.last i.val) = i := Fin.ext (Nat.zero_add _)
    have er : slot i.val hr (Fin.last (j - i.val)) = Fin.last j := Fin.ext (by
      simp only [slot_val, Fin.val_last]; omega)
    exact mem_product.mpr ⟨mem_ends.mpr ⟨slice_mem_segments_of_mem hqP 0 hl, hx,
      by simpa only [cut, slice_apply, el] using hz q hq⟩,
      mem_ends.mpr ⟨slice_mem_segments_of_mem hqP i.val hr, hz q hq,
        by simpa only [cut, slice_apply, er] using hy⟩⟩
  · intro p _ q _ he
    funext u
    by_cases hu : u.val ≤ i.val
    · let a : Fin (i.val + 1) := ⟨u.val, by omega⟩
      have ea : slot 0 hl a = u := Fin.ext (Nat.zero_add _)
      simpa only [cut, slice_apply, ea] using congrFun (congrArg Prod.fst he) a
    · let b : Fin (j - i.val + 1) := ⟨u.val - i.val, by have := u.isLt; omega⟩
      have eb : slot i.val hr b = u := Fin.ext (by simp only [slot_val, b]; omega)
      simpa only [cut, slice_apply, eb] using congrFun (congrArg Prod.snd he) b

open scoped Classical in
/-- Only `(j - 1)²` pairs of internal slots can witness a conflict. For each pair the
marked-coordinate bound costs at most `L²` members of `Q`. -/
theorem card_internal_conflicts_le {L : ℕ} (hj : 2 ≤ j)
    (hsmall : ∀ a : ℕ, 1 ≤ a → a < j → SegBound P a L)
    {x y : V} {Q : Finset (Fin (j + 1) → V)} (hQ : Q ⊆ ends (segments P j) x y)
    (p : Fin (j + 1) → V) :
    (Q.filter fun q => ∃ v, HitsInternal p v ∧ HitsInternal q v).card ≤ (j - 1) ^ 2 * L ^ 2 := by
  classical
  let I : Finset (Fin (j + 1)) := (univ.erase 0).erase (Fin.last j)
  have memI (i : Fin (j + 1)) : i ∈ I ↔ i ≠ 0 ∧ i ≠ Fin.last j := by
    simp [I, and_comm]
  have hn : Fin.last j ≠ 0 := fun he => by have h : j = 0 := congrArg Fin.val he; omega
  have hcI : I.card = j - 1 := by simp [I, card_erase_of_mem, hn]
  let B (il : Fin (j + 1) × Fin (j + 1)) := Q.filter (fun q => q il.2 = p il.1)
  have hcover : (Q.filter fun q => ∃ v, HitsInternal p v ∧ HitsInternal q v) ⊆
      (I ×ˢ I).biUnion B := by
    intro q hq
    obtain ⟨hq, v, ⟨i, hi0, hij, hi⟩, ⟨l, hl0, hlj, hl⟩⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨(i, l), mem_product.mpr ⟨(memI i).2 ⟨hi0, hij⟩, (memI l).2 ⟨hl0, hlj⟩⟩,
      mem_filter.mpr ⟨hq, hl.trans hi.symm⟩⟩
  have hB (il) (hil : il ∈ I ×ˢ I) : (B il).card ≤ L ^ 2 := by
    obtain ⟨h0, hend⟩ := (memI il.2).1 (mem_product.mp hil).2
    have hp₀ : il.2.val ≠ 0 := fun he => h0 (Fin.ext he)
    have hpⱼ : il.2.val ≠ j := fun he => hend (Fin.ext he)
    have hle : il.2.val ≤ j := Nat.le_of_lt_succ il.2.isLt
    have h := card_le_split_fibers il.2 (Q := B il) ((filter_subset _ _).trans hQ)
      (fun q hq => (mem_filter.mp hq).2)
    rw [pow_two]
    exact h.trans (Nat.mul_le_mul (hsmall _ (by omega) (by omega) _ _)
      (hsmall _ (by omega) (by omega) _ _))
  exact (card_le_card hcover).trans (by
    simpa only [card_product, hcI, ← sq] using card_biUnion_le_card_mul (I ×ˢ I) B (L ^ 2) hB)

/-- A graph-independent threshold above which an endpoint pair supports more than `M`
pairwise internally disjoint `j`-paths. The shorter segment bounds are the only input to
the threshold: the ambient number of vertices and original path length do not enter. -/
theorem exists_high_threshold (j L M : ℕ) (hj : 2 ≤ j) :
    ∃ H : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
      (P : Finset (Fin (m + 1) → V)), P ⊆ pathSet G m →
      (∀ i : ℕ, 1 ≤ i → i < j → SegBound P i L) →
      ∀ x y : V, H < (ends (segments P j) x y).card → Ample G j M x y := by
  classical
  let k := (j - 1) ^ 2 * L ^ 2
  refine ⟨(M + 1) * (k + 1), ?_⟩
  intro V _ G m P hP hsmall x y hlarge
  let A := ends (segments P j) x y
  let R (p q : Fin (j + 1) → V) := ∃ v, HitsInternal p v ∧ HitsInternal q v
  have hsym : ∀ ⦃p q⦄, R p q → R q p := fun _ _ ⟨v, hp, hq⟩ => ⟨v, hq, hp⟩
  obtain ⟨Q, hQA, hcQ, hsep⟩ := UpperExtraction.thin_conflicts hsym k (M + 1) A
    (fun p _ => card_internal_conflicts_le hj hsmall (Q := A) (Subset.rfl) p) hlarge.le
  refine ⟨Q, hcQ, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpP, hx, hy⟩ := mem_ends.mp (hQA hp)
    exact ⟨(mem_pathSet G).mp (segments_subset_pathSet hP hpP), hx, hy⟩
  · intro p hp q hq hpq v hvp hvq
    exact hsep hp hq hpq ⟨v, hvp, hvq⟩

end Erdos571.TwoPin
