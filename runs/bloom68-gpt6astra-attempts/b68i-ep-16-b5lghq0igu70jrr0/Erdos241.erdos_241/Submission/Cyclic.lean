import Submission.BoseChowla

/-!
# Transferring cyclic strong Bᵣ sets to integer intervals

For a positive modulus `M`, the representatives `a.val + 1` lie in `[1,M]`.
Equality of their integer sums implies equality of the corresponding sums in
`ZMod M` after cancelling the common cardinality. Thus this transfer preserves
strong Bᵣ, including repeated summands, with no increase in interval length.
-/

namespace Erdos241.Cyclic

/-- Strong Bᵣ in a cyclic group, formulated using full multisets. -/
def IsB {M : ℕ} (r : ℕ) (A : Finset (ZMod M)) : Prop :=
  ∀ s t : Multiset (ZMod M), s.card = r → t.card = r →
    (∀ a ∈ s, a ∈ A) → (∀ a ∈ t, a ∈ A) → s.sum = t.sum → s = t

/-- The positive integer representatives of the elements of a cyclic set. -/
def representatives {M : ℕ} (A : Finset (ZMod M)) : Finset ℕ :=
  A.image (fun a ↦ a.val + 1)

lemma representative_injective {M : ℕ} [NeZero M] :
    Function.Injective (fun a : ZMod M ↦ a.val + 1) := by
  intro a b hab
  exact ZMod.val_injective M (Nat.add_right_cancel hab)

lemma representatives_subset {M : ℕ} (hM : 0 < M) (A : Finset (ZMod M)) :
    representatives A ⊆ Finset.Icc 1 M := by
  let : NeZero M := ⟨Nat.ne_of_gt hM⟩
  intro n hn
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _),
    Nat.succ_le_of_lt (ZMod.val_lt a)⟩

lemma card_representatives {M : ℕ} (hM : 0 < M) (A : Finset (ZMod M)) :
    (representatives A).card = A.card := by
  let : NeZero M := ⟨Nat.ne_of_gt hM⟩
  exact Finset.card_image_of_injective A representative_injective

/-- Integer representatives preserve all multiset sum uniqueness relations. -/
theorem isB_representatives {M r : ℕ} (hM : 0 < M) {A : Finset (ZMod M)}
    (hA : IsB r A) : BoseChowla.IsB r (representatives A) := by
  let : NeZero M := ⟨Nat.ne_of_gt hM⟩
  let e : ZMod M → ℕ := fun a ↦ a.val + 1
  have he : Function.Injective e := representative_injective
  have lift (m : Multiset ℕ) (hm : ∀ b ∈ m, b ∈ representatives A) :
      ∃ s : Multiset (ZMod M), s.map e = m := by
    apply BoseChowla.exists_multiset_map
    intro b hb
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hm b hb)
    exact ⟨a, ha⟩
  intro m n hm hn hmem hnem hsum
  obtain ⟨s, rfl⟩ := lift m hmem
  obtain ⟨t, rfl⟩ := lift n hnem
  have hs : s.card = r := by simpa using hm
  have ht : t.card = r := by simpa using hn
  have memA (u : Multiset (ZMod M))
      (hu : ∀ b ∈ u.map e, b ∈ representatives A) : ∀ a ∈ u, a ∈ A := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp
      (hu (e a) (Multiset.mem_map.mpr ⟨a, ha, rfl⟩))
    have : b = a := he hba
    simpa only [this] using hb
  have cast_sum (u : Multiset (ZMod M)) :
      ((u.map e).sum : ZMod M) = u.sum + (u.card : ZMod M) := by
    simp [e, Multiset.sum_map_add]
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod M)) hsum
  rw [cast_sum, cast_sum, hs, ht] at hcast
  exact congrArg (Multiset.map e)
    (hA s t hs ht (memA s hmem) (memA t hnem) (add_right_cancel hcast))

/-- A cyclic construction of modulus `M` gives an integer construction in `[1,M]`
with exactly the same cardinality. -/
theorem exists_integer {M r : ℕ} (hM : 0 < M) {A : Finset (ZMod M)}
    (hA : IsB r A) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧ B.card = A.card ∧ BoseChowla.IsB r B :=
  ⟨representatives A, representatives_subset hM A, card_representatives hM A,
    isB_representatives hM hA⟩

end Erdos241.Cyclic
