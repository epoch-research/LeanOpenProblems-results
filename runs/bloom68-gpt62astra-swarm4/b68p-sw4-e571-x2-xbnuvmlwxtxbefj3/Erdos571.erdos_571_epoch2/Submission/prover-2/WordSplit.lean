import Submission.PathWords

/-! # Splitting and counting finite families of words

The split at `i` includes vertex `i` on both sides. No validity, injectivity, or
finiteness hypothesis on the vertex type is needed for these counts.
-/

namespace Erdos571.Routing.Word

open Function Finset

variable {V : Type*} {j : ℕ}

/-- The prefix ending at `i`, including both boundary vertices. -/
abbrev prefixAt (p : Word V j) (i : Fin (j + 1)) : Word V i.val :=
  p.seg 0 i.val (by omega)

/-- The suffix starting at `i`, including both boundary vertices. -/
abbrev suffixAt (p : Word V j) (i : Fin (j + 1)) : Word V (j - i.val) :=
  p.seg i.val (j - i.val) (by omega)

/-- Taking a segment of a segment adds their starting offsets. -/
@[simp] theorem seg_seg (p : Word V j) (s m : ℕ) (h : s + m ≤ j)
    (t n : ℕ) (ht : t + n ≤ m) :
    (p.seg s m h).seg t n ht = p.seg (s + t) n (by omega) := by
  funext k
  simp [seg, Nat.add_assoc]

@[simp] theorem ends_seg (p : Word V j) (s m : ℕ) (h : s + m ≤ j) :
    (p.seg s m h).ends = (p ⟨s, by omega⟩, p ⟨s + m, by omega⟩) := by
  simp [ends, seg]

@[simp] theorem ends_prefixAt (p : Word V j) (i : Fin (j + 1)) :
    (p.prefixAt i).ends = (p 0, p i) := by simp [prefixAt]

@[simp] theorem ends_suffixAt (p : Word V j) (i : Fin (j + 1)) :
    (p.suffixAt i).ends = (p i, p (Fin.last j)) := by
  simp [suffixAt, show i.val + (j - i.val) = j by omega, Fin.last]

/-- Equality of segments identifies every vertex in their closed index interval. -/
theorem eq_at_of_seg_eq {p q : Word V j} {s m : ℕ} {h : s + m ≤ j}
    (he : p.seg s m h = q.seg s m h) (k : Fin (j + 1))
    (h₁ : s ≤ k.val) (h₂ : k.val ≤ s + m) : p k = q k := by
  let t : Fin (m + 1) := ⟨k.val - s, by omega⟩
  have ht : (⟨s + t.val, by dsimp [t]; omega⟩ : Fin (j + 1)) = k :=
    Fin.ext (by dsimp [t]; omega)
  simpa only [seg, ht] using congrFun he t

/-- If outside vertices are pinned, a word is determined by its segment. -/
theorem eq_of_seg_eq_of_outside {p q : Word V j} {s m : ℕ} {h : s + m ≤ j}
    (he : p.seg s m h = q.seg s m h)
    (hout : ∀ k : Fin (j + 1), k.val < s ∨ s + m < k.val → p k = q k) : p = q := by
  funext k
  by_cases hk : k.val < s ∨ s + m < k.val
  · exact hout k hk
  · exact eq_at_of_seg_eq he k (by omega) (by omega)

/-- The two pieces determine the word, even for a split at an endpoint. -/
theorem split_injective (i : Fin (j + 1)) :
    Injective (fun p : Word V j ↦ (p.prefixAt i, p.suffixAt i)) := by
  intro p q he
  funext k
  by_cases hk : k.val ≤ i.val
  · exact eq_at_of_seg_eq (h := show 0 + i.val ≤ j by omega)
      (congrArg Prod.fst he : p.prefixAt i = q.prefixAt i) k
      (by omega) (by omega)
  · exact eq_at_of_seg_eq (h := show i.val + (j - i.val) ≤ j by omega)
      (congrArg Prod.snd he : p.suffixAt i = q.suffixAt i) k
      (by omega) (by omega)

/-- A family whose two pieces belong to `L` and `R` has at most `#L * #R` words. -/
theorem card_split_le (A : Finset (Word V j)) (i : Fin (j + 1))
    (L : Finset (Word V i.val)) (R : Finset (Word V (j - i.val)))
    (hL : ∀ p ∈ A, p.prefixAt i ∈ L) (hR : ∀ p ∈ A, p.suffixAt i ∈ R) :
    A.card ≤ L.card * R.card := by
  rw [← card_product]
  exact card_le_card_of_injOn _ (fun p hp ↦ mem_product.mpr ⟨hL p hp, hR p hp⟩)
    (split_injective i).injOn

variable [DecidableEq V]

/-- Interior visits are decidable by checking the finite set of indices. -/
instance decidableThrough (p : Word V j) (z : V) : Decidable (p.Through z) := by
  unfold Through
  infer_instance

/-- Pinning the endpoints and the split vertex permits counting in the two
*ordered endpoint fibers*, not the full families of pieces. -/
theorem card_filter_at_le_product (A : Finset (Word V j)) (i : Fin (j + 1))
    (L : Finset (Word V i.val)) (R : Finset (Word V (j - i.val))) (e : V × V) (z : V)
    (hL : ∀ p ∈ A, p.prefixAt i ∈ L) (hR : ∀ p ∈ A, p.suffixAt i ∈ R) :
    (A.filter (fun p ↦ p.ends = e ∧ p i = z)).card ≤
      (L.filter (fun q ↦ q.ends = (e.1, z))).card * (R.filter (fun q ↦ q.ends = (z, e.2))).card := by
  apply card_split_le _ i
  · intro p hp
    obtain ⟨hpA, he, hz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hL p hpA, by
      rw [ends_prefixAt, hz, show p 0 = e.1 from congrArg Prod.fst he]⟩
  · intro p hp
    obtain ⟨hpA, he, hz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hR p hpA, by
      rw [ends_suffixAt, hz, show p (Fin.last j) = e.2 from congrArg Prod.snd he]⟩

/-- All positive-length proper segments belong to the designated families.
There is no assumption on empty segments or on the full word. -/
def ProperSegsIn (A : Finset (Word V j)) (B : (m : ℕ) → Finset (Word V m)) : Prop :=
  ∀ p ∈ A, ∀ s m, 0 < m → m < j → ∀ h : s + m ≤ j, p.seg s m h ∈ B m

/-- With length-dependent fiber bounds, a fixed interior position costs only
`F i * F (j - i)`. -/
theorem card_filter_at_le_mul (A : Finset (Word V j)) (B : (m : ℕ) → Finset (Word V m))
    (F : ℕ → ℕ) (hseg : ProperSegsIn A B)
    (hB : ∀ m, 0 < m → m < j → ∀ d : V × V, ((B m).filter (fun q ↦ q.ends = d)).card ≤ F m)
    (e : V × V) (z : V) (i : Fin (j + 1)) (hi₁ : 0 < i.val) (hi₂ : i.val < j) :
    (A.filter (fun p ↦ p.ends = e ∧ p i = z)).card ≤ F i.val * F (j - i.val) := by
  refine (card_filter_at_le_product A i (B i.val) (B (j - i.val)) e z ?_ ?_).trans ?_
  · exact fun p hp ↦ hseg p hp 0 i.val hi₁ hi₂ _
  · exact fun p hp ↦ hseg p hp i.val (j - i.val) (by omega) (by omega) _
  · exact Nat.mul_le_mul (hB _ hi₁ hi₂ _) (hB _ (by omega) (by omega) _)

/-- Uniform specialization of the fixed-index product bound. -/
theorem card_filter_at_le_sq (A : Finset (Word V j)) (B : (m : ℕ) → Finset (Word V m))
    (F : ℕ) (hseg : ProperSegsIn A B)
    (hB : ∀ m, 0 < m → m < j → ∀ d : V × V, ((B m).filter (fun q ↦ q.ends = d)).card ≤ F)
    (e : V × V) (z : V) (i : Fin (j + 1)) (hi₁ : 0 < i.val) (hi₂ : i.val < j) :
    (A.filter (fun p ↦ p.ends = e ∧ p i = z)).card ≤ F ^ 2 := by
  simpa only [pow_two] using card_filter_at_le_mul A B (fun _ ↦ F) hseg hB e z i hi₁ hi₂

/-- An interior occurrence contributes to at least one fixed-position count.
Repeated vertices need not give unique occurrences. -/
theorem card_filter_through_le_sum (A : Finset (Word V j)) (e : V × V) (z : V) :
    (A.filter (fun p ↦ p.ends = e ∧ p.Through z)).card ≤
      ∑ i ∈ Ioo (0 : Fin (j + 1)) (Fin.last j), (A.filter (fun p ↦ p.ends = e ∧ p i = z)).card := by
  let I := Ioo (0 : Fin (j + 1)) (Fin.last j)
  let S (i : Fin (j + 1)) := A.filter (fun p ↦ p.ends = e ∧ p i = z)
  calc
    _ ≤ (I.biUnion S).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hpA, he, i, hi₁, hi₂, hz⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨i, mem_Ioo.mpr ⟨hi₁, hi₂⟩, mem_filter.mpr ⟨hpA, he, hz⟩⟩
    _ ≤ _ := card_biUnion_le

/-- Any uniform bound at fixed interior positions incurs only `j - 1` positions. -/
theorem card_filter_through_le_of_at (A : Finset (Word V j)) (e : V × V) (z : V) (K : ℕ)
    (hat : ∀ i : Fin (j + 1), 0 < i.val → i.val < j →
      (A.filter (fun p ↦ p.ends = e ∧ p i = z)).card ≤ K) :
    (A.filter (fun p ↦ p.ends = e ∧ p.Through z)).card ≤ (j - 1) * K := by
  refine (card_filter_through_le_sum A e z).trans ?_
  calc
    _ ≤ ∑ _i ∈ Ioo (0 : Fin (j + 1)) (Fin.last j), K :=
      sum_le_sum fun i hi ↦ hat i (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2
    _ = _ := by simp [Fin.card_Ioo]

/-- Light proper subsegments imply a `j * F^2` bound on all paths with given
endpoints passing through `z` in the interior. Valid also for `j = 0, 1`. -/
theorem card_filter_through_le (A : Finset (Word V j)) (B : (m : ℕ) → Finset (Word V m))
    (F : ℕ) (hseg : ProperSegsIn A B)
    (hB : ∀ m, 0 < m → m < j → ∀ d : V × V, ((B m).filter (fun q ↦ q.ends = d)).card ≤ F)
    (e : V × V) (z : V) : (A.filter (fun p ↦ p.ends = e ∧ p.Through z)).card ≤ j * F ^ 2 :=
  (card_filter_through_le_of_at A e z (F ^ 2) (card_filter_at_le_sq A B F hseg hB e z)).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le ..))

/-- Bound any already pinned family by a single segment endpoint fiber. This
includes prefixes (`s = 0`), suffixes (`s + m = j`), and full-length segments. -/
theorem card_le_of_pinnedSeg (A : Finset (Word V j)) (s m : ℕ) (h : s + m ≤ j)
    (B : Finset (Word V m)) (e : V × V)
    (hseg : ∀ p ∈ A, p.seg s m h ∈ B) (he : ∀ p ∈ A, (p.seg s m h).ends = e)
    (hout : ∀ p ∈ A, ∀ q ∈ A, ∀ k : Fin (j + 1), k.val < s ∨ s + m < k.val → p k = q k) :
    A.card ≤ (B.filter (fun q ↦ q.ends = e)).card := by
  exact card_le_card_of_injOn (fun p ↦ p.seg s m h)
    (fun p hp ↦ mem_filter.mpr ⟨hseg p hp, he p hp⟩)
    (fun p hp q hq heq ↦ eq_of_seg_eq_of_outside heq (hout p hp q hq))

/-- Filtered form: pin every vertex strictly outside the segment to the
corresponding vertex of a reference word `w`, and prescribe the segment endpoints. -/
theorem card_filter_pinnedSeg_le (A : Finset (Word V j)) (s m : ℕ) (h : s + m ≤ j)
    (B : Finset (Word V m)) (e : V × V) (w : Word V j) (hseg : ∀ p ∈ A, p.seg s m h ∈ B) :
    (A.filter (fun p ↦ (p.seg s m h).ends = e ∧
      ∀ k : Fin (j + 1), k.val < s ∨ s + m < k.val → p k = w k)).card ≤
      (B.filter (fun q ↦ q.ends = e)).card := by
  apply card_le_of_pinnedSeg _ s m h
  · exact fun p hp ↦ hseg p (mem_filter.mp hp).1
  · exact fun _ hp ↦ (mem_filter.mp hp).2.1
  · exact fun _ hp _ hq k hk ↦ ((mem_filter.mp hp).2.2 k hk).trans ((mem_filter.mp hq).2.2 k hk).symm

end Erdos571.Routing.Word
