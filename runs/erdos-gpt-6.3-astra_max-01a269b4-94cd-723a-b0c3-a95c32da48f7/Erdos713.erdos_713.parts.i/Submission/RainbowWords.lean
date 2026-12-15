import Submission.RainbowMoments

/-! Expanding powers into words in the arcs. A word contributes the trace of
its matrix product, so cyclic permutations preserve its contribution. -/

open Finset Function
namespace EP713.Rainbow
noncomputable section
open scoped Classical

section Words

variable {A : Type} [Fintype A]

def words (A : Type) [Fintype A] (n : ℕ) : Finset (List A) :=
  univ.image (fun x : Fin n → A => List.ofFn x)

@[simp] lemma mem_words {L : List A} {n : ℕ} : L ∈ words A n ↔ L.length = n := by
  simp only [words, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; exact List.length_ofFn
  · rintro rfl; exact ⟨L.get, List.ofFn_get L⟩

lemma words_zero : words A 0 = {[]} := by ext; simp

variable {M : Type} [AddCommMonoid M]

lemma sum_words_cons (n : ℕ) (F : List A → M) :
    ∑ L ∈ words A (n+1), F L = ∑ a, ∑ L ∈ words A n, F (a :: L) := by
  symm
  rw [← sum_product']
  apply sum_bij (fun x _ => x.1 :: x.2)
  · rintro ⟨a, L⟩ h; simp_all
  · rintro ⟨a, L⟩ _ ⟨b, K⟩ _; simp
  · rintro (_ | ⟨a, L⟩) h
    · simp at h
    · exact ⟨(a, L), by simpa using h, rfl⟩
  · intros; rfl

lemma sum_words_add (n k : ℕ) (F : List A → M) :
    ∑ L ∈ words A (n+k), F L =
      ∑ P ∈ words A n, ∑ Q ∈ words A k, F (P ++ Q) := by
  symm
  rw [← sum_product']
  apply sum_nbij' (fun x => x.1 ++ x.2) (fun L => (L.take n, L.drop n))
  · rintro ⟨P, Q⟩ h; simp_all
  · intro L h; simp [mem_words.mp h]
  · rintro ⟨P, Q⟩ h
    have hP := mem_words.mp (mem_product.mp h).1
    change P.length = n at hP
    simp [← hP]
  · intro L _; exact List.take_append_drop _ _
  · intros; rfl

lemma sum_words_rotate {i n : ℕ} (hi : i ≤ n) (F : List A → M) :
    ∑ L ∈ words A n, F (L.rotate i) = ∑ L ∈ words A n, F L := by
  apply sum_nbij' (fun L => L.rotate i) (fun L => L.rotate (n-i))
  · simp
  · simp
  · intro L h
    rw [List.rotate_rotate, Nat.add_sub_of_le hi, ← mem_words.mp h, List.rotate_length]
  · intro L h
    rw [List.rotate_rotate, Nat.sub_add_cancel hi, ← mem_words.mp h, List.rotate_length]
  · intros; rfl

end Words

variable {V A W : Type} [Fintype A] [Fintype V] (s : A → V) (r : A → A)

def wordMat (L : List A) : Matrix V V ℝ := (L.map (step s r)).prod

lemma wordMat_cons (a : A) (L : List A) :
    wordMat s r (a :: L) = step s r a * wordMat s r L := by simp [wordMat]

lemma wordMat_append (P Q : List A) :
    wordMat s r (P ++ Q) = wordMat s r P * wordMat s r Q := by simp [wordMat]

lemma wordMat_nn (L : List A) (u v : V) : 0 ≤ wordMat s r L u v := by
  induction L generalizing u with
  | nil => simp [wordMat, Matrix.one_apply]; split <;> simp
  | cons a L ih =>
    rw [wordMat_cons, Matrix.mul_apply]
    apply sum_nonneg; intro x _
    apply mul_nonneg _ (ih x)
    rw [step, Matrix.single_apply]
    split
    · exact weight_nn s r a
    · exact le_rfl

lemma trace_nn (L : List A) : 0 ≤ (wordMat s r L).trace :=
  sum_nonneg fun u _ => wordMat_nn s r L u u

lemma sum_wordMat (n : ℕ) : ∑ L ∈ words A n, wordMat s r L = adj s r ^ n := by
  induction n with
  | zero => simp [words_zero, wordMat]
  | succ n ih =>
    rw [sum_words_cons, pow_succ', ← ih, adj, Matrix.sum_mul]
    simp only [wordMat_cons, Matrix.mul_sum]

lemma trace_rotate (L : List A) {i : ℕ} (hi : i ≤ L.length) :
    (wordMat s r (L.rotate i)).trace = (wordMat s r L).trace := by
  rw [List.rotate_eq_drop_append_take hi, wordMat_append, Matrix.trace_mul_comm,
    ← wordMat_append, List.take_append_drop]

lemma first_adjacent {L : List A} (hlen : 1 < L.length)
    (ht : (wordMat s r L).trace ≠ 0) : s (r L[0]) = s L[1] := by
  match L with
  | [] | [_] => simp at hlen
  | a :: b :: L =>
    change s (r a) = s b
    by_contra hn
    apply ht
    rw [wordMat_cons, wordMat_cons, ← mul_assoc, step, step,
        Matrix.single_mul_single_of_ne _ _ _ _ hn, zero_mul, Matrix.trace_zero]

variable (tags : A → Finset W)

/-- Tags in a word. -/
def footprint (P : List A) : Finset W := P.toFinset.biUnion tags

/-- The first arc meets one of the next `m` arcs in a tag. -/
def Bad (m : ℕ) : List A → Prop
  | [] => False
  | a :: L => ¬Disjoint (tags a) (footprint tags (L.take m))

omit [Fintype A] in
lemma separated {m k : ℕ} {L : List A} (h : ¬Bad tags m L)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hlen : k < L.length) :
    Disjoint (tags L[0]) (tags L[k]) := by
  cases L with
  | nil => simp at hlen
  | cons a L =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [Bad, not_not] at h
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      apply Disjoint.mono_right _ h
      have hi : k < (L.take m).length := by simp only [List.length_take]; simp at hlen; omega
      have hx := List.getElem_mem hi
      rw [List.getElem_take] at hx
      intro w hw
      exact mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hx, hw⟩

def HasRainbow (m : ℕ) [NeZero (2*m)] : Prop :=
  ∃ f : Fin (2*m) → A,
    (∀ i, s (r (f i)) = s (f (i+1))) ∧
    (∀ i j, i ≠ j → Disjoint (tags (f i)) (tags (f j)))

/-- For two different positions one of the two cyclic distances is in `[1,m]`. -/
lemma hasRainbow_of_no_rotation {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m)
    {L : List A} (hlen : L.length = 2*m) (ht : (wordMat s r L).trace ≠ 0)
    (hgood : ∀ i < 2*m, ¬ Bad tags m (L.rotate i)) : HasRainbow s r tags m := by
  let f : Fin (2*m) → A := fun i => L[i.val]'(by omega)
  have entry (i j : Fin (2*m)) (k : ℕ) (hk : k < 2*m) (h : (k+i.val) % (2*m) = j.val) :
      (L.rotate i.val)[k]'(by simpa [hlen]) = f j := by
    rw [List.getElem_rotate]
    exact getElem_congr rfl (by rwa [hlen]) _
  have first (i : Fin (2*m)) := entry i i 0 (by omega) (by simp [Nat.mod_eq_of_lt i.isLt])
  refine ⟨f, ?_, ?_⟩
  · intro i
    have next := entry i (i+1) 1 (by omega) (by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*m), Nat.add_comm])
    rw [← next, ← first i]
    apply first_adjacent
    rw [trace_rotate s r _ (by omega : i.val ≤ L.length)]
    exact ht
  · have pair (i j : Fin (2*m)) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ m)
        (h : (k+i.val) % (2*m) = j.val) : Disjoint (tags (f i)) (tags (f j)) := by
      rw [← first i, ← entry i j k (by omega) h]
      exact separated tags (hgood i.val i.isLt) hk hk' (by simp only [List.length_rotate]; omega)
    have ordered (i j : Fin (2*m)) (hl : i.val < j.val) :
        Disjoint (tags (f i)) (tags (f j)) := by
      by_cases h : j.val - i.val ≤ m
      · apply pair i j (j.val - i.val) (by omega) h
        rw [Nat.sub_add_cancel hl.le, Nat.mod_eq_of_lt j.isLt]
      · apply Disjoint.symm
        apply pair j i (i.val + 2*m - j.val) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : j.val ≤ i.val + 2*m),
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    intro i j hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact ordered i j h
    · exact (ordered j i h).symm

def badWeight (m : ℕ) (L : List A) : ℝ :=
  if Bad tags m L then (wordMat s r L).trace else 0

def badTotal (m : ℕ) : ℝ := ∑ L ∈ words A (2*m), badWeight s r tags m L

lemma badWeight_nn (m : ℕ) (L : List A) : 0 ≤ badWeight s r tags m L := by
  unfold badWeight
  split
  · exact trace_nn s r L
  · exact le_rfl

lemma badTotal_lower {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m)
    (hno : ¬HasRainbow s r tags m) : mom s r m ≤ (↑(2*m) : ℝ) * badTotal s r tags m := by
  rw [mom, ← sum_wordMat, Matrix.trace_sum]
  calc
    _ ≤ ∑ L ∈ words A (2*m), ∑ i ∈ range (2*m), badWeight s r tags m (L.rotate i) := by
      apply sum_le_sum; intro L hL
      have hlen := mem_words.mp hL
      by_cases ht : (wordMat s r L).trace = 0
      · rw [ht]; exact sum_nonneg fun _ _ => badWeight_nn s r tags _ _
      have hex : ∃ i < 2*m, Bad tags m (L.rotate i) := by
        by_contra! h
        exact hno (hasRainbow_of_no_rotation s r tags hm hlen ht h)
      obtain ⟨i, hi, hb⟩ := hex
      refine le_trans ?_ (single_le_sum (f := fun j => badWeight s r tags m (L.rotate j))
        (fun _ _ => badWeight_nn s r tags _ _) (mem_range.mpr hi))
      rw [badWeight, if_pos hb, trace_rotate s r _ (by omega : i ≤ L.length)]
    _ = ∑ _i ∈ range (2*m), badTotal s r tags m := by
      rw [sum_comm]
      apply sum_congr rfl; intro i hi
      exact sum_words_rotate (mem_range.mp hi).le (badWeight s r tags m)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end
end EP713.Rainbow
