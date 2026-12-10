import Submission.PathAPI

/-! # Bounding and packing paths with prescribed endpoints -/

namespace E571

variable {V : Type*}

open Classical in
/-- A path through `v` at position `l` is determined by its prefix from `x` to `v`
and its suffix from `v` to `y`. No simplicity assumption is needed here. -/
theorem card_paths_through_split_le {j : ℕ} {x y : V} (A : Finset (PFrame V j))
    (hA : ∀ p ∈ A, p 0 = x ∧ p (Fin.last j) = y) (l : ℕ) (hl : l ≤ j) (v : V) :
    (A.filter (fun p => p ⟨l, by omega⟩ = v)).card ≤
      (fib (A.image (seg 0 l (by omega))) x v).card *
      (fib (A.image (seg l (j - l) (by omega))) v y).card := by
  classical
  let pre := @seg V j 0 l (by omega)
  let suf := @seg V j l (j - l) (by omega)
  let L := fib (A.image pre) x v
  let R := fib (A.image suf) v y
  calc
    _ ≤ (L ×ˢ R).card := by
      apply Finset.card_le_card_of_injOn (fun p => (pre p, suf p))
      · intro p hp
        obtain ⟨hpA, hv⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hy⟩ := hA p hpA
        have hlen : l + (j - l) = j := by omega
        apply Finset.mem_product.mpr
        constructor
        · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem pre hpA, ?_, ?_⟩
          · simpa [pre, seg] using hx
          · simpa [pre, seg] using hv
        · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem suf hpA, ?_, ?_⟩
          · simpa [suf, seg] using hv
          · exact (congrArg p (Fin.ext (by simp [hlen]))).trans hy
      · intro p _ q _ he
        have hpre : pre p = pre q := congrArg Prod.fst he
        have hsuf : suf p = suf q := congrArg Prod.snd he
        funext i
        by_cases hi : i.val ≤ l
        · simpa [pre, seg] using congrFun hpre ⟨i.val, by omega⟩
        · have hv : l + (i.val - l) = i.val := by omega
          simpa [suf, seg, hv] using congrFun hsuf ⟨i.val - l, by omega⟩
    _ = L.card * R.card := Finset.card_product L R

private def shareInterior {j : ℕ} (p q : PFrame V j) : Prop :=
  ∃ i t, Internal i ∧ Internal t ∧ p i = q t

private theorem shareInterior_symm {j : ℕ} {p q : PFrame V j} (h : shareInterior p q) :
    shareInterior q p := by
  obtain ⟨i, t, hi, ht, he⟩ := h
  exact ⟨t, i, ht, hi, he.symm⟩

open Classical in
/-- Union bound over ordered pairs of interior positions, one on each path. -/
private theorem card_shareInterior_le {j K : ℕ} (A : Finset (PFrame V j)) (p : PFrame V j)
    (hthrough : ∀ (t : Fin (j + 1)), Internal t → ∀ v : V,
      (A.filter (fun q => q t = v)).card ≤ K) :
    (A.filter (shareInterior p)).card ≤ (j + 1) ^ 2 * K := by
  classical
  let I := (Finset.univ : Finset (Fin (j + 1))).filter Internal
  let U (z : Fin (j + 1) × Fin (j + 1)) := A.filter (fun q => q z.2 = p z.1)
  have hI {t : Fin (j + 1)} (ht : Internal t) : t ∈ I := by simp [I, ht]
  have hIcard : I.card ≤ j + 1 := by simpa using I.card_le_univ
  calc
    _ ≤ ((I ×ˢ I).biUnion U).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqA, i, t, hi, ht, he⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨(i, t), Finset.mem_product.mpr ⟨hI hi, hI ht⟩,
        Finset.mem_filter.mpr ⟨hqA, he.symm⟩⟩
    _ ≤ ∑ z ∈ I ×ˢ I, (U z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ I ×ˢ I, K := by
      apply Finset.sum_le_sum
      intro z hz
      exact hthrough z.2 (Finset.mem_filter.mp (Finset.mem_product.mp hz).2).2 (p z.1)
    _ = (I.card * I.card) * K := by simp
    _ ≤ (j + 1) ^ 2 * K := by
      rw [pow_two]
      exact Nat.mul_le_mul_right K (Nat.mul_le_mul hIcard hIcard)

open Classical in
/-- Greedily keep an element and discard its (closed) conflict neighborhood. -/
private theorem greedy_subset {α : Type*} (r : α → α → Prop) (hrefl : ∀ a, r a a)
    (hsym : ∀ {a b}, r a b → r b a) (K m : ℕ) (A : Finset α)
    (hb : ∀ a ∈ A, (A.filter (r a)).card ≤ K) (hc : K * m < A.card) :
    ∃ S ⊆ A, S.card = m ∧ (S : Set α).Pairwise (fun a b => ¬r a b) := by
  classical
  induction m generalizing A with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card from (Nat.zero_le _).trans_lt hc)
    let B := A.filter (fun b => ¬r a b)
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hb' (b : α) (hbB : b ∈ B) : (B.filter (r b)).card ≤ K :=
      (Finset.card_le_card (Finset.filter_subset_filter (r b) hBA)).trans (hb b (hBA hbB))
    have hc' : K * m < B.card := by
      have hsum : (A.filter (r a)).card + B.card = A.card :=
        Finset.card_filter_add_card_filter_not (r a)
      have hbad := hb a ha
      rw [Nat.mul_succ] at hc
      omega
    obtain ⟨S, hSB, hsize, hsep⟩ := ih B hb' hc'
    have hclear (b : α) (hbS : b ∈ S) : ¬r a b := (Finset.mem_filter.mp (hSB hbS)).2
    have hnot : a ∉ S := fun haS => hclear a haS (hrefl a)
    refine ⟨insert a S, Finset.insert_subset ha (hSB.trans hBA), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, hsize]
    · rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hsep, fun b hbS _ => ⟨hclear b hbS, fun h => hclear b hbS (hsym h)⟩⟩

open Classical in
/-- Bounded proper prefix and suffix fibers force a large family of simple paths
between common endpoints to contain `M` pairwise internally disjoint paths. -/
theorem richPair_of_card_gt {G : SimpleGraph V} {j F M : ℕ} {x y : V} (hj : 2 ≤ j)
    (A : Finset (PFrame V j)) (hA : ∀ p ∈ A, IsSP G p ∧ p 0 = x ∧ p (Fin.last j) = y)
    (hpre : ∀ (l : ℕ) (_h0 : 0 < l) (_hl : l < j) (v : V),
      (fib (A.image (seg 0 l (by omega))) x v).card ≤ F)
    (hsuf : ∀ (l : ℕ) (_h0 : 0 < l) (_hl : l < j) (v : V),
      (fib (A.image (seg l (j - l) (by omega))) v y).card ≤ F) :
    (j + 1) ^ 2 * F ^ 2 * M < A.card → RichPair G j M x y := by
  classical
  intro hlarge
  have hthrough (t : Fin (j + 1)) (ht : Internal t) (v : V) :
      (A.filter (fun p => p t = v)).card ≤ F ^ 2 := by
    rw [pow_two]
    exact (card_paths_through_split_le A (fun p hp => (hA p hp).2) t.val ht.2.le v).trans
      (Nat.mul_le_mul (hpre t.val ht.1 ht.2 v) (hsuf t.val ht.1 ht.2 v))
  have hself (p : PFrame V j) : shareInterior p p := by
    let i : Fin (j + 1) := ⟨1, by omega⟩
    have hi : Internal i := ⟨Nat.zero_lt_one, by change 1 < j; omega⟩
    exact ⟨i, i, hi, hi, rfl⟩
  obtain ⟨S, hSA, hsize, hsep⟩ := greedy_subset shareInterior hself shareInterior_symm
    ((j + 1) ^ 2 * F ^ 2) M A (fun p _ => card_shareInterior_le A p hthrough) hlarge
  let e : Fin M ≃ S := (Finset.equivFinOfCardEq hsize).symm
  refine ⟨fun u => (e u).val, fun u => hA _ (hSA (e u).property), ?_⟩
  intro u v huv i t hi ht he
  have hne : (e u).val ≠ (e v).val := fun h => huv (e.injective (Subtype.ext h))
  exact hsep (e u).property (e v).property hne ⟨i, t, hi, ht, he⟩

end E571
