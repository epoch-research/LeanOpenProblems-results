import Submission.StreamEdges

/-! # Counting far hits by increasing stage rows

The covering list may include extra rows. Filtering it to increasing far rows
above the cutoff gives an exact formula; the unfiltered list gives an upper bound.
-/

namespace Erdos66.Stream.Configuration

open Finset ProductBernoulli KeyEdges

variable (C : Configuration)

/-- Activated ordered pairs in one raw row (with multiplicity at the level of
integer pairs, not just distinct key pairs). -/
noncomputable def activeRawRow (i l n : ℕ) (A : Finset Key) : Finset (ℕ × ℕ) :=
  (C.rawPairs i l n).filter fun z ↦ ({C.key i z.1, C.key l z.2} : Finset Key) ⊆ A

variable (j : ℕ → ℕ)

lemma sum_hit_rawPairs (hj : C.ValidIndex j) (i l n : ℕ) (A : Finset Key) :
    ∑ z ∈ C.rawPairs i l n, hit (C.repSupport j z) A = (C.activeRawRow i l n A).card := by
  simp only [activeRawRow, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl
  intro z hz
  obtain ⟨_, h1, h2⟩ := mem_rawPairs.mp hz
  have hr : rowIndex j z = (i,l) := Prod.ext (hj _ _ h1) (hj _ _ h2)
  rw [C.support_of_row j hr]
  rfl

private lemma cut_le_of_active_left {A : Finset Key} {cut : ℕ} (hcut : ∀ a ∈ A, cut ≤ a.stage)
    {z : ℕ × ℕ} (h : C.repSupport j z ⊆ A) : cut ≤ j z.1 :=
  hcut (C.keyAt j z.1) (h (Finset.mem_insert_self ..))

variable (R : ℕ × ℕ → Prop) (n : ℕ)

private lemma farHits_eq_increasing (hR : ∀ i l, R (i,l) ↔ R (l,i))
    {cut : ℕ} (href : ∀ i, cut ≤ i → R (i,i)) (A : Finset Key) (hcut : ∀ a ∈ A, cut ≤ a.stage) :
    C.farHits j R n A = 2 * ∑ z ∈ C.rows j n (fun u ↦ cut ≤ u.1 ∧ u.1 < u.2 ∧ ¬ R u),
      hit (C.repSupport j z) A := by
  classical
  let S := C.rows j n (fun u ↦ ¬ R u)
  let k (z : ℕ × ℕ) := j z.1
  let w (z : ℕ × ℕ) := hit (C.repSupport j z) A
  have hs : ∀ z ∈ S, z.swap ∈ S := C.rows_swap j n _ (fun i l h h' ↦ h ((hR i l).mpr h'))
  have hw : ∀ z ∈ S, w z.swap = w z := by
    intro z _
    change hit ({C.keyAt j z.2, C.keyAt j z.1} : Finset Key) A = hit {C.keyAt j z.1, C.keyAt j z.2} A
    rw [Finset.pair_comm]
  have hloops : ∑ z ∈ loops S Prod.swap k, w z = 0 := by
    apply sum_eq_zero
    intro z hz
    obtain ⟨hsz, heq⟩ := mem_filter.mp hz
    change j z.1 = j z.2 at heq
    have hfar : ¬ R (j z.1, j z.2) := ((C.mem_rows ..).mp hsz).2.2.2
    apply if_neg
    intro h
    apply hfar
    rw [← heq]
    exact href _ (C.cut_le_of_active_left j hcut h)
  have hrows : C.rows j n (fun u ↦ cut ≤ u.1 ∧ u.1 < u.2 ∧ ¬ R u) =
      (small S Prod.swap k).filter (fun z ↦ cut ≤ j z.1) := by
    ext z
    simp only [small, S, k, mem_filter, C.mem_rows, rowIndex, Prod.fst_swap]
    tauto
  change ∑ z ∈ S, w z = 2 * ∑ z ∈ C.rows j n _, w z
  rw [split_ordered S Prod.swap k hs (fun z _ ↦ z.swap_swap) w hw, hloops, add_zero, hrows, sum_filter]
  apply congrArg (fun x : ℝ ↦ 2 * x)
  apply sum_congr rfl
  intro z _
  by_cases h : cut ≤ j z.1
  · rw [if_pos h]
  · rw [if_neg h]
    exact if_neg (fun hA ↦ h (C.cut_le_of_active_left j hcut hA))

open scoped Classical in
/-- Exact decomposition for an arbitrary covering list. Only nonempty raw rows
in the indicated order need be covered, and only the smaller stage needs to be
tested against `cut`. -/
theorem farHits_eq_two_sum_activeRawRow_filter (hj : C.ValidIndex j) (hR : ∀ i l, R (i,l) ↔ R (l,i))
    {cut : ℕ} (href : ∀ i, cut ≤ i → R (i,i)) (A : Finset Key) (hcut : ∀ a ∈ A, cut ≤ a.stage)
    (T : Finset (ℕ × ℕ))
    (hcover : ∀ i l, cut ≤ i → i < l → ¬ R (i,l) → (C.rawPairs i l n).Nonempty → (i,l) ∈ T) :
    C.farHits j R n A = 2 * ∑ u ∈ T.filter (fun u ↦ cut ≤ u.1 ∧ u.1 < u.2 ∧ ¬ R u),
      ((C.activeRawRow u.1 u.2 n A).card : ℝ) := by
  classical
  let P (u : ℕ × ℕ) := cut ≤ u.1 ∧ u.1 < u.2 ∧ ¬ R u
  have hT : ∀ z ∈ C.rows j n P, rowIndex j z ∈ T.filter P := by
    intro z hz
    have hp : P (rowIndex j z) := ((C.mem_rows ..).mp hz).2.2.2
    exact mem_filter.mpr ⟨hcover _ _ hp.1 hp.2.1 hp.2.2 ⟨z, C.raw_of_rows j P n hz⟩, hp⟩
  rw [C.farHits_eq_increasing j R n hR href A hcut]
  apply congrArg (fun x : ℝ ↦ 2 * x)
  rw [C.sum_rows j hj n (T.filter P) (fun u hu ↦ (mem_filter.mp hu).2) hT]
  exact sum_congr rfl fun _ _ ↦ C.sum_hit_rawPairs j hj _ _ n A

/-- Bounding by *all* rows in `T`: over-covering (even with near, reversed, or
early rows) needs no extra hypothesis. -/
theorem farHits_le_two_sum_activeRawRow (hj : C.ValidIndex j) (hR : ∀ i l, R (i,l) ↔ R (l,i))
    {cut : ℕ} (href : ∀ i, cut ≤ i → R (i,i)) (A : Finset Key) (hcut : ∀ a ∈ A, cut ≤ a.stage)
    (T : Finset (ℕ × ℕ))
    (hcover : ∀ i l, cut ≤ i → i < l → ¬ R (i,l) → (C.rawPairs i l n).Nonempty → (i,l) ∈ T) :
    C.farHits j R n A ≤ 2 * ∑ u ∈ T, ((C.activeRawRow u.1 u.2 n A).card : ℝ) := by
  classical
  rw [C.farHits_eq_two_sum_activeRawRow_filter j R n hj hR href A hcut T hcover]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ Nat.cast_nonneg _)) (by norm_num)

end Erdos66.Stream.Configuration
