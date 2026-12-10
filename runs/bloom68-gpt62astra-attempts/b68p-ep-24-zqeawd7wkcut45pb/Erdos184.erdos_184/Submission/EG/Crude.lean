import Submission.EG.Sparse

/-! # A universal edge-cycle partition bound

A longest path gives a low-degree vertex whenever all simple cycles are short.
Deleting these vertices bounds the number of edges at each dyadic cycle cutoff.
-/

namespace EG
namespace Crude

private theorem card_le_square {S : VSet} {E : Edges} (hg : On S E) :
    E.card ≤ S.card * S.card := by
  have hsub : E ⊆ Finset.image₂ Sym2.mk S S := by
    intro e
    induction e using Sym2.inductionOn with | hf x y =>
      intro he; exact Finset.mem_image₂_of_mem (hg he).1 (hg he).2.1
  exact (Finset.card_le_card hsub).trans (Finset.card_image₂_le ..)

/-- An endpoint of a longest simple path has at most `q` neighbors: none can
extend the path, and a chord past the first `q` ancestors closes a long cycle. -/
theorem exists_degree_le {S : VSet} {E : Edges} {q : ℕ} (hg : On S E)
    (hc : ShortCycles E q) (hq : 2 ≤ q) (hs : S.Nonempty) :
    ∃ x ∈ S, (nbr E x S).card ≤ q := by
  classical
  let P (k : ℕ) := ∃ (x : ℕ) (A : List ℕ), (x :: A).length = k ∧
    (x :: A).toFinset ⊆ S ∧ (x :: A).Nodup ∧ Sparse.Linked E (x :: A)
  have bounded {k} (hk : P k) : k ≤ S.card := by
    obtain ⟨x, A, rfl, hsub, hn, _⟩ := hk
    rw [← List.toFinset_card_of_nodup hn]
    exact Finset.card_le_card hsub
  obtain ⟨v, hv⟩ := hs
  have h₁ : P 1 := ⟨v, [], rfl, by simpa using hv, by simp, List.isChain_singleton _⟩
  obtain ⟨x, A, hlen, hsub, hn, hl⟩ := Nat.findGreatest_spec (bounded h₁) h₁
  have neighbors : nbr E x S ⊆ (A.take q).toFinset := by
    intro y hy
    obtain ⟨hys, he⟩ := Finset.mem_filter.mp hy
    have hm : y ∈ x :: A := by
      by_contra hnot
      have hnext : P ((x :: A).length + 1) := ⟨y, x :: A, rfl,
        by rw [List.toFinset_cons]; exact Finset.insert_subset hys hsub,
        List.nodup_cons.mpr ⟨hnot, hn⟩,
        List.isChain_cons_cons.mpr ⟨Sym2.eq_swap (a := x) (b := y) ▸ he, hl⟩⟩
      have hle := Nat.le_findGreatest (bounded hnext) hnext
      rw [hlen] at hle
      exact Nat.not_succ_le_self _ hle
    have hyA := (List.mem_cons.mp hm).resolve_left (hg he).2.2.symm
    exact List.mem_toFinset.mpr (Sparse.stack_chord hc hq hn hl hyA he)
  refine ⟨x, hsub (by simp), (Finset.card_le_card neighbors).trans ?_⟩
  exact (List.toFinset_card_le (l := A.take q)).trans (by simp)

/-- Vertex deletion in a graph of circumference at most `q`: charge every
incident edge to the deleted vertex and keep the same cycle cutoff. -/
theorem card_le_of_shortCycles {S : VSet} {E : Edges} {q : ℕ} (hg : On S E)
    (hc : ShortCycles E q) (hq : 2 ≤ q) : E.card ≤ S.card * q := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa using card_le_square hg
  obtain ⟨x, hx, hdeg⟩ := exists_degree_le hg hc hq hs
  let D := (nbr E x S).image (Sym2.mk x)
  have incident {y} (he : s(x,y) ∈ E) : s(x,y) ∈ D :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(hg he).2.1, he⟩)
  have hd : D ⊆ E := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hy).2
  have hg' : On (S.erase x) (E \ D) := by
    intro a b hab
    obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp hab
    obtain ⟨ha, hb, hne⟩ := hg he
    refine ⟨Finset.mem_erase.mpr ⟨?_, ha⟩, Finset.mem_erase.mpr ⟨?_, hb⟩, hne⟩
    · rintro rfl; exact hnot (incident he)
    · rintro rfl
      rw [Sym2.eq_swap (a := a) (b := b)] at he hnot
      exact hnot (incident he)
  have ih := card_le_of_shortCycles hg' (hc.mono Finset.sdiff_subset) hq
  calc E.card = (E \ D).card + D.card := (Finset.card_sdiff_add_card_eq_card hd).symm
       _ ≤ (S.erase x).card * q + q := Nat.add_le_add ih (Finset.card_image_le.trans hdeg)
       _ = S.card * q := by rw [← Finset.card_erase_add_one hx, Nat.add_mul, Nat.one_mul]
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

private theorem weaken {E : Edges} {a b : ℝ} (h : Cover E a) (hab : a ≤ b) : Cover E b := by
  obtain ⟨D, ha, he, hd⟩ := h
  exact ⟨D, ha, he, hd.trans hab⟩

private theorem singletons {S : VSet} {E : Edges} (hg : On S E) : Cover E (E.card : ℝ) := by
  let piece (e : Edge) : Edges := {e}
  refine ⟨E.val.map piece, ?_, ?_, by simp⟩
  · intro P hP
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hP
    induction e using Sym2.inductionOn with | hf x y => exact Or.inl ⟨x, y, (hg he).2.2, rfl⟩
  · simp only [Multiset.bind_map, piece, Finset.singleton_val]
    simpa using Multiset.bind_singleton E.val id

/-- At density at most `2^(k+1)`, `k` rounds of peeling cost at most `2*|S|`
each; the remaining at most `2*|S|` edges can be paid for individually. -/
theorem cover_of_dyadic {S : VSet} {E : Edges} (k : ℕ) (hg : On S E)
    (hcap : E.card ≤ S.card * 2^(k+1)) : Cover E (2 * (S.card : ℝ) * ((k : ℝ) + 1)) := by
  induction k generalizing E with
  | zero =>
    apply weaken (singletons hg)
    simp only [Nat.cast_zero, zero_add, mul_one]
    exact_mod_cast (by simpa [Nat.mul_comm] using hcap : E.card ≤ 2 * S.card)
  | succ k ih =>
    let q : ℕ := 2^(k+1)
    have hq : 2 ≤ q := Nat.le_self_pow (Nat.succ_ne_zero k) 2
    obtain ⟨F, hf, hc, peeled⟩ := Sparse.peel_cycles E q
    have hg' : On S F := fun _ _ he => hg (hf he)
    have rest := ih hg' (card_le_of_shortCycles hg' hc hq)
    have fee : (E \ F).card / (q+1) ≤ 2 * S.card := by
      apply Nat.div_le_of_le_mul
      calc (E \ F).card ≤ E.card := Finset.card_le_card Finset.sdiff_subset
           _ ≤ S.card * (q * 2) := by simpa only [pow_succ (2 : ℕ) (k+1), q] using hcap
           _ = q * (2 * S.card) := by ac_rfl
           _ ≤ (q+1) * (2 * S.card) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have paid : Cover (E \ F) (2 * (S.card : ℝ)) := weaken peeled (by exact_mod_cast fee)
    have ledger : (E \ F).val + Sparse.edgeSum [(S, F)] = E.val := by
      simpa [Sparse.edgeSum] using tsub_add_cancel_of_le (Finset.val_le_iff.mpr hf)
    apply weaken (Sparse.combine ledger paid (.cons rest .nil))
    simp only [List.sum_cons, List.sum_nil, add_zero, Nat.cast_succ]
    linarith

end Crude

/-- Every raw graph has an exact partition into at most `2 n log₂(2 n)` cycles
and single edges, where `n` counts even the isolated vertices of the support. -/
theorem crude_cover_log {S : VSet} {E : Edges} (hg : On S E) :
    Cover E (2 * (S.card : ℝ) * Real.logb 2 (2 * S.card)) := by
  have hcap := (Crude.card_le_square hg).trans (Nat.mul_le_mul_left S.card
    (Nat.lt_pow_succ_log_self (b := 2) (by decide) S.card).le)
  apply Crude.weaken (Crude.cover_of_dyadic (Nat.log 2 S.card) hg hcap)
  by_cases hs : S.card = 0
  · simp [hs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc (Nat.log 2 S.card : ℝ) + 1 ≤ Real.logb 2 S.card + 1 :=
         add_le_add (Real.natLog_le_logb S.card 2) le_rfl
       _ = Real.logb 2 (2 * S.card) := by
         rw [Real.logb_mul (by norm_num) (Nat.cast_ne_zero.mpr hs), Real.logb_self_eq_one (by norm_num), add_comm]

/-- Uniform small-support bound, with `c` depending only on `δ`. No lower
bound on the support or on the number of edges is required. -/
theorem crude_cover (δ : ℝ) (hδ : 0 < δ) :
    ∃ c ≥ (0 : ℝ), ∀ (S : VSet) (E : Edges), On S E →
      Cover E (c * (S.card : ℝ) ^ (1 + δ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (2 : ℝ)^δ / (δ * Real.log 2), by positivity, ?_⟩
  intro S E hg
  apply Crude.weaken (crude_cover_log hg)
  calc 2 * (S.card : ℝ) * Real.logb 2 (2 * S.card) ≤
         2 * S.card * ((2 * (S.card : ℝ))^δ / δ / Real.log 2) :=
         mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
           (Real.log_le_rpow_div (by positivity) hδ) hl.le) (by positivity)
       _ = _ := by
         rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _),
           Real.rpow_one_add' (Nat.cast_nonneg _) (by linarith : 1 + δ ≠ 0), div_mul_eq_div_div]
         ring

end EG
