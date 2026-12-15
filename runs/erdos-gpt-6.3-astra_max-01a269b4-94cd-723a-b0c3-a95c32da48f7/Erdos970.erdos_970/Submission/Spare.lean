import Submission.Global
import Submission.SelBound
import Submission.ExtraCol
import Submission.ExtraMid
import Submission.ExtraLarge

/-!
# A surviving integer

If the given primes cover the whole interval, those at least as large as
`rootCut X` cover what is left of the initial sieve. We use a plain union
bound, with the two costs controlled by the size and the number of the primes
respectively. This argument uses the same residue `a` even at the auxiliary
primes of the initial sieve, which need not be among the prescribed primes.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Filter Finset

private lemma union_bound {X : ℝ} {a : ℤ} {z : ℕ} {Q : Finset ℕ}
    (h : ∀ n ∈ seg X, clean a z n → ∃ p ∈ Q, (p : ℤ) ∣ (n:ℤ) - a) :
    col X a 1 z ≤ ∑ p ∈ Q, col X a p z := by
  let A (d : ℕ) := (seg X).filter fun n : ℕ ↦ (d:ℤ) ∣ (n:ℤ) - a ∧ clean a z n
  have hsub : A 1 ⊆ Q.biUnion A := by
    intro n hn
    obtain ⟨hn, _, hc⟩ := mem_filter.mp hn
    obtain ⟨p, hp, hd⟩ := h n hn hc
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hn, hd, hc⟩⟩
  have hle : (A 1).card ≤ ∑ p ∈ Q, (A p).card := (card_le_card hsub).trans card_biUnion_le
  change ((A 1).card:ℝ) ≤ ∑ p ∈ Q, ((A p).card:ℝ)
  exact_mod_cast hle

/-- At most `√X` prescribed primes cannot cover all the integers up to `X`,
uniformly in the translation. -/
theorem spare : Spare := by
  obtain ⟨C, hC, hmid⟩ := medium_cost (medium_column sel_bound)
  filter_upwards [survivor (C+3) (by linarith), hmid, large_cost,
    eventually_ge_atTop 4, tendsto_log_atTop.eventually (eventually_gt_atTop 1)]
      with X hs hm hl hx hlog
  have hx0 : 0 < X := by linarith only [hx]
  have hz : √X / 2 < (rootCut X : ℝ) := by
    have h2 : 2 ≤ √X := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
    unfold rootCut
    linarith only [h2, Nat.lt_floor_add_one (√X)]
  intro a P hP hp
  by_contra! hcov
  let Q := P.filter fun p : ℕ ↦ edge X < p
  have hd : Disjoint (medium X) Q := by
    refine disjoint_left.mpr fun p hm' hq ↦ ?_
    exact (mem_filter.mp hq).2.not_ge (mem_pr.mp (mem_filter.mp hm').1).2.2
  have hu : col X a 1 (rootCut X) ≤
      ∑ p ∈ medium X ∪ Q, col X a p (rootCut X) := by
    apply union_bound
    intro n hn hc
    obtain ⟨p, hmem, hdiv⟩ := hcov n hn
    refine ⟨p, mem_union.mpr ?_, hdiv⟩
    rcases lt_or_ge (edge X) (p:ℝ) with he | he
    · exact Or.inr (mem_filter.mpr ⟨hmem, he⟩)
    · have hzp : rootCut X ≤ p := le_of_not_gt fun hlt ↦
        hc p (Nat.mem_primesBelow.mpr ⟨hlt, hP p hmem⟩) hdiv
      exact Or.inl (mem_filter.mpr ⟨mem_pr.mpr ⟨hP p hmem, hz.trans_le (Nat.cast_le.mpr hzp),
        he⟩, hzp⟩)
  rw [sum_union hd] at hu
  have hq : (Q.card : ℝ) ≤ √X := (Nat.cast_le.mpr (card_filter_le P _)).trans hp
  have h := (hs a).trans (hu.trans (add_le_add (hm a) (hl a Q hq fun _ h ↦ (mem_filter.mp h).2)))
  have he := log_pos hlog
  have hl0 : 0 < log X := by linarith only [hlog]
  have hpos : 0 < X * log (log X) / (log X)^2 := by positivity
  simp only [div_eq_mul_inv] at h hpos
  linarith only [h, hpos]

end E970
