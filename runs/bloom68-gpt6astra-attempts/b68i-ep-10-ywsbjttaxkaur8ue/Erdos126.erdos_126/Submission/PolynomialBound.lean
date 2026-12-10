import Submission.CliqueEstimates

/-!
# A uniform polynomial bound for prime-supported sum cliques

After gcd normalization, split according to the logarithmic maximum. Low
height is covered by ordinary dyadic intervals. At high height, height
compression and zero-valuation witnesses cover all but at most `2s` vertices
by `s²` score tails. The energy tail bound controls each such tail.
-/

namespace Erdos126Polynomial

open Erdos126Arithmetic Erdos126Kernel

/-- The low-height case, retaining an explicit degree-five bound. -/
theorem card_le_low_height (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S)
    (N : ℕ+) (hmax : ∀ a ∈ A, (a : ℕ) ≤ (N : ℕ))
    (hheight : Real.log (N : ℝ) ≤ 2 * (S.card : ℝ) ^ 2 * Real.log 2) :
    A.card ≤ (2 * S.card ^ 2 + 1) * (1 + S.card * (2 * S.card ^ 2 + 2)) := by
  classical
  let M : ℕ := 2 * S.card ^ 2
  have hlog : ∀ a ∈ A, Nat.log 2 (a : ℕ) ≤ M := by
    intro a ha
    have hp : (2 : ℝ) ^ Nat.log 2 (a : ℕ) ≤ (a : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 a.ne_zero
    have hlogpow := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 (a : ℕ)) hp
    rw [Real.log_pow] at hlogpow
    have ha0 : 0 < (a : ℝ) := by exact_mod_cast a.pos
    have hlogN : Real.log (a : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log ha0 (by exact_mod_cast hmax a ha)
    have hmul : (Nat.log 2 (a : ℕ) : ℝ) * Real.log 2 ≤ (M : ℝ) * Real.log 2 := by
      dsimp [M]
      push_cast
      linarith
    exact_mod_cast (mul_le_mul_iff_left₀ log_two_pos).mp hmul
  have hfiber : ∀ k ∈ Finset.range (M + 1),
      (A.filter (fun a : ℕ+ => Nat.log 2 (a : ℕ) = k)).card ≤ 1 + S.card * (M + 2) := by
    intro k hk
    have hkM : k ≤ M := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    have hbin := card_le_dyadic (A.filter (fun a : ℕ+ => Nat.log 2 (a : ℕ) = k)) S hS
      (hsupport.mono (Finset.filter_subset _ _)) k
      (by
        intro a ha
        rw [← (Finset.mem_filter.mp ha).2]
        exact Nat.pow_log_le_self 2 a.ne_zero)
      (by
        intro a ha
        rw [← (Finset.mem_filter.mp ha).2]
        exact Nat.lt_pow_succ_log_self (by decide) (a : ℕ))
    exact hbin.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left S.card (Nat.add_le_add_right hkM 2)) 1)
  have hcard := Finset.card_le_mul_card_image_of_maps_to
    (f := fun a : ℕ+ => Nat.log 2 (a : ℕ)) (s := A) (t := Finset.range (M + 1))
    (fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlog a ha)))
    (1 + S.card * (M + 2)) hfiber
  simpa only [Finset.card_range, M, mul_comm] using hcard

/-- The high-height case. Repeated witnesses and overlapping tails are allowed. -/
theorem card_le_high_height (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S) (hs : 2 ≤ S.card)
    (N : ℕ+) (hN : N ∈ A) (hN1 : 1 < (N : ℕ))
    (hmax : ∀ a ∈ A, (a : ℕ) ≤ (N : ℕ))
    (hwitness : ∀ p ∈ S, ∃ b ∈ A, padicValNat p (b : ℕ) = 0)
    (hheight : 2 * (S.card : ℝ) ^ 2 * Real.log 2 < Real.log (N : ℝ)) :
    A.card ≤ 2 * S.card + S.card ^ 2 * (1 + 2 * S.card ^ 4 + S.card ^ 2) := by
  classical
  let H : ℝ := Real.log (N : ℝ)
  let d : ℝ := Real.log 2
  let t : ℝ := H / (2 * (S.card : ℝ) ^ 3)
  let C : ℕ := 1 + 2 * S.card ^ 4 + S.card ^ 2
  have hspos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hdpos : 0 < d := log_two_pos
  change 2 * (S.card : ℝ) ^ 2 * d < H at hheight
  have hHpos : 0 < H := (by positivity : 0 ≤ 2 * (S.card : ℝ) ^ 2 * d).trans_lt hheight
  have ht : 0 < t := div_pos hHpos (by positivity)
  have hH : 2 * (S.card : ℝ) ^ 3 * t = H := by
    dsimp [t]
    field_simp
  have hdt : d ≤ (S.card : ℝ) * t := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * (S.card : ℝ) ^ 2)).mp
    nlinarith only [hheight, hH]
  have hCt : t + (S.card : ℝ) * (H + d) ≤ (C : ℝ) * t := by
    have hmul := mul_le_mul_of_nonneg_left hdt hspos.le
    have hmain : (S.card : ℝ) * H = 2 * (S.card : ℝ) ^ 4 * t := by
      rw [← hH]
      ring
    dsimp [C]
    push_cast
    nlinarith only [hmul, hmain]
  have hw : ∀ p : S, ∃ b ∈ A, padicValNat (p : ℕ) (b : ℕ) = 0 :=
    fun p => hwitness p p.property
  choose j hj hjzero using hw
  let E : Finset ℕ+ := A.filter (fun a => (S.card : ℝ) * Real.log (a : ℝ) ≤ H)
  let J : Finset ℕ+ := Finset.univ.image j
  let F : S × S → Finset ℕ+ := fun pq =>
    A.filter (fun a => t ≤ (kernel (pq.2 : ℕ)).op a (j pq.1))
  let Q : Finset ℕ+ := Finset.univ.biUnion F
  have hE : E.card ≤ S.card := card_filter_log_le A S hsupport hs N hN hN1
  have hJ : J.card ≤ S.card := by
    simpa only [J, Finset.card_univ, Fintype.card_coe] using
      (Finset.card_image_le (s := Finset.univ) (f := j))
  have hF : ∀ pq : S × S, (F pq).card ≤ C := by
    intro pq
    have htail := tail_bound (F pq) S kernel (pq.2 : ℕ) pq.2.property (j pq.1)
      (by positivity : 0 ≤ H + d) ht
      (by
        intro a ha b hb hab
        exact sumOp_le_max A S hS hsupport N hmax
          (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
      (by
        intro a ha b hb hab
        exact (residual_gap_pos A S hS hsupport
          (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab).le)
      (by
        intro a ha
        exact (Finset.mem_filter.mp ha).2)
    exact_mod_cast (mul_le_mul_iff_left₀ ht).mp (htail.trans hCt)
  have hQ : Q.card ≤ S.card ^ 2 * C := by
    have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (S × S)) F C
      (fun pq _ => hF pq)
    simpa only [Q, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, pow_two] using h
  have hcover : A ⊆ (E ∪ J) ∪ Q := by
    intro a ha
    by_cases haE : a ∈ E
    · exact Finset.mem_union_left Q (Finset.mem_union_left J haE)
    by_cases haJ : a ∈ J
    · exact Finset.mem_union_left Q (Finset.mem_union_right E haJ)
    have haj : ∀ p : S, a ≠ j p := by
      intro p heq
      apply haJ
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq.symm⟩
    have hlarge : H < (S.card : ℝ) * Real.log (a : ℝ) := by
      apply lt_of_not_ge
      intro hh
      exact haE (Finset.mem_filter.mpr ⟨ha, hh⟩)
    have htotal := witness_score_ge A S hS hsupport (by omega) j hj hjzero ha haj
    have hscore : (S.card : ℝ) ^ 2 * t < Real.log (a : ℝ) - (S.card : ℝ) * d := by
      apply (mul_lt_mul_iff_left₀ hspos).mp
      nlinarith only [hheight, hH, hlarge]
    have hex : ∃ p : S, ∃ q : S, t ≤ (kernel (q : ℕ)).op a (j p) := by
      by_contra h
      push Not at h
      have hle : (∑ p : S, sumOp S kernel a (j p)) ≤ (S.card : ℝ) ^ 2 * t := by
        calc
          (∑ p : S, sumOp S kernel a (j p)) ≤ ∑ _p : S, ∑ _q ∈ S, t := by
            apply Finset.sum_le_sum
            intro p _
            apply Finset.sum_le_sum
            intro q hq
            exact (h p ⟨q, hq⟩).le
          _ = _ := by simp; ring
      change Real.log (a : ℝ) - (S.card : ℝ) * d ≤ _ at htotal
      linarith
    obtain ⟨p, q, hpq⟩ := hex
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, hpq⟩⟩
  have hc := Finset.card_le_card hcover
  have hu₁ := Finset.card_union_le E J
  have hu₂ := Finset.card_union_le (E ∪ J) Q
  change A.card ≤ 2 * S.card + S.card ^ 2 * C
  omega

lemma low_height_le_polynomial (s : ℕ) :
    (2 * s ^ 2 + 1) * (1 + s * (2 * s ^ 2 + 2)) ≤ 100 * (s + 1) ^ 8 := by
  ring_nf
  omega

lemma high_height_le_polynomial (s : ℕ) :
    2 * s + s ^ 2 * (1 + 2 * s ^ 4 + s ^ 2) ≤ 100 * (s + 1) ^ 8 := by
  ring_nf
  omega

lemma two_le_polynomial (s : ℕ) : 2 ≤ 100 * (s + 1) ^ 8 := by
  have h := Nat.one_le_pow 8 (s + 1) (by omega)
  omega

/-- A uniform fixed polynomial bound for positive prime-supported sum cliques. -/
theorem card_le_polynomial (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S) :
    A.card ≤ 100 * (S.card + 1) ^ 8 := by
  by_cases hsmall : A.card ≤ 1
  · exact (hsmall.trans (by omega : 1 ≤ 2)).trans (two_le_polynomial S.card)
  by_cases hs : S.card < 2
  · have hcard := card_le_two_pow A S hsupport
    have hp : 2 ^ S.card ≤ 2 := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card ≤ 1 by omega)
    exact (hcard.trans hp).trans (two_le_polynomial S.card)
  have hs2 : 2 ≤ S.card := by omega
  obtain ⟨B, hcard, hsupp, hwitness⟩ := exists_normalized A S hS (by omega) hsupport
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨N, hN, hmax⟩ := B.exists_max_image (fun a => (a : ℕ)) hB
  have hN1 : 1 < (N : ℕ) := by
    by_contra h
    have hle : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      apply PNat.coe_injective
      have haN := hmax a ha
      have hbN := hmax b hb
      have ha0 := a.pos
      have hb0 := b.pos
      omega
    omega
  rw [← hcard]
  by_cases hheight : Real.log (N : ℝ) ≤ 2 * (S.card : ℝ) ^ 2 * Real.log 2
  · exact (card_le_low_height B S hS hsupp N hmax hheight).trans
      (low_height_le_polynomial S.card)
  · exact (card_le_high_height B S hS hsupp hs2 N hN hN1 hmax hwitness
      (lt_of_not_ge hheight)).trans (high_height_le_polynomial S.card)

end Erdos126Polynomial
