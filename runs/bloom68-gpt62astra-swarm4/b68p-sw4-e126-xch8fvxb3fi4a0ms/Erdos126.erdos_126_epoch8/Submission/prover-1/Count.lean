import Submission.Fiber

/-! # A polynomial bound for the cardinality of an integer set from its sum primes -/
namespace E126
open Finset

private noncomputable def weight (a b p : ℕ) : ℝ :=
  ((rsum a b).factorization p : ℝ) * Real.log p - if p = 2 then Real.log 2 else 0

/-- One prime witnesses a definite fraction of a large pair height (even with the loss
of the first level at 2). -/
private lemma large_weight (S : Finset ℕ) {a b : ℕ} {H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hs : (rsum a b).primeFactors ⊆ S)
    (hbig : H ≤ 2 * ht a b) : ∃ q ∈ S, H ≤ 8 * (S.card : ℝ) * weight a b q := by
  classical
  have hthree := three_le_rsum ha hb hab
  have hsum : ∑ p ∈ S, ((rsum a b).factorization p : ℝ) * Real.log p = ht a b :=
    log_fact_sum S (by omega) hs
  have hpos : 0 < ht a b := Real.log_pos (by exact_mod_cast (show 1 < rsum a b by omega))
  have hsne := Finset.nonempty_of_sum_ne_zero (hsum.trans_ne hpos.ne')
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image S (weight a b) hsne
  have hmax' : ∑ p ∈ S, weight a b p ≤ (S.card : ℝ) * weight a b q := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul S _ _ hmax
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2sum : (∑ p ∈ S, if p = 2 then Real.log 2 else 0) ≤ Real.log 2 := by
    by_cases h : 2 ∈ S <;> simp [h, h2]
  have hgap := log_two_le_frac_ht ha hb hab
  simp only [weight, sum_sub_distrib, hsum] at hmax'
  refine ⟨q,hq,?_⟩
  dsimp only [weight]
  linarith

/-- For positive, distinct entries, the number of vertices is at most `16 s³+2` where
`s` is the number of available primes. -/
theorem card_bound_pos (A S : Finset ℕ) (hA : ∀ x ∈ A, 0 < x)
    (hPrime : ∀ p ∈ S, p.Prime)
    (hS : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (rsum x y).primeFactors ⊆ S) :
    A.card ≤ 16 * S.card ^ 3 + 2 := by
  classical
  by_cases hc : A.card ≤ 1
  · omega
  obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp (lt_of_not_ge hc)
  have hne : A.offDiag.Nonempty := ⟨(d,e), Finset.mem_offDiag.mpr ⟨hd,he,hde⟩⟩
  obtain ⟨⟨u,v⟩, huv, hmax⟩ := Finset.exists_max_image A.offDiag (fun z => ht z.1 z.2) hne
  obtain ⟨hu, hv, huv'⟩ := Finset.mem_offDiag.mp huv
  let H := ht u v
  have hH : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ht x y ≤ H :=
    fun x hx y hy hxy => hmax (x,y) (Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩)
  have hpos : 0 < H := by
    have h := three_le_rsum (hA u hu) (hA v hv) huv'
    exact Real.log_pos (by exact_mod_cast (show 1 < rsum u v by omega))
  let B (a q : ℕ) := A.filter fun b => a ≠ b ∧ H ≤ 8 * (S.card : ℝ) * weight a b q
  have bound (a : ℕ) (ha : a ∈ A) (q : ℕ) (hq : q ∈ S) : (B a q).card ≤ 8 * S.card ^ 2 := by
    by_cases hn : (B a q).Nonempty
    · obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (B a q) (fun b => (rsum a b).factorization q) hn
      have hB {y : ℕ} (hy : y ∈ B a q) : y ∈ A ∧ a ≠ y ∧ H ≤ 8 * (S.card : ℝ) * weight a y q :=
        Finset.mem_filter.mp hy
      have he : ((B a q).card : ℝ) * weight a b q ≤ (S.card : ℝ) * H :=
        fiber_bound A S (B a q) hA hPrime hS hH ha hq (fun _ hy => (hB hy).1) hn
          (fun _ hy => (hB hy).2.1) hmin
      have hbw := (hB hb).2.2
      have h8 : ((B a q).card : ℝ) * H ≤ (8 * (S.card : ℝ)^2) * H := calc
        _ ≤ ((B a q).card : ℝ) * (8 * (S.card : ℝ) * weight a b q) := by gcongr
        _ = (8 * (S.card : ℝ)) * (((B a q).card : ℝ) * weight a b q) := by ring
        _ ≤ (8 * (S.card : ℝ)) * ((S.card : ℝ) * H) := by gcongr
        _ = _ := by ring
      exact_mod_cast (le_of_mul_le_mul_right h8 hpos)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let near (a : ℕ) := S.biUnion (B a)
  have hnear {a : ℕ} (ha : a ∈ A) : (near a).card ≤ S.card * (8 * S.card ^ 2) :=
    Finset.card_biUnion_le_card_mul S (B a) _ (bound a ha)
  have hcover : A ⊆ ({u,v} : Finset ℕ) ∪ (near u ∪ near v) := by
    intro b hb
    by_cases hbu : b = u
    · simp [hbu]
    by_cases hbv : b = v
    · simp [hbv]
    refine Finset.mem_union.mpr (.inr ?_)
    have htri : H ≤ ht u b + ht v b := by
      exact ht_tri (hA u hu) (hA v hv) (hA b hb)
    have hor : H ≤ 2 * ht u b ∨ H ≤ 2 * ht v b := by
      rcases le_total (ht u b) (ht v b) with hi | hi
      · right; linarith
      · left; linarith
    have mem {x : ℕ} (hx : x ∈ A) (hne : b ≠ x) (hh : H ≤ 2 * ht x b) : b ∈ near x := by
      obtain ⟨q,hq,hweight⟩ := large_weight S (hA _ hx) (hA _ hb) hne.symm (hS _ hx _ hb hne.symm) hh
      exact Finset.mem_biUnion.mpr ⟨q,hq, Finset.mem_filter.mpr ⟨hb, hne.symm, hweight⟩⟩
    exact Finset.mem_union.mpr (hor.imp (mem hu hbu) (mem hv hbv))
  calc
    A.card ≤ (({u,v} : Finset ℕ) ∪ (near u ∪ near v)).card := Finset.card_le_card hcover
    _ ≤ ({u,v} : Finset ℕ).card + (near u ∪ near v).card := Finset.card_union_le ..
    _ ≤ 2 + ((near u).card + (near v).card) := by gcongr; simp [huv']; exact Finset.card_union_le ..
    _ ≤ 2 + (S.card * (8 * S.card ^ 2) + S.card * (8 * S.card ^ 2)) := by gcongr <;> apply hnear <;> assumption
    _ = _ := by ring

/-- Include zero by setting it aside: all off-diagonal sums in the original set are positive. -/
theorem card_bound (A : Finset ℕ) :
    A.card ≤ 16 * (∏ z ∈ A.offDiag, (z.1+z.2)).primeFactors.card ^ 3 + 3 := by
  let N := ∏ z ∈ A.offDiag, (z.1+z.2)
  have hN : 0 < N := Finset.prod_pos fun z hz => by have := (Finset.mem_offDiag.mp hz).2.2; omega
  have hA {x : ℕ} (hx : x ∈ A.erase 0) := Finset.mem_erase.mp hx
  have h := card_bound_pos (A.erase 0) N.primeFactors (fun x hx => Nat.pos_of_ne_zero (hA hx).1)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (by
      intro x hx y hy hxy
      apply Nat.primeFactors_mono _ hN.ne'
      have hd := Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
      exact hd.trans (Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) (a := (x,y))
        (Finset.mem_offDiag.mpr ⟨(hA hx).2,(hA hy).2,hxy⟩)))
  have hc : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ A
    · rw [Finset.card_erase_add_one h0]
    · simp [Finset.erase_eq_of_notMem h0]
  change A.card ≤ 16 * N.primeFactors.card ^ 3 + 3
  omega

end E126
