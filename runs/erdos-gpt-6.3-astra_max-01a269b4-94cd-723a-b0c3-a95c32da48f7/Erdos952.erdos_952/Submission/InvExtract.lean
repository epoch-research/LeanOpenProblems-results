import Submission.InvRich

/-! Trimming the empirical distributions and extracting short lists on many primes. -/
noncomputable section
namespace Moat.Inv
open Finset
open scoped BigOperators Pointwise
variable {K j h b d r : ℕ} {z : Path} {I : Finset SP} {S : Finset ℕ}

/-- The larger sieve controls the mean mass removed at the cutoff for `rich`. -/
private lemma avg_heavy (p : Params K j h b d) (hr : r = b+5000*d) (w : Walk K (2^(2^r)) z)
    (hI : Band j I) (hn : E ((j:ℤ)-h-d) ≤ (I.card:ℝ))
    (hs : S ⊆ times (2^r)) (hne : S.Nonempty) (hsize : 2^(j+1) ≤ S.card) :
    (𝔼 i ∈ I, heavy (b+7000*d) (freq S z i)) ≤ E (-100*(d:ℤ)) := by
  have hh := p.hbig
  have hd := p.dh
  have hl : h ≤ 2^r := p.hj.trans (p.jle.trans (pow_le_pow_right₀ (by decide) (by omega)))
  have hsum := larger_walk p.toScale w hI hs hne hsize hl
  rw [avg_le_sum (card_nonempty hn)]
  calc
    _ ≤ ∑ i ∈ I, E (j+1) * coll S z i / E (↑(b+7000*d:ℕ)) := by
      refine sum_le_sum fun i hi ↦ (heavy_sq _ (law_nn S (pos z i))).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hI.hi hi)
        (sum_nonneg fun _ _ ↦ sq_nonneg _)) (E_nonneg _)
    _ ≤ E (j+1) * (8 * (↑(2^r:ℕ):ℝ)) / E (↑(b+7000*d:ℕ)) := by
      rw [← sum_div, ← mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (E_nonneg _)) (E_nonneg _)
    _ ≤ _ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (E_nonneg _))
      rw [E_natCast, show (8:ℝ) = E 3 by norm_num [E], E_mul, E_mul, E_div, E_mul, E_le]
      omega

/-- A bounded function with large average exceeds the threshold on many primes. -/
private lemma many_large (p : Params K j h b d) (hn : E ((j:ℤ)-h-d) ≤ (I.card:ℝ))
    {u : SP → ℝ} (hu : ∀ i, u i ≤ 1) (hm : E (-(d:ℤ)-1) < 𝔼 i ∈ I, u i) :
    E ((j:ℤ)-5*d) ≤ ((I.filter fun i ↦ E (-2*(d:ℤ)) ≤ u i).card:ℝ) := by
  have hh := p.hbig
  have hd := p.dh
  have hle : (𝔼 i ∈ I, u i) ≤
      𝔼 i ∈ I, ((if E (-2*(d:ℤ)) ≤ u i then 1 else 0) + E (-2*(d:ℤ))) := by
    refine expect_le_expect fun i _ ↦ ?_
    split
    · exact (hu i).trans (le_add_of_nonneg_right (E_nonneg _))
    · rename_i h
      rw [zero_add]; exact le_of_not_ge h
  rw [expect_add_distrib, expect_const (card_nonempty hn), avg_ind] at hle
  by_contra hcard
  refine hm.not_ge (hle.trans ?_)
  refine (E_sum_le ?_ le_rfl).trans (order_E (by omega))
  refine (div_le_div₀ (E_nonneg _) (le_of_not_ge hcard) (E_pos _) hn).trans ?_
  rw [E_div, E_le]; omega

theorem extract (p : Params K j h b d) (hr : r = b+5000*d) (w : Walk K (2^(2^r)) z)
    (hI : Band j I) (hn : E ((j:ℤ)-h-d) ≤ (I.card:ℝ))
    (hs : S ⊆ times (2^r)) (hne : S.Nonempty) (hsize : 2^(j+1) ≤ S.card)
    (f : Tests b)
    (hw : E (-(d:ℤ)) < 𝔼 i ∈ I, waste (b-10000*d) (f i) (freq S z i)) :
    ∃ J ⊆ I, E ((j:ℤ)-5*d) ≤ (J.card:ℝ) ∧ ∃ A : (i : SP) → Finset (F i),
      ∀ i ∈ J, Short b j d (A i) ∧ E (-1000000000*(d:ℤ)) ≤ ∑ a ∈ A i, freq S z i a := by
  let c := b+7000*d
  let g (i : SP) := trim c (freq S z i)
  let u (i : SP) := waste (b-10000*d) (f i) (g i)
  have hg (i : SP) : ∀ a, 0 ≤ g i a := trim_nn c (law_nn S (pos z i))
  have hm (i : SP) : ∑ a, g i a ≤ 1 :=
    (sum_le_sum fun a _ ↦ trim_le c (law_nn S (pos z i)) a).trans (law_total hne (pos z i)).le
  have hav : E (-(d:ℤ)-1) < 𝔼 i ∈ I, u i := by
    have hle : (𝔼 i ∈ I, waste (b-10000*d) (f i) (freq S z i)) ≤
        𝔼 i ∈ I, (u i + heavy c (freq S z i)) :=
      expect_le_expect fun i _ ↦ waste_trim _ c (f i) (law_nn S (pos z i))
    rw [expect_add_distrib] at hle
    have hclip := avg_heavy p hr w hI hn hs hne hsize
    have hh := p.hbig
    have hd := p.dh
    by_contra! hsmall
    refine hw.not_ge (hle.trans ?_)
    refine (E_sum_le hsmall (hclip.trans (order_E (by omega)))).trans (order_E (by omega))
  let J := I.filter fun i ↦ E (-2*(d:ℤ)) ≤ u i
  have hu (i : SP) : u i ≤ 1 := waste_le _ (f i) (hg i) (hm i)
  refine ⟨J, filter_subset .., many_large p hn hu hav, ?_⟩
  have lists (i : SP) (hi : i ∈ J) : ∃ A : Finset (F i), Short b j d A ∧
      E (-1000000000*(d:ℤ)) ≤ ∑ a ∈ A, freq S z i a := by
    obtain ⟨hi, hw'⟩ := mem_filter.mp hi
    have hcap (a : F i) : g i a ≤ E ((b:ℤ)+7000*d-j) := by
      rw [← E_div, le_div_iff₀ (E_pos _), mul_comm]
      refine (mul_le_mul_of_nonneg_right (hI.lo hi) (hg i a)).trans ?_
      rw [show (b:ℤ)+7000*d = c by dsimp only [c]; omega]
      unfold g trim
      split
      · rw [mul_zero]; exact E_nonneg _
      · rename_i h; exact le_of_not_gt h
    obtain ⟨A, hA, hmA⟩ := rich p (hI i hi).1 (hI i hi).2 (f i) (g i) (hg i) (hm i) hcap hw'
    exact ⟨A, hA, hmA.trans (sum_le_sum fun a _ ↦ trim_le c (law_nn S (pos z i)) a)⟩
  choose! A hA hmA using lists
  exact ⟨A, fun i hi ↦ ⟨hA i hi, hmA i hi⟩⟩

end Moat.Inv
