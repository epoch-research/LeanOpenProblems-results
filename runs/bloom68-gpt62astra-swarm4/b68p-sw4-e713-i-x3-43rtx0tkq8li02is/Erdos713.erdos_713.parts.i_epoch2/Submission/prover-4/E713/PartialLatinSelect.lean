import Submission.E713.PartialLatinCounts
import Submission.E713.RowGood

/-! Select rows using their intercalate failures, so a single deletion controls both
individual row holes and the test defect after restriction. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.PartialRows
noncomputable section
open RowRounding
variable {R C S : Type*} [Fintype R] [Fintype C] [Nonempty R]

/-- The mean count here is over all ordered row pairs; there is no deletion or
conditioning on occupied triples in the denominator. -/
theorem mean_bad (L : R → C → Option S) (n : ℝ) :
    av (fun r => av (bad L n r)) = 1 - (plPassCount L : ℝ) / (sz R ^ 2 * n) := by
  have hc : av (fun r => av (fun s => ((plPassCols L r s).card : ℝ))) =
      (plPassCount L : ℝ) / (sz R)^2 := by
    simp only [av, ← sum_div, div_div, pow_two, plPassCount, Nat.cast_sum]
  change av (fun r => av (fun s => 1 - ((plPassCols L r s).card : ℝ) / n)) = _
  simp only [av_sub, av_const, av_div, hc, div_div]

variable [Fintype S] [Nonempty C]

theorem alphabet_nonempty (C S : Type*) [Fintype C] [Fintype S] [Nonempty C] :
    Nonempty (PLAlphabet C S) :=
  Fin.pos_iff_nonempty.mp (lt_of_lt_of_le Fintype.card_pos (le_max_left _ _))

/-- A square mean-defect bound `t²` on the padded alphabet costs `O(t)` in the five
permutation-row conditions. The proof explicitly retains rows of mean defect at most `t`. -/
theorem complete_of_mean (L : R → C → Option S) (hL : PLatin L) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1/10)
    (hl : (1-t)*sz (PLAlphabet C S) ≤ sz R) (hu : sz R ≤ (1+t)*sz (PLAlphabet C S))
    (hm : av (fun r => av (bad L (sz (PLAlphabet C S)) r)) ≤ t*t) :
    Nonempty (PLCompletion L (4*t)) := by
  let X := PLAlphabet C S
  let : Nonempty X := alphabet_nonempty C S
  have hx : 0 < sz X := sz_pos X
  let e : C ↪ X := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb (le_max_left _ _))
  let f : S ↪ X := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb (le_max_right _ _))
  obtain ⟨p, hp⟩ := extend_rows L hL e f
  let B := bad L (sz X)
  have hn (r s : R) : 0 ≤ B r s := by
    apply sub_nonneg.mpr ((div_le_one hx).mpr ?_)
    exact_mod_cast (card_le_univ _).trans (Fintype.card_le_of_embedding e)
  let T := univ.filter (fun r : R => av (B r) ≤ t)
  have hmany : (1-t)*sz R ≤ sz T := by
    simpa only [sz, Fintype.card_coe] using many_below ht (fun r => av_nonneg (hn r)) hm
  have ht₁ : 0 < 1-t := by linarith only [ht']
  have hTpos : 0 < sz T := (mul_pos ht₁ (sz_pos R)).trans_le hmany
  have neT : T.Nonempty := card_pos.mp (by exact_mod_cast (show 0 < (T.card : ℝ) by
    simpa only [sz, Fintype.card_coe] using hTpos))
  have hgood (r : T) : av (B r.val) ≤ t := (mem_filter.mp r.property).2
  have hfilled (r : T) : (1-t)*sz X ≤ (plFilled L r.val).card := by
    have hpt (s : R) : 1 - ((plFilled L r.val).card : ℝ) / sz X ≤ B r.val s := by
      apply sub_le_sub_left (div_le_div_of_nonneg_right _ hx.le)
      exact_mod_cast card_le_card (pass_subset L r.val s)
    have h := av_mono hpt
    rw [av_const] at h
    have hh : 1-t ≤ ((plFilled L r.val).card : ℝ) / sz X := by linarith only [h, hgood r]
    exact (le_div_iff₀ hx).mp hh
  have hlow : (1-2*t)*sz X ≤ sz T := calc
    _ ≤ (1-t)*((1-t)*sz X) := by nlinarith only [mul_nonneg (sq_nonneg t) hx.le]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl ht₁.le).trans hmany
  have hsub : sz T ≤ sz R := by
    simp only [sz, Fintype.card_coe, Nat.cast_le]; exact card_le_univ T
  have hfactor : sz R ≤ 2*sz T := by
    have hh := mul_le_mul_of_nonneg_right (by linarith only [ht'] : (1/2:ℝ) ≤ 1-t) (sz_pos R).le
    linarith only [hh,hmany]
  refine ⟨⟨T,neT,e,f,fun r => p r.val,fun r _ _ h => hp r h,?_,?_,?_,?_,?_,?_⟩⟩
  · intro r
    exact (mul_le_mul_of_nonneg_right (by linarith only [ht]) hx.le).trans (hfilled r)
  · exact (mul_le_mul_of_nonneg_right (by linarith only [ht]) hx.le).trans hlow
  · exact (hsub.trans hu).trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) hx.le)
  · have hcount := sum_le_sum (s := univ) (fun (r : T) _ => hfilled r)
    simp only [sum_const, card_univ, nsmul_eq_mul] at hcount
    calc
      (1-4*t)*sz X^2 ≤ ((1-2*t)*sz X)*((1-t)*sz X) := by
        nlinarith only [mul_nonneg ht.le (sq_nonneg (sz X)), sq_nonneg (t*sz X)]
      _ ≤ sz T * ((1-t)*sz X) := mul_le_mul_of_nonneg_right hlow (mul_nonneg ht₁.le hx.le)
      _ ≤ _ := hcount.trans (coverage_of_genuine L e f p hp hL T)
  · intro r s hrs
    have hne : r.val ≠ s.val := fun h => hrs (Subtype.ext h)
    exact (by linarith only [ht] : 1-4*t ≤ 1-2*t).trans
      (separation_of_filled L e f p hp hL hne (hfilled r) (hfilled s))
  · have hpair (r : T) : ∑ s : T, dh (((p s.val)⁻¹ * p r.val)^2) 1 ≤ t*sz R := calc
      _ ≤ ∑ s : T, B r.val s.val := sum_le_sum fun s _ => quotient_le_bad L e f p hp _ _
      _ = ∑ s ∈ T, B r.val s := T.sum_coe_sort _
      _ ≤ ∑ s : R, B r.val s := sum_le_univ_sum_of_nonneg (hn r.val)
      _ ≤ _ := (div_le_iff₀ (sz_pos R)).mp (hgood r)
    have hcount := sum_le_sum (s := univ) (fun (r : T) _ => hpair r)
    simp only [sum_const, card_univ, nsmul_eq_mul] at hcount
    apply (div_le_iff₀ (sq_pos_of_pos hTpos)).mpr
    calc
      _ ≤ sz T * (t*sz R) := hcount
      _ ≤ sz T * (t*(2*sz T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfactor ht.le) hTpos.le
      _ ≤ (4*t)*sz T^2 := by nlinarith only [mul_nonneg ht.le (sq_nonneg (sz T))]

end
end E713.Latin.PartialRows
