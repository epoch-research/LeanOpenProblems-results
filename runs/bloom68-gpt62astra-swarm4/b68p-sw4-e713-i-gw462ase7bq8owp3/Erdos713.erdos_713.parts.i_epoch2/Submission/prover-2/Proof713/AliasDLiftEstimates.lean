import Submission.Proof713.AliasDLiftFinite
import Submission.Proof713.AliasMixCounts

/-! # Quantitative estimates for pruning the split-Fano roots

At density one the same wedge count pays both for exceptional rows and for degree
variance; no prior trimming of the quotient and no maximum-codegree estimate are needed.
The estimates use ordered pairs and the exact normalization in `Seq713`. -/

open Finset SimpleGraph Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasDLift
open Erdos713.Seq
variable {U : Type*} [Fintype U]

abbrev mR (U : Type*) [Fintype U] : ℝ := Fintype.card U

def badCount (G : SimpleGraph U) : ℕ := ∑ p, (rowBad G p).card

def variance (G : SimpleGraph U) : ℝ := ∑ x, (((nbr G x).card : ℝ) - √(mR U))^2

def error (G : SimpleGraph U) : ℝ := (variance G + badCount G) / (mR U)^2

theorem variance_nonneg (G : SimpleGraph U) : 0 ≤ variance G := sum_nonneg fun _ _ => sq_nonneg _
theorem error_nonneg (G : SimpleGraph U) : 0 ≤ error G := by unfold error; positivity [variance_nonneg G]

private theorem sum_deg (G : SimpleGraph U) : (∑ x, (nbr G x).card) = 2*G.edgeFinset.card := by
  simpa only [nbr_card] using G.sum_degrees_eq_twice_card_edges

/-- At a nonordinary off-diagonal entry, pay at most twice the positive excess
(and keep the common-neighbor multiplicity in the wedge sum). Diagonals cost degrees. -/
theorem defect_wedges (G : SimpleGraph U) :
    badCount G + sqdeg G ≤ (Fintype.card U)^2 + 2*G.edgeFinset.card + 2*exc G 1 := by
  have pt (x y : U) : (if cd G x y ≠ 1 then 1 else 0) + cd G x y ≤
      1 + (if y = x then (nbr G x).card else 0) + 2*(if x = y then 0 else cd G x y - 1) := by
    by_cases e : x = y
    · subst y; simp only [cd,common,inter_self,if_true,mul_zero,add_zero]; split <;> omega
    · by_cases h : cd G x y = 1 <;> simp [e,Ne.symm e,h]; omega
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => pt x y
  simpa only [badCount,rowBad,card_filter,ite_not,sum_add_distrib,←mul_sum,AliasLow.cd_total,
    sum_const,card_univ,smul_eq_mul,mul_one,←sq,sum_ite_eq',mem_univ,if_true,sum_deg,exc] using h

private theorem variance_eq (G : SimpleGraph U) : variance G = (sqdeg G : ℝ) -
    2 * √(mR U) * (2*G.edgeFinset.card) + (mR U)^2 := by
  have he : (∑ x, ((nbr G x).card : ℝ)) = 2*G.edgeFinset.card := by exact_mod_cast sum_deg G
  have hsq : (∑ x, ((nbr G x).card : ℝ)^2) = (sqdeg G : ℝ) := by simp [sqdeg]
  calc
    _ = ∑ x, (((nbr G x).card : ℝ)^2 - 2 * √(mR U) * (nbr G x).card + mR U) := by
      apply sum_congr rfl; intro x _; nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (Fintype.card U))]
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,←mul_sum,hsq,he]; simp [sq,mR]

/-- The right hand side tends to zero from just the two stated statistics. -/
theorem error_upper (G : SimpleGraph U) (hm : 0 < mR U) :
    error G ≤ 2 + density G / √(mR U) + 2*((exc G 1 : ℝ)/(mR U)^2) - 2*density G := by
  have h : (badCount G : ℝ) + sqdeg G ≤ (mR U)^2 + 2*G.edgeFinset.card + 2*(exc G 1 : ℝ) := by
    exact_mod_cast defect_wedges G
  have hs := Real.sqrt_pos.mpr hm; have hsq := sq_pos_of_pos hm
  have he : density G / √(mR U) = (2*G.edgeFinset.card : ℝ)/(mR U)^2 := by
    rw [density,div_div,mul_assoc,Real.mul_self_sqrt hm.le,sq]
  have hscale : density G * (mR U)^2 = √(mR U) * (2*G.edgeFinset.card) := by
    rw [show (mR U)^2 = (mR U * √(mR U)) * √(mR U) by rw [mul_assoc, Real.mul_self_sqrt hm.le,sq],
      density,←mul_assoc,div_mul_cancel₀ _ (mul_pos hm hs).ne',mul_comm]
  rw [he,error,div_le_iff₀ hsq,sub_mul,add_mul,add_mul,mul_assoc 2 (density G) _,hscale,
    mul_assoc 2 (_/_) (_^2),div_mul_cancel₀ _ hsq.ne',div_mul_cancel₀ _ hsq.ne',variance_eq]
  linarith only [h]

theorem atyp_count (G : SimpleGraph U) : Fintype.card U * (atyp G).card ≤ 10 * badCount G := by
  calc
    _ = ∑ _ ∈ atyp G, Fintype.card U := by simp [mul_comm]
    _ ≤ ∑ x ∈ atyp G, 10*(rowBad G x).card := by
      apply sum_le_sum; intro x hx; have h := (mem_filter.mp hx).2; change ¬ (rowBad G x).card ≤ _ / 10 at h; omega
    _ ≤ _ := by rw [←mul_sum]; exact Nat.mul_le_mul_left _ (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

theorem atyp_fraction (G : SimpleGraph U) (hm : 0 < mR U) :
    ((atyp G).card : ℝ) / mR U ≤ 10 * error G := by
  have h : mR U * (atyp G).card ≤ 10*(badCount G : ℝ) := by exact_mod_cast atyp_count G
  unfold error
  rw [←mul_div_assoc,div_le_div_iff₀ hm (sq_pos_of_pos hm)]
  nlinarith only [mul_le_mul_of_nonneg_right h hm.le, mul_nonneg (variance_nonneg G) hm.le]

/-- A sublinear uniform degree bound follows from the same error, even if a much
sharper cap was not carried along by the quotient extractor. -/
theorem degree_fraction (G : SimpleGraph U) (hm : 0 < mR U) (x : U) :
    ((nbr G x).card : ℝ) / mR U ≤ 1/√(mR U) + √(error G) := by
  have h : (((nbr G x).card : ℝ) - √(mR U))^2 ≤ variance G :=
    single_le_sum (fun y _ => sq_nonneg (((nbr G y).card : ℝ) - √(mR U))) (mem_univ x)
  have e : ((((nbr G x).card : ℝ) - √(mR U))/mR U)^2 ≤ error G := by
    rw [div_pow]; exact div_le_div_of_nonneg_right (h.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (sq_nonneg _)
  have h' := Real.le_sqrt_of_sq_le e
  have hs : √(mR U) / mR U = 1/√(mR U) := (div_eq_div_iff hm.ne' (Real.sqrt_pos.mpr hm).ne').mpr (by
    rw [Real.mul_self_sqrt hm.le,one_mul])
  rw [sub_div,hs] at h'; linarith only [h']

/-- A removed edge has at least one endpoint in `T`; the incident-edge sets can overlap. -/
theorem isolate_loss_le (G : SimpleGraph U) (T : Finset U) :
    G.edgeFinset.card - (isolate G T).edgeFinset.card ≤ ∑ x ∈ T, (nbr G x).card := by
  have leG : isolate G T ≤ G := fun _ _ h => h.1
  have hs : G.edgeFinset \ (isolate G T).edgeFinset ⊆ T.biUnion (fun x => G.incidenceFinset x) := by
    intro a; induction a using Sym2.inductionOn with | _ x y =>
      intro ha; obtain ⟨hxy,hn⟩ := mem_sdiff.mp ha
      have e := G.mem_edgeSet.mp (mem_edgeFinset.mp hxy)
      by_cases hx : x ∈ T
      · exact mem_biUnion.mpr ⟨x,hx,(G.mem_incidenceFinset ..).mpr (G.mk'_mem_incidenceSet_left_iff.mpr e)⟩
      · have hy : y ∈ T := by
          by_contra h; exact hn (mem_edgeFinset.mpr ((isolate G T).mem_edgeSet.mpr ⟨e,hx,h⟩))
        exact mem_biUnion.mpr ⟨y,hy,(G.mem_incidenceFinset ..).mpr (G.mk'_mem_incidenceSet_right_iff.mpr e)⟩
  rw [← card_sdiff_of_subset (edgeFinset_mono leG)]
  simpa only [card_incidenceFinset_eq_degree,nbr_card] using (card_le_card hs).trans card_biUnion_le

/-- The loss is `o(m sqrt m)` whenever `T` has `o(m)` vertices and the error tends to zero.
This estimate, using a quadratic majorant of the degree, needs no cap hypothesis. -/
theorem isolate_density_loss (G : SimpleGraph U) (T : Finset U) (hm : 0 < mR U) :
    density G - density (isolate G T) ≤ 4*((T.card : ℝ)/mR U) + 2*error G := by
  let s := √(mR U); let L := G.edgeFinset.card - (isolate G T).edgeFinset.card
  have hs : 0 < s := Real.sqrt_pos.mpr hm
  have hs2 : s^2 = mR U := Real.sq_sqrt hm.le
  have hu : isolate G T ≤ G := fun _ _ h => h.1
  have hL : (L : ℝ) = G.edgeFinset.card - (isolate G T).edgeFinset.card := by
    exact Nat.cast_sub (card_le_card (edgeFinset_mono hu))
  have hd : (L : ℝ) ≤ ∑ x ∈ T, ((nbr G x).card : ℝ) := by exact_mod_cast isolate_loss_le G T
  have hz : (L : ℝ)*s ≤ 2*T.card*mR U + variance G := calc
    _ ≤ (∑ x ∈ T, ((nbr G x).card : ℝ))*s := mul_le_mul_of_nonneg_right hd hs.le
    _ = ∑ x ∈ T, ((nbr G x).card : ℝ)*s := sum_mul ..
    _ ≤ ∑ x ∈ T, (2*mR U + (((nbr G x).card : ℝ)-s)^2) := by
      apply sum_le_sum; intro x _; nlinarith only [sq_nonneg (2*((nbr G x).card : ℝ) - 3*s),hs2,hm.le]
    _ ≤ _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]; rw [show (T.card : ℝ)*(2*mR U) = 2*T.card*mR U by ring]
                exact add_le_add_right (sum_le_univ_sum_of_nonneg fun x => sq_nonneg (((nbr G x).card : ℝ)-s)) _
  have hrepr : density G - density (isolate G T) = 2*((L : ℝ)*s)/(mR U)^2 := by
    simp only [density,← sub_div,←mul_sub,←hL]; change _/(mR U*s) = _
    apply (div_eq_div_iff (mul_pos hm hs).ne' (sq_pos_of_pos hm).ne').mpr
    nlinarith only [congrArg (fun z : ℝ => 2*L*mR U*z) hs2]
  rw [hrepr]; apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
  have hT : ((T.card : ℝ) / mR U)*(mR U)^2 = (T.card : ℝ)*mR U := by field_simp
  rw [add_mul, mul_assoc 4, hT, mul_assoc 2, error, div_mul_cancel₀ _ (sq_pos_of_pos hm).ne']
  linarith only [hz,Nat.cast_nonneg (α := ℝ) (badCount G)]

end Erdos713.AliasDLift
