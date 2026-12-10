import Submission.R970.PhysicalRosserParityAudit

/-! Physical level equal to length: from the even toy to the bare signed floor
score, with only unit errors on the leaves actually used. -/
namespace Erdos970.Rosser
open Finset Real ParityToy12
noncomputable section

theorem cubeCut_bare_floor_lower : ∃ C : ℝ, 0 < C ∧ ∀ {H : ℕ}, 1 < H → ∀ ps,
    PrimeSegment ps → (∀ p∈ps, p^2 ≤ H) → ∀ (N : ℕ → ℝ),
    (∀ d∈moduli (cubeCut H) ps 1 false, |N d - (H:ℝ)/d| ≤ 1) →
    -C*((H:ℝ)/(log H)^2) ≤ siftFormula (cubeCut H) N ps 1 false := by
  obtain ⟨M,hM,hcomp⟩ := parityToy_cubeCut_comparison
  obtain ⟨U,hU,hcount⟩ := cubeCut_recursive_compact
  have hρ := density_pos (K:=2) (by decide)
  refine ⟨9*M/density 2+U, by positivity, ?_⟩
  intro H hH ps hs ht N hN
  let B := (H:ℝ)/(log H)^2
  let m := main (cubeCut H) (fun p => 1/(p:ℝ)) ps 1 false
  let toy := ∑ n ∈ Ioc 0 H, w 2 H n * survives n ps
  have hn : 0 ≤ toy := by
    apply sum_nonneg; intro n _; apply mul_nonneg (w_nonneg ..); unfold survives; split <;> norm_num
  have h0 := (abs_le.mp (hcomp hH (by decide : 2≤2) ps hs ht)).2
  change toy - (density 2 * (H:ℝ)) * m ≤ (4*(2:ℕ)+1 : ℝ)*(M*(H:ℝ)/(log H)^2) at h0
  have hmain : -(9*M)*B ≤ density 2*((H:ℝ)*m) := by
    norm_num at h0
    rw [mul_div_assoc M] at h0
    change toy ≤ 9*(M*B) + _ at h0
    linarith only [hn, h0]
  have hmain' : -(9*M/density 2)*B ≤ (H:ℝ)*m := by
    apply (mul_le_mul_iff_of_pos_left hρ).mp
    calc density 2 * (-(9*M/density 2)*B) = -(9*M)*B := by field_simp
         _ ≤ _ := hmain
  have hp : ∀ p∈ps, p.Prime ∧ p^2 ≤ H := fun p hm => ⟨hs.prime p hm, ht p hm⟩
  have hErr (d : ℕ) (hd : d∈moduli (cubeCut H) ps 1 false) :
      |N d - (H:ℝ)/d| ≤ √((H:ℝ)/d) := by
    obtain ⟨hdpos,hdH⟩ := mem_cubeCut_moduli_size hH.le hs.descending hp hd
    apply (hN d hd).trans
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (Nat.cast_pos.mpr hdpos)).mpr
    simpa only [one_pow, one_mul] using (show (d:ℝ) ≤ H from Nat.cast_le.mpr hdH)
  have E := (abs_le.mp (siftFormula_error_weighted_leaves (cubeCut H) N H
    (fun d => √((H:ℝ)/d)) ps 1 false hErr)).1
  simp only [Nat.cast_one, div_one] at E
  have Cnt := hcount H hH ps hs.descending hp
  have hst : 0 ≤ ((stopsAtLevel H ps).length : ℝ) := Nat.cast_nonneg _
  change _ - (H:ℝ)*m ≥ _ at E
  change _ + _ ≤ _ at Cnt
  rw [mul_div_assoc] at Cnt
  change _ ≤ U*B at Cnt
  change -(9*M/density 2+U)*B ≤ _
  linarith only [hmain',E,Cnt,hst]

theorem cubeCut_add_credit_floor_lower : ∃ C : ℝ, 0 < C ∧ ∀ {H : ℕ}, 1 < H → ∀ ps,
    PrimeSegment ps → (∀ p∈ps, p^2 ≤ H) → ∀ (N : ℕ → ℝ),
    (∀ d∈moduli (cubeCut H) ps 1 false, |N d - (H:ℝ)/d| ≤ 1) →
    ∀ S credit : ℝ, credit ≤ S - siftFormula (cubeCut H) N ps 1 false →
    credit - C*((H:ℝ)/(log H)^2) ≤ S := by
  obtain ⟨C,hC,h⟩ := cubeCut_bare_floor_lower
  exact ⟨C,hC,fun hH ps hs ht N hN S credit hsum => by
    linarith only [h hH ps hs ht N hN, hsum]⟩

#print axioms cubeCut_bare_floor_lower
#print axioms cubeCut_add_credit_floor_lower
end
end Erdos970.Rosser
