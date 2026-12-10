import Submission.Arithmetic
import Submission.CountDiameter
import Submission.KeyPSD

/-! Combining projective height with local congruence constraints. -/

namespace Erdos126

private lemma residue_kernel_psd (B : Finset ℕ) (p k : ℕ) : 0 ≤ ∑ a ∈ B, ∑ b ∈ B, ker p k a b := by
  let J (z : ℕ × ℤ) : ℕ × ℤ := (z.1, (-z.2) % ((p : ℤ) ^ (z.1 + k)))
  apply sum_keydiff_nonneg B (akey p k) (nkey p k) J
  · intro a
    refine Prod.ext ?_ ?_
    · rfl
    exact (Int.neg_modEq_neg.mpr (Int.mod_modEq _ _)).eq
  · intro a
    refine Prod.ext ?_ ?_
    · rfl
    simpa only [J, nkey, akey, neg_neg] using (Int.neg_modEq_neg.mpr (Int.mod_modEq (-(a:ℤ)) ((p:ℤ)^(a.factorization p+k)))).eq

lemma card_add_primes (A S : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hcard : 2 ≤ A.card)
    (hprime : ∀ p ∈ S, p.Prime) (hS : ∀ a∈A, ∀ b ∈ A, a≠b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 16 * S.card ^ 3 := by
  refine diameter_card_bound A S uLoc hpos hcard
    (fun a ha b hb hab => sum_uLoc_eq_uMass (hpos a ha) (hpos b hb) hab (hS a ha b hb hab)) ?_
  intro H hH hmx z hz p hp B hBA hB hne hu
  have hr : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p,hp⟩
  have hL : 0 < H / (4*(S.card:ℝ)) := by positivity
  obtain ⟨T,hT,hT',hTall⟩ := common_levels (hprime p hp) (hpos z hz) hB hL
    (fun x hx => ⟨hpos x (hBA hx), hne x hx, hmx x (hBA hx) z hz, hu x hx⟩)
  refine fiber_card_bound B S (fun q => Finset.range (depth q H)) (fun q k => ker q (k+1))
    (fun q => Real.log q) hp hT hH hT' ?_ (fun q _ => Real.log_natCast_nonneg q) ?_ ?_
    (fun q _ k _ => residue_kernel_psd B q (k+1)) hTall
  · intro q hq
    have hl := Real.log_pos (show (1:ℝ)<q by exact_mod_cast (hprime q hq).one_lt)
    simpa only [Finset.card_range,depth] using (le_div_iff₀ hl).mp (Nat.floor_le (show 0 ≤ 2*H / Real.log q by positivity))
  · intro q hq k hk a ha
    simp only [ker, if_true]
    split <;> norm_num
  · intro a ha b hb hab
    exact delta_nonpos hprime (hpos a (hBA ha)) (hpos b (hBA hb)) hab (hmx a (hBA ha) b (hBA hb)) (hS a (hBA ha) b (hBA hb) hab)

end Erdos126
