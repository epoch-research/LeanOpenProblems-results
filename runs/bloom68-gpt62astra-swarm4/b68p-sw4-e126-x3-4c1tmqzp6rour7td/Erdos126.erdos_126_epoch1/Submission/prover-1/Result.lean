import Submission.Arithmetic
import Submission.Energy
import Submission.Height
import Submission.Charge
import Submission.Factors

/-! Combining the local valuation identities, the energy bound and pivot height. -/
namespace Erdos126
open Finset
open Arith
noncomputable section

private lemma lost_cost_le (a b : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, Real.log (p:ℝ) * (lost p a b : ℝ) ≤ Real.log 2 := by
  classical
  by_cases H : a.factorization 2 = b.factorization 2
  · by_cases H2 : 2 ∈ S <;>
      simp [lost, H, Nat.cast_ite, mul_ite, H2, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · simp [lost, H, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

/-- All distinct positive pair sums supported on `S` imply a quadratic size bound. -/
theorem card_le_sq_of_support (A S : Finset ℕ) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) (hpr : ∀ p ∈ S, Nat.Prime p)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (plus a b).primeFactors ⊆ S) :
    A.card ≤ 32 * S.card^2 := by
  classical
  let cap p := A.offDiag.sup (fun z => max ((plus z.1 z.2).factorization p) ((minus z.1 z.2).factorization p))
  let L p := levels (cap p) p
  let w (p : ℕ) := Real.log (p:ℝ)
  let O := Energy.pay S L w (fun p e => Energy.opp (lab p e) (inv p e))
  let M := Energy.pay S L w (fun p e => Energy.same (lab p e))
  let lostCost a b := ∑ p ∈ S, w p * (lost p a b : ℝ)
  have hcap (a b p : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hh : a ≠ b) :
      max ((plus a b).factorization p) ((minus a b).factorization p) ≤ cap p :=
    Finset.le_sup (f := fun z : ℕ × ℕ => max ((plus z.1 z.2).factorization p) ((minus z.1 z.2).factorization p))
      (b := (a,b)) (Finset.mem_offDiag.mpr ⟨ha,hb,hh⟩)
  have hw (p : ℕ) (hp : p ∈ S) : 0 < w p := Real.log_pos (by exact_mod_cast (hpr p hp).one_lt)
  have hepos (p e : ℕ) (he : e ∈ L p) : 0 < e := (start_pos p).trans_le (Finset.mem_Icc.mp he).1
  have hO (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (hh : a ≠ b) :
      O a b = Real.log (plus a b : ℝ) - lostCost a b := by
    rw [← logsum_eq S _ (hsupp a ha b hb hh)]
    simp only [O, Energy.pay, Energy.opp, lostCost, w, L, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [← mul_sub]; congr 1
    refine Eq.trans (sum_congr rfl ?_) (sum_opp (hpr p hp) (hpos a ha) (hpos b hb) ((le_max_left _ _).trans (hcap _ _ _ ha hb hh)))
    intro e he
    by_cases h : lab p e a = inv p e (lab p e b) <;> simp [h]
  have hM (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (hh : a ≠ b) : M a b ≤ O a b := by
    rw [hO a ha b hb hh]
    calc
      _ = (∑ p ∈ S, w p * (minus a b).factorization p) - lostCost a b := by
        simp only [M, Energy.pay, Energy.same, lostCost, L, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        rw [← mul_sub]; congr 1
        refine Eq.trans (sum_congr rfl ?_) (sum_same (hpr p hp) (hpos a ha) (hpos b hb) hh ((le_max_right _ _).trans (hcap _ _ _ ha hb hh)))
        intro e he
        by_cases h : lab p e a = lab p e b <;> simp [h]
      _ ≤ Real.log (minus a b : ℝ) - lostCost a b := sub_le_sub_right (logsum_le S _) _
      _ ≤ Real.log (plus a b : ℝ) - lostCost a b := by
        apply sub_le_sub_right
        exact Real.log_le_log (by exact_mod_cast minus_pos (hpos a ha) hh) (by exact_mod_cast normminus_le_normplus a b)
  let diag := ∑ p ∈ S, w p * ∑ e ∈ L p, ((Energy.active A (lab p e) (inv p e)).card : ℝ)
  have hE : (∑ z ∈ A.offDiag, O z.1 z.2) ≤ (2*(S.card:ℝ))*diag := by
    refine Energy.energy_bound A S L w (fun p hp => (hw p hp).le) lab inv
      (fun p _ e _ => inv_involutive p e) ?_ hM
    intro p hp
    refine ⟨sign p, fun e he => ?_⟩
    have hle : start p ≤ e := (Finset.mem_Icc.mp he).1
    exact ⟨fun a _ b _ h => sign_eq_of_same hle h,
      fun a _ b hb h => sign_ne_of_opp (hpr p hp) hle (hpos b hb) h⟩
  let D := ∑ z ∈ A.offDiag, hdist z.1 z.2
  have hlower : D / 2 ≤ ∑ z ∈ A.offDiag, O z.1 z.2 := by
    rw [show D / 2 = ∑ z ∈ A.offDiag, hdist z.1 z.2 / 2 by rw [Finset.sum_div]]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hz
    rw [hO _ ha _ hb hab]
    exact le_trans (half_height_le_log_plus_sub (hpos _ ha) (hpos _ hb))
      (sub_le_sub_left (lost_cost_le z.1 z.2 S) _)
  obtain ⟨c, hc, hcBound⟩ := exists_height_pivot_with_diag A hcard hpos
  let H := ∑ a ∈ A, (2 * hdist a c + Real.log 2)
  have perPrime (p : ℕ) (hp : p ∈ S) :
      w p * ∑ e ∈ L p, ((Energy.active A (lab p e) (inv p e)).card : ℝ) ≤ 2 * H := by
    refine Charge.levels_charge_le A (L p) (lab p) (inv p) (fun a => hdist a c) (Real.log 2) (w p)
      (hw p hp) ?_ (fun e he => hepos _ _ he) ?_ ?_
    · intro a ha
      linarith [hdist_nonneg (b := c) (hpos a ha), Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    · intro e he a ha b hb hh h
      have hd := (lab_same_iff (hpr p hp) (hepos p e he) (hpos a ha) (hpos b hb)).mp h
      have hwle := level_weight_le_log (hpr p hp) (minus_pos (hpos a ha) hh) hd
      change (e:ℝ) * Real.log (p:ℝ) ≤ _
      have hx : Real.log (minus a b : ℝ) ≤ hdist a b := log_minus_le_height (hpos a ha) hh
      linarith [hdist_triangle (hpos a ha) (hpos b hb) (hpos c hc), Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    · intro e he a ha b hb h
      have hd := (lab_opp_iff (hpr p hp) (hepos p e he) (hpos a ha) (hpos b hb)).mp h
      have hwle := level_weight_le_log (hpr p hp) (plus_pos (hpos a ha)) hd
      change (e:ℝ) * Real.log (p:ℝ) ≤ _
      have hx : Real.log (plus a b : ℝ) ≤ hdist a b + Real.log 2 := log_plus_le_height (hpos a ha)
      linarith [hdist_triangle (hpos a ha) (hpos b hb) (hpos c hc)]
  have hdiag : diag ≤ (S.card:ℝ) * (2 * H) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, diag] using Finset.sum_le_sum perPrime
  have hd : D ≤ 8 * (S.card:ℝ)^2 * H := by
    have := mul_le_mul_of_nonneg_left hdiag (by positivity : (0:ℝ) ≤ 2*S.card)
    nlinarith [hlower.trans hE]
  have hC : (A.card:ℝ) * H ≤ 4*D := hcBound
  have hfinal : (A.card:ℝ)*D ≤ (32*(S.card:ℝ)^2)*D := calc
    _ ≤ (A.card:ℝ)*(8*(S.card:ℝ)^2*H) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ = (8*(S.card:ℝ)^2)*((A.card:ℝ)*H) := by ring
    _ ≤ (8*(S.card:ℝ)^2)*(4*D) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by ring
  have hD : 0 < D := by
    have hreal : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    have hh := sum_height_ge_card_sq_log_two A hcard hpos
    change _ ≤ 2*D at hh
    have := mul_pos (sq_pos_of_pos hreal) (Real.log_pos (by norm_num : (1:ℝ)<2))
    linarith
  exact_mod_cast le_of_mul_le_mul_right hfinal hD

/-- Allowing zero costs at most one extra point. The additive constant covers small sets. -/
theorem card_le_sq_primeSet (A : Finset ℕ) : A.card ≤ 2 + 32 * (primeSet A).card^2 := by
  let B := A.erase 0
  have hsize : A.card ≤ B.card+1 := by
    by_cases hz : 0 ∈ A
    · exact (Finset.card_erase_add_one hz).symm.le
    · simp [B, Finset.erase_eq_of_notMem hz]
  by_cases hh : 2 ≤ B.card
  · have h := card_le_sq_of_support B (primeSet A) hh
      (fun a ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1) (fun _ hp => primeSet_prime hp)
      (fun a ha b hb hne => pair_support A (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hne)
    omega
  · omega

end
end Erdos126
