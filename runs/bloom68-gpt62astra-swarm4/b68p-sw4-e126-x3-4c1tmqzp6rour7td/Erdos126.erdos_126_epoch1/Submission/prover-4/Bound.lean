import Submission.Arithmetic
import Submission.Charge
import Submission.Energy
import Submission.Height

/-! # A finite bound for the number of elements

For positive sets, the truncated opposite-label count dominates half the sum
of the projective pair heights, but is bounded by the diagonal charge. -/

namespace Erdos126
open Finset Arith Energy

private noncomputable def wlog (p : ℕ) : ℝ := Real.log p

private def maxLevel (A : Finset ℕ) (p : ℕ) : ℕ :=
  A.offDiag.sup (fun ab => max ((plus ab.1 ab.2).factorization p) ((minus ab.1 ab.2).factorization p))

private def keep (A : Finset ℕ) (p : ℕ) : Finset ℕ := levels (maxLevel A p) p

private lemma below_max {a b p : ℕ} {A : Finset ℕ} (hab : (a, b) ∈ A.offDiag) :
    (plus a b).factorization p ≤ maxLevel A p ∧ (minus a b).factorization p ≤ maxLevel A p := by
  have h := Finset.le_sup (s := A.offDiag) (f := fun ab =>
    max ((plus ab.1 ab.2).factorization p) ((minus ab.1 ab.2).factorization p)) hab
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

private lemma log_sum_supported {m : ℕ} {S : Finset ℕ} (hs : m.primeFactors ⊆ S) :
    ∑ p ∈ S, wlog p * (m.factorization p : ℝ) = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  dsimp only [wlog]
  simp_rw [mul_comm (Real.log _)]
  apply (Finset.sum_subset hs _).symm
  intro p _ hp
  have hz : m.factorization p = 0 := by simpa [← Nat.support_factorization] using hp
  simp [hz]

private lemma log_sum_le (m : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, wlog p * (m.factorization p : ℝ) ≤ Real.log m := by
  rw [← log_sum_supported (S := S∪m.primeFactors) (Finset.subset_union_right ..)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left ..)
  intro p _ _
  apply mul_nonneg (Real.log_natCast_nonneg _)
  positivity

private lemma lost_le (a b : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, wlog p * (lost p a b : ℝ) ≤ Real.log 2 := by
  classical
  by_cases h : a.factorization 2 = b.factorization 2
  · simp only [lost, h, and_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', wlog, Nat.cast_ofNat]
    split_ifs <;> first | exact le_rfl | exact Real.log_nonneg (by norm_num)
  · simp [lost, h, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

private lemma log_pay_opp {a b : ℕ} {A S : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : (a,b) ∈ A.offDiag) (hprime : ∀ p ∈ S, p.Prime) (hs : (plus a b).primeFactors ⊆ S) :
    pay S (keep A) wlog (fun p e => opp (lab p e) (inv p e)) a b =
      Real.log (plus a b) - ∑ p ∈ S, wlog p * (lost p a b : ℝ) := by
  classical
  rw [← log_sum_supported hs, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p hp
  rw [← mul_sub]
  congr 1
  rw [← sum_opp (hprime _ hp) ha hb (below_max hab).1]
  refine Finset.sum_congr rfl ?_
  intro e _
  dsimp only [opp]; split_ifs <;> rfl

private lemma log_pay_same {a b : ℕ} {A S : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : (a,b) ∈ A.offDiag) (hprime : ∀ p ∈ S, p.Prime) :
    pay S (keep A) wlog (fun p e => same (lab p e)) a b ≤
      Real.log (minus a b) - ∑ p ∈ S, wlog p * (lost p a b : ℝ) := by
  classical
  trans (∑ p ∈ S, wlog p * ((minus a b).factorization p : ℝ)) - ∑ p ∈ S, wlog p * (lost p a b : ℝ)
  · apply le_of_eq
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p hp
    rw [← mul_sub]
    congr 1
    rw [← sum_same (hprime _ hp) ha hb (Finset.mem_offDiag.mp hab).2.2 (below_max hab).2]
    refine Finset.sum_congr rfl ?_
    intro e _
    dsimp only [same]; split_ifs <;> rfl
  · exact sub_le_sub_right (log_sum_le ..) _

private lemma exp_cost_le {p e m : ℕ} (hp : p.Prime) (hm : 0 < m) (hdvd : p^e ∣ m) :
    (e : ℝ) * wlog p ≤ Real.log m := by
  have h : Real.log ((p:ℝ)^e) ≤ Real.log m := by
    exact Real.log_le_log (by have hh := hp.pos; positivity) (by exact_mod_cast Nat.le_of_dvd hm hdvd)
  rwa [Real.log_pow] at h

private lemma log_pos_prime {p : ℕ} (hp : p.Prime) : 0 < wlog p :=
  Real.log_pos <| by exact_mod_cast hp.one_lt

private lemma active_bound_prime (A : Finset ℕ) (r : ℕ) (hr : r∈A)
    (hpos : ∀ a∈A, 0<a) {p : ℕ} (hp : p.Prime) :
    wlog p * (∑ e ∈ keep A p, ((active A (lab p e) (inv p e)).card : ℝ)) ≤
      2 * ∑ a ∈ A, (2*hdist a r + Real.log 2) := by
  have hw := log_pos_prime hp
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk : ∀ e∈keep A p, 0<e := fun e he => (start_pos p).trans_le (Finset.mem_Icc.mp he).1
  apply Charge.levels_charge_le A (keep A p) (lab p) (inv p) (fun a => hdist a r)
    (Real.log 2) (wlog p) hw (fun a ha => by linarith [hdist_nonneg (b := r) (hpos a ha)]) hk
  · intro e he a ha b hb hn lab_eq
    have hd := (lab_same_iff hp (hk e he) (hpos a ha) (hpos b hb)).mp lab_eq
    have h₁ := exp_cost_le hp (minus_pos (hpos a ha) hn) hd
    have h₂ : Real.log (minus a b) ≤ hdist a b := log_minus_le_height (hpos a ha) hn
    linarith [hdist_triangle (hpos a ha) (hpos b hb) (hpos r hr)]
  · intro e he a ha b hb opp_eq
    have hd := (lab_opp_iff hp (hk e he) (hpos a ha) (hpos b hb)).mp opp_eq
    have h₁ := exp_cost_le hp (plus_pos (hpos a ha)) hd
    have h₂ : Real.log (plus a b) ≤ hdist a b + Real.log 2 := log_plus_le_height (hpos a ha)
    linarith [hdist_triangle (hpos a ha) (hpos b hb) (hpos r hr)]

/-- A set of distinct positive integers can have at most polynomially many
points in the number of allowed primes dividing its pair sums. -/
theorem positive_card_bound (A S : Finset ℕ) (hcard : 2 ≤ A.card) (hpos : ∀ a∈A, 0<a)
    (hprime : ∀ p∈S, p.Prime)
    (hs : ∀ a∈A, ∀ b∈A, a≠b → (plus a b).primeFactors ⊆ S) :
    A.card ≤ 32 * S.card^2 := by
  classical
  let D := ∑ ab ∈ A.offDiag, hdist ab.1 ab.2
  have hD : 0 < D := by
    have hc : (0:ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
    have h' := sum_height_ge_card_sq_log_two A hcard hpos
    have h₀ : 0 < (A.card:ℝ)^2 * Real.log 2 := mul_pos (sq_pos_of_pos hc) (Real.log_pos (by norm_num))
    change _ ≤ 2 * D at h'
    linarith
  obtain ⟨r,hr,Hpiv⟩ := exists_height_pivot_with_diag A hcard hpos
  let H := ∑ a ∈ A, (2*hdist a r + Real.log 2)
  change (A.card : ℝ) * H ≤ 4 * D at Hpiv
  let P := ∑ ab ∈ A.offDiag, pay S (keep A) wlog (fun p e => opp (lab p e) (inv p e)) ab.1 ab.2
  have hlow : D/2 ≤ P := by
    apply (Finset.sum_div ..).le.trans
    apply Finset.sum_le_sum; intro ab hmem
    rcases ab with ⟨a,b⟩
    obtain ⟨ha,hb,hn⟩ := Finset.mem_offDiag.mp hmem
    dsimp only
    rw [log_pay_opp (hpos _ ha) (hpos _ hb) hmem hprime (hs _ ha _ hb hn)]
    have half : hdist a b / 2 ≤ Real.log (plus a b) - Real.log 2 :=
      half_height_le_log_plus_sub (hpos _ ha) (hpos _ hb)
    linarith [lost_le a b S]
  let T := ∑ p∈S, wlog p * ∑ e ∈ keep A p, ((active A (lab p e) (inv p e)).card : ℝ)
  have hhigh : P ≤ (2 * (S.card:ℝ)) * T := by
    refine energy_bound A S (keep A) wlog (fun p _ => Real.log_natCast_nonneg p) lab inv
      (fun p _ e _ => inv_involutive p e) ?_ ?_
    · intro p hp
      refine ⟨sign p, fun e he => ⟨fun a ha b hb h => sign_eq_of_same (Finset.mem_Icc.mp he).1 h,
        fun a _ b hb h => sign_ne_of_opp (hprime p hp) (Finset.mem_Icc.mp he).1 (hpos b hb) h⟩⟩
    · intro a ha b hb hn
      have hmem : (a,b)∈A.offDiag := Finset.mem_offDiag.mpr ⟨ha,hb,hn⟩
      rw [log_pay_opp (hpos _ ha) (hpos _ hb) hmem hprime (hs _ ha _ hb hn)]
      refine (log_pay_same (hpos _ ha) (hpos _ hb) hmem hprime).trans (sub_le_sub_right ?_ _)
      apply Real.log_le_log (by exact_mod_cast minus_pos (hpos _ ha) hn)
      have hle : Nat.dist a b ≤ a+b := by rw [Nat.dist_eq_max_sub_min]; omega
      exact_mod_cast Nat.div_le_div_right (c := a.gcd b) hle
  have hT : T ≤ (S.card:ℝ)*(2*H) := by
    change (∑ _∈_, _) ≤ _
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => active_bound_prime A r hr hpos (hprime p hp)
  have hB : D/2 ≤ (2*(S.card:ℝ))*((S.card:ℝ)*(2*H)) :=
    hlow.trans <| hhigh.trans (mul_le_mul_of_nonneg_left hT (by positivity))
  have hmain : (A.card:ℝ)*D ≤ (32*(S.card:ℝ)^2)*D := by
    calc
      _ ≤ (4 * (S.card:ℝ)^2) * (2 * ((A.card:ℝ)*H)) := by
        have hh := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)
        linarith
      _ ≤ (4 * (S.card:ℝ)^2) * (2 * (4 * D)) := by gcongr
      _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right hmain hD)

/-- Natural number product from the question, written as a function for reuse. -/
def rawProd (A : Finset ℕ) : ℕ := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)

theorem card_bound (A : Finset ℕ) (hcard : 3 ≤ A.card) :
    A.card ≤ 32*(rawProd A).primeFactors.card^2 + 1 := by
  let B := A.erase 0
  let S := (rawProd A).primeFactors
  have he : A.card ≤ B.card+1 := by
    by_cases hz : 0∈A
    · exact (Finset.card_erase_add_one hz).symm.le
    · simp [B, Finset.erase_eq_of_notMem hz]
  have hpos : ∀ a∈B, 0<a := by intro a ha; exact Nat.pos_iff_ne_zero.mpr (Finset.mem_erase.mp ha).1
  have hposProd : rawProd A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro ab hab
    have hn := (Finset.mem_offDiag.mp hab).2.2
    omega
  have hprime : ∀ p∈S, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hs : ∀ a∈B, ∀ b∈B, a ≠ b → (plus a b).primeFactors ⊆ S := by
    intro a ha b hb hn p hp
    obtain ⟨hprim, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr ⟨hprim, ?_, hposProd⟩
    apply hdvd.trans
    apply (Nat.div_dvd_of_dvd <| Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)).trans
    exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
      (show (a,b)∈A.offDiag from Finset.mem_offDiag.mpr
        ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hn⟩)
  change A.card ≤ 32*S.card^2 + 1
  have hh := positive_card_bound B S (by omega) hpos hprime hs
  omega

end Erdos126
