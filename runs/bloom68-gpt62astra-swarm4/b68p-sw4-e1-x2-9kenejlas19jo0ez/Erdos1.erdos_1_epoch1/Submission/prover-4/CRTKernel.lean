import Mathlib

namespace E1CRT

/-- Scalar coefficients for the CRT lift, with a common shift in every coordinate. -/
def shCoef {d : ℕ} (q : ℕ) (k t : Fin d → ℕ) : Fin (d+1) → ℤ :=
  Fin.lastCases (↑(q * ∏ j, t j) : ℤ)
    (fun i ↦ ↑(q * (∏ j, t j) + k i * (∏ j ∈ Finset.univ.erase i, t j)))

/-- Isolate each non-last coordinate modulo its modulus, then cancel the common product. -/
private lemma reduce_relation {d q : ℕ} (k t : Fin d → ℕ) (htp : ∀ i, 0 < t i)
    (htc : ∀ i j, i ≠ j → (t i).Coprime (t j)) (hkcop : ∀ i, (t i).Coprime (k i))
    (z : Fin (d+1) → ℤ) (he : ∑ i, z i * shCoef q k t i = 0) :
    ∃ v : Fin d → ℤ, (∀ i, z i.castSucc = (t i : ℤ) * v i) ∧
      (q : ℤ) * (∑ i, z i) + ∑ i, (k i : ℤ) * v i = 0 := by
  let P := ∏ j, (t j : ℤ)
  let R (i : Fin d) := ∏ j ∈ Finset.univ.erase i, (t j : ℤ)
  let F (i : Fin d) := z i.castSucc * ((k i : ℤ) * R i)
  have hP (i) : (t i : ℤ) * R i = P :=
    Finset.mul_prod_erase _ (fun j ↦ (t j : ℤ)) (Finset.mem_univ i)
  have e : P * ((q : ℤ) * ∑ i, z i) + ∑ i, F i = 0 := by
    rw [Fin.sum_univ_castSucc] at he ⊢
    simp only [shCoef, Fin.lastCases_castSucc, Fin.lastCases_last, Nat.cast_add,
      Nat.cast_mul, Nat.cast_prod, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at he
    dsimp only [P, F, R]
    linear_combination he
  have hd (i : Fin d) : (t i : ℤ) ∣ z i.castSucc := by
    have cop : IsCoprime (t i : ℤ) (R i) := IsCoprime.prod_right fun j hj ↦
      (htc i j (Finset.ne_of_mem_erase hj).symm).isCoprime
    apply ((hkcop i).isCoprime.mul_right cop).dvd_of_dvd_mul_right
    change (t i : ℤ) ∣ F i
    rw [← Finset.sum_erase_add _ F (Finset.mem_univ i)] at e
    rw [show F i = -(P * ((q : ℤ) * ∑ j, z j) + ∑ j ∈ Finset.univ.erase i, F j) by
      linarith only [e], dvd_neg]
    refine dvd_add (dvd_mul_of_dvd_left ⟨R i, (hP i).symm⟩ _) (Finset.dvd_sum fun j hj ↦ ?_)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j ↦ (t j : ℤ))
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ i⟩)) _) _
  choose v hv using hd
  have factored : (∑ i, F i) = P * ∑ i, (k i : ℤ) * v i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [F]; rw [hv i, ← hP i]; ring
  have hp : 0 < P := Finset.prod_pos fun i _ ↦ (show 0 < (t i : ℤ) by exact_mod_cast htp i)
  refine ⟨v, hv, (mul_eq_zero.mp ?_).resolve_left hp.ne'⟩
  rwa [mul_add, ← factored]

private lemma weighted_bound {d : ℕ} (b v : Fin d → ℤ) (B : ℤ)
    (hb : ∀ i, |b i| ≤ B) (hv : ∀ i, |v i| ≤ 1) : |∑ i, b i * v i| ≤ (d : ℤ) * B := calc
  |∑ i, b i * v i| ≤ ∑ i, |b i * v i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hv i)).trans (hb i)
  _ = _ := by simp

/-- The shifted CRT coefficients have no nonzero kernel vector in the open box of radius `2^r`. -/
theorem crt_kernel {d q r T Dlt : ℕ} [NeZero q] (a : Fin (d+1) → ZMod q) (k t : Fin d → ℕ)
    (hweak : ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
      (∑ i, z i • a i) = 0 → z = 0) (hk : ∀ i, 0 < k i ∧ k i ≤ q)
    (hres : ∀ i, (k i : ZMod q) = a i.castSucc - a (Fin.last d)) (hr : 0 < r)
    (hT : 2^(r-1) + d*(Dlt+1) ≤ T) (ht : ∀ i, T ≤ t i ∧ t i ≤ T+Dlt)
    (htc : ∀ i j, i ≠ j → (t i).Coprime (t j)) (hkcop : ∀ i, (t i).Coprime (k i))
    (z : Fin (d+1) → ℤ) (hz : ∀ i, (z i).natAbs < 2^r)
    (he : ∑ i, z i * shCoef q k t i = 0) : z = 0 := by
  let S := 2^(r-1)
  have hS : 0 < S := Nat.two_pow_pos _
  change S + d*(Dlt+1) ≤ T at hT
  have hST : S ≤ T := by omega
  have twoS : 2^r = 2*S := calc
    2^r = 2^((r-1)+1) := by congr 1; omega
    _ = 2*S := pow_succ' _ _
  have zsmall (i) : |z i| < 2*(S : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast (hz i).trans_eq twoS
  obtain ⟨v, hv, e⟩ := reduce_relation k t (fun i ↦ (hS.trans_le hST).trans_le (ht i).1)
    htc hkcop z he
  have tern (i) : |v i| ≤ 1 := by
    have hi := zsmall i.castSucc
    rw [hv, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hi
    have hSt : (S : ℤ) ≤ t i := by exact_mod_cast hST.trans (ht i).1
    have := lt_of_mul_lt_mul_left (show (t i : ℤ) * |v i| < t i * 2 by linarith only [hi, hSt])
      (Int.natCast_nonneg _)
    omega
  have hq : 0 < (q : ℤ) := by exact_mod_cast NeZero.pos q
  have hb : |∑ i, z i| ≤ (d : ℤ) := by
    have H := weighted_bound (fun i ↦ (k i : ℤ)) v q (fun i ↦ by simpa using (hk i).2) tern
    rw [show (∑ i, (k i : ℤ) * v i) = -((q : ℤ) * ∑ i, z i) by linarith only [e],
      abs_neg, abs_mul, abs_of_pos hq, mul_comm (d : ℤ) _] at H
    exact le_of_mul_le_mul_left H hq
  -- The common part of the moduli contributes T * ∑ v, with error at most d * Dlt.
  let err := ∑ i, ((t i : ℤ) - T) * v i
  have herr : |err| ≤ (d : ℤ)*Dlt := weighted_bound _ _ _ (fun i ↦ by
    have hlo : (T : ℤ) ≤ t i := by exact_mod_cast (ht i).1
    have hhi : (t i : ℤ) ≤ T + (Dlt : ℤ) := by exact_mod_cast (ht i).2
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; omega) tern
  have hs : |∑ i, v i| ≤ 1 := by
    have split : (T : ℤ) * ∑ i, v i = (∑ i, z i) - z (Fin.last d) - err := by
      rw [Fin.sum_univ_castSucc z]
      simp only [hv, err, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have tri := (abs_sub ((∑ i, z i) - z (Fin.last d)) err).trans
      (add_le_add_left (abs_sub (∑ i, z i) (z (Fin.last d))) |err|)
    rw [← split, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at tri
    have buffer : (S : ℤ) + d * ((Dlt : ℤ) + 1) ≤ T := by exact_mod_cast hT
    have st : (S : ℤ) ≤ T := by exact_mod_cast hST
    have := lt_of_mul_lt_mul_left (show (T : ℤ) * |∑ i, v i| < T * 2 by
      linarith only [tri, hb, zsmall (Fin.last d), herr, buffer, st]) (Int.natCast_nonneg _)
    omega
  -- Add the balancing coordinate. The reduced scalar relation descends to ZMod q.
  let w : Fin (d+1) → ℤ := Fin.lastCases (-(∑ i, v i)) v
  have hw : w = 0 := by
    apply hweak
    · exact Fin.lastCases (by simpa [w] using hs) (by simpa [w] using tern)
    · simp [w, Fin.sum_univ_castSucc]
    · have hc := congrArg (fun y : ℤ ↦ (y : ZMod q)) e
      push_cast at hc
      simp only [ZMod.natCast_self, zero_mul, zero_add] at hc
      simp only [w, Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc, zsmul_eq_mul,
        Int.cast_neg, Int.cast_sum, neg_mul, ← sub_eq_add_neg, Finset.sum_mul, ← Finset.sum_sub_distrib]
      simp only [← mul_sub, ← hres]
      simpa only [mul_comm] using hc
  have v0 (i : Fin d) : v i = 0 := by simpa [w] using congrFun hw i.castSucc
  have z0 (i : Fin d) : z i.castSucc = 0 := by simp [hv, v0]
  have last0 : z (Fin.last d) = 0 := by simpa [Fin.sum_univ_castSucc, z0, v0, NeZero.ne q] using e
  exact funext (Fin.lastCases last0 z0)

end E1CRT
