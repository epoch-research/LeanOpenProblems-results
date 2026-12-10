import Submission.DenseSetup

/-! # Integer power scale for the dense routing step -/

namespace Erdos184Aux

open SimpleGraph

/-- An absolute cutoff; smaller graphs can use individual edges. -/
def denseThreshold : ℕ := (2 ^ 101) ^ 100

lemma exists_denseScale (n : ℕ) (hn : denseThreshold ≤ n) : ∃ q, DenseScale n q := by
  let q := Nat.nthRoot 100 n
  have hq : 2 ^ 101 ≤ q := (Nat.le_nthRoot_iff (by decide)).mpr hn
  have hlo : q^100 ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hu : n < (q+1)^100 := Nat.lt_pow_nthRoot_add_one (by decide) n
  refine ⟨q, hq, hlo, hu.le.trans ?_⟩
  have hq' : 2^100 ≤ q := le_trans (by decide) hq
  calc (q+1)^100 ≤ (q*2)^100 := by gcongr; omega
       _ = q^100 * 2^100 := mul_pow _ _ _
       _ ≤ q^100 * q := Nat.mul_le_mul_left _ hq'
       _ = q^101 := (pow_succ _ _).symm

lemma DenseScale.degree {d n q : ℕ} (h : DenseScale n q)
    (hd : (n:ℝ) ^ ((99:ℝ)/100) ≤ (d : ℝ)) : q ^ 99 ≤ d := by
  have hq : 0 ≤ (q : ℝ) := by positivity
  have hbase : (q:ℝ)^100 ≤ n := by exact_mod_cast h.2.1
  have hle := Real.rpow_le_rpow (by positivity) hbase (by norm_num : 0 ≤ (99:ℝ)/100)
  have h0 : ((q:ℝ)^100)^((99:ℝ)/100) = (q:ℝ)^99 := by
    rw [← Real.rpow_natCast_mul hq]
    norm_num
  rw [h0] at hle
  exact_mod_cast hle.trans hd

lemma card_sym2_labels (q : ℕ) : Fintype.card (Sym2 (Fin (q ^ 5))) ≤ q ^ 10 := by
  classical
  calc _ ≤ Fintype.card (Fin (q^5) × Fin (q^5)) :=
        Fintype.card_le_of_surjective _ Sym2.mk_surjective
       _ = _ := by simp; ring

lemma DenseScale.large {n q : ℕ} (hs : DenseScale n q) : 10000 ≤ q :=
  le_trans (by decide) hs.1

lemma DenseScale.mulPow_le {n q b r s : ℕ} (hs : DenseScale n q)
    (hb : b ≤ 10000) (hr : r < s) : b * q ^ r ≤ q ^ s := by
  have hq := hs.large
  have h1 : 1 ≤ q := by omega
  calc b * q^r ≤ q*q^r := by gcongr; omega
       _ = q^(r+1) := (pow_succ' _ _).symm
       _ ≤ _ := Nat.pow_le_pow_right (by omega) hr

lemma DenseScale.quota_size {n q e x k : ℕ} (hs : DenseScale n q)
    (he : n ≤ 12*e) (hk : k ≤ q^10)
    (hq : e ≤ 8*x + 8*(k+1) + 4*k*(2*n)/(q^42)) : n ≤ 128*x := by
  have hbig := hs.large
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hn := hs.2.2
  have hlo := hs.2.1
  have hp : 4*k*(2*n)/(q^42) ≤ q^70 := by
    calc _ ≤ (q^70 * q^42) / q^42 := by
            apply Nat.div_le_div_right
            calc 4*k*(2*n) ≤ 8*(q^10*q^101) := by nlinarith only [Nat.mul_le_mul hk hn]
                 _ ≤ _ := by rw [← pow_add, ← pow_add]; exact hs.mulPow_le (by decide) (by decide)
         _ = _ := Nat.mul_div_cancel _ (by positivity)
  have hsmall : 8 * (k + 1) ≤ q^70 := by
    calc _ ≤ 16 * q^10 := by have : 1 ≤ q^10 := Nat.one_le_pow _ _ hq0; omega
         _ ≤ _ := hs.mulPow_le (by decide) (by decide)
  have hsum := hs.mulPow_le (b:=100) (r:=70) (s:=100) (by decide) (by decide)
  omega

lemma DenseScale.proxyLoad {n q k : ℕ} (hs : DenseScale n q) (hk : k ≤ q ^ 10) :
    4 + 2 * k * q^42 ≤ q^54 := by
  have hq : 0 < q := lt_of_lt_of_le (by decide) hs.large
  have hp : 1 ≤ q^52 := Nat.one_le_pow _ _ hq
  calc 4 + 2*k*q^42 ≤ 4 + 2*q^52 := by
          calc _ ≤ 4 + 2*(q^10*q^42) := by rw [← Nat.mul_assoc]; gcongr
               _ = _ := by rw [← pow_add]
       _ ≤ 6*q^52 := by omega
       _ ≤ _ := hs.mulPow_le (by decide) (by decide)

lemma DenseScale.requestCount {n q m : ℕ} (hs : DenseScale n q) (hm : m ≤ 2 * n) :
    m * q^5 ≤ q^108 := by
  calc _ ≤ 2*q^101 * q^5 := by gcongr; exact hm.trans (Nat.mul_le_mul_left _ hs.2.2)
       _ = 2*q^(101+5) := by rw [pow_add, Nat.mul_assoc]
       _ ≤ _ := hs.mulPow_le (by decide) (by decide)

end Erdos184Aux
