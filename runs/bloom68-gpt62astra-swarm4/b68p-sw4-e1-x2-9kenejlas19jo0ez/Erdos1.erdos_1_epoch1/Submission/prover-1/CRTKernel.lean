import Mathlib

namespace E1CRT

open scoped BigOperators

/-- Scalar CRT lift. The last label is the base weight; each other label adds
its offset times the product of the moduli away from its own index. -/
def W {d : ℕ} (q : ℕ) (t k : Fin d → ℕ) : Fin (d+1) → ℤ :=
  Fin.lastCases (↑(q * ∏ i, t i) : ℤ)
    (fun i ↦ (↑(q * (∏ j, t j) + k i * ∏ j ∈ Finset.univ.erase i, t j) : ℤ))

@[simp] theorem W_last {d : ℕ} (q : ℕ) (t k : Fin d → ℕ) :
    W q t k (Fin.last d) = (↑(q * ∏ i, t i) : ℤ) :=
  Fin.lastCases_last

@[simp] theorem W_castSucc {d : ℕ} (q : ℕ) (t k : Fin d → ℕ) (i : Fin d) :
    W q t k i.castSucc = (↑(q * (∏ j, t j) + k i * ∏ j ∈ Finset.univ.erase i, t j) : ℤ) :=
  Fin.lastCases_castSucc i

/-- Reduce a scalar relation modulo each `t i`, then divide out the full product. -/
private theorem reduce_relation {d q : ℕ} (t k : Fin d → ℕ) (z : Fin (d+1) → ℤ)
    (ht0 : ∀ i, 0 < t i) (hp : ∀ i j, i ≠ j → (t i).Coprime (t j))
    (hck : ∀ i, (t i).Coprime (k i)) (hz : ∑ i, z i * W q t k i = 0) :
    ∃ v : Fin d → ℤ, (∀ i, z i.castSucc = (t i : ℤ) * v i) ∧
      (∑ i, z i) * (q : ℤ) + ∑ i, v i * (k i : ℤ) = 0 := by
  let U : ℤ := ∏ i, (t i : ℤ)
  let P (i : Fin d) : ℤ := ∏ j ∈ Finset.univ.erase i, (t j : ℤ)
  let f (i : Fin d) := z i.castSucc * ((k i : ℤ) * P i)
  have hw : (∑ i, z i) * ((q : ℤ) * U) + ∑ i, f i = 0 := calc
    _ = ∑ i, z i * W q t k i := by
      rw [Fin.sum_univ_castSucc z, Fin.sum_univ_castSucc (fun i ↦ z i * W q t k i)]
      simp only [W_castSucc, W_last, Nat.cast_add, Nat.cast_mul, Nat.cast_prod, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, U, P, f, add_mul]
      ring
    _ = 0 := hz
  have hdiv (i : Fin d) : (t i : ℤ) ∣ z i.castSucc := by
    have hU : (t i : ℤ) ∣ U := Finset.dvd_prod_of_mem (fun j ↦ (t j : ℤ)) (Finset.mem_univ i)
    have hsum : (t i : ℤ) ∣ ∑ j, f j := by
      apply (dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hU (q : ℤ)) (∑ j, z j))).mp
      rw [hw]
      exact dvd_zero _
    have hrest : (t i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, f j := by
      apply Finset.dvd_sum
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hP : (t i : ℤ) ∣ P j := Finset.dvd_prod_of_mem (fun l ↦ (t l : ℤ))
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hP (k j : ℤ)) _
    have hcop : IsCoprime (t i : ℤ) ((k i : ℤ) * P i) :=
      (hck i).isCoprime.mul_right (IsCoprime.prod_right fun j hj ↦
        (hp i j (Finset.ne_of_mem_erase hj).symm).isCoprime)
    apply hcop.dvd_of_dvd_mul_right
    apply (dvd_add_left hrest).mp
    rwa [Finset.add_sum_erase _ f (Finset.mem_univ i)]
  choose v hv using (fun i ↦ show ∃ x : ℤ, z i.castSucc = (t i : ℤ) * x from hdiv i)
  refine ⟨v, hv, ?_⟩
  have hUP (i : Fin d) : (t i : ℤ) * P i = U :=
    Finset.mul_prod_erase _ (fun j ↦ (t j : ℤ)) (Finset.mem_univ i)
  have hf (i : Fin d) : f i = v i * (k i : ℤ) * U := by
    dsimp only [f]
    rw [hv i, ← hUP i]
    ring
  have hfac : ((∑ i, z i) * (q : ℤ) + ∑ i, v i * (k i : ℤ)) * U = 0 := by
    rw [add_mul, mul_assoc]
    simpa only [hf, ← Finset.sum_mul] using hw
  have hUpos : 0 < U := Finset.prod_pos fun i _ ↦ (by exact_mod_cast ht0 i : (0 : ℤ) < t i)
  exact (mul_eq_zero.mp hfac).resolve_right hUpos.ne'

private theorem abs_sum_bound {d : ℕ} (f : Fin d → ℤ) (L : ℤ) (hf : ∀ i, |f i| ≤ L) :
    |∑ i, f i| ≤ (d : ℤ) * L := calc
  _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _i : Fin d, L := Finset.sum_le_sum fun i _ ↦ hf i
  _ = _ := by simp

private theorem abs_le_one_of_lt_twice {u x : ℤ} (hu : 0 ≤ u) (h : |u * x| < 2*u) :
    |x| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hu, mul_comm 2 u] at h
  have := lt_of_mul_lt_mul_left h hu
  omega

private theorem abs_product_bound {x c b : ℤ} (hx : |x| ≤ 1) (hc : 0 ≤ c) (hcb : c ≤ b) :
    |x*c| ≤ b := by
  rw [abs_mul, abs_of_nonneg hc]
  exact (mul_le_of_le_one_left hc hx).trans hcb

/-- Both the quotient coordinates and their sum are short. The latter uses
that the moduli are in an interval whose lower endpoint has a buffer. -/
private theorem quotient_bounds {d q S T D : ℕ} [NeZero q] (t k : Fin d → ℕ)
    (z : Fin (d+1) → ℤ) (v : Fin d → ℤ) (hbuf : S + d*(D+1) ≤ T)
    (ht : ∀ i, T ≤ t i ∧ t i ≤ T+D) (hk : ∀ i, k i ≤ q)
    (hz : ∀ i, (z i).natAbs < 2*S) (hv : ∀ i, z i.castSucc = (t i : ℤ) * v i)
    (hred : (∑ i, z i) * (q : ℤ) + ∑ i, v i * (k i : ℤ) = 0) :
    (∀ i, |v i| ≤ 1) ∧ |∑ i, v i| ≤ 1 := by
  have hST : S ≤ T := (Nat.le_add_right _ _).trans hbuf
  have hshort (i : Fin (d+1)) : |z i| < 2 * (S : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hz i
  have hvs (i : Fin d) : |v i| ≤ 1 := by
    apply abs_le_one_of_lt_twice (Int.natCast_nonneg (t i))
    rw [← hv i]
    exact (hshort _).trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hST.trans (ht i).1)
      (by decide))
  refine ⟨hvs, ?_⟩
  let h : ℤ := ∑ i, z i
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hh : |h| ≤ (d : ℤ) := by
    apply le_of_mul_le_mul_right (a0 := hq)
    calc
      |h| * (q : ℤ) = |h * (q : ℤ)| := by rw [abs_mul, abs_of_pos hq]
      _ = |∑ i, v i * (k i : ℤ)| := by rw [show h * (q : ℤ) = _ from eq_neg_of_add_eq_zero_left hred, abs_neg]
      _ ≤ _ := abs_sum_bound _ (q : ℤ) fun i ↦ abs_product_bound (hvs i) (Int.natCast_nonneg _)
        (by exact_mod_cast hk i)
  let e (i : Fin d) : ℤ := v i * ((t i : ℤ) - T)
  have he : |∑ i, e i| ≤ (d : ℤ) * D := by
    apply abs_sum_bound
    intro i
    have hlo : (T : ℤ) ≤ t i := by exact_mod_cast (ht i).1
    have hup : (t i : ℤ) ≤ (T : ℤ) + D := by exact_mod_cast (ht i).2
    exact abs_product_bound (hvs i) (sub_nonneg.mpr hlo) (by omega)
  have hid : (T : ℤ) * (∑ i, v i) = h - z (Fin.last d) - ∑ i, e i := calc
    _ = ∑ i, (z i.castSucc - e i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hv i]
      dsimp only [e]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, show h = _ from Fin.sum_univ_castSucc z]; ring
  apply abs_le_one_of_lt_twice (Int.natCast_nonneg T)
  rw [hid]
  have heq := (abs_sub (h - z (Fin.last d)) (∑ i, e i)).trans
    (add_le_add_left (abs_sub h (z (Fin.last d))) _)
  have hbuf' : (S : ℤ) + (d : ℤ)*((D : ℤ)+1) ≤ T := by exact_mod_cast hbuf
  have hST' : (S : ℤ) ≤ T := by exact_mod_cast hST
  calc
    _ ≤ _ := heq
    _ < (d : ℤ) + 2 * S + (d : ℤ) * D :=
      add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hh (hshort _)) he
    _ ≤ 2 * (T : ℤ) := by linarith only [hbuf', hST']

/-- A short signed relation on the scalar lift would give a balanced weak
relation on the original cyclic labels. Thus the scalar lift separates the box. -/
theorem kernel {d q S T D : ℕ} [NeZero q] (a : Fin (d+1) → ZMod q) (t k : Fin d → ℕ)
    (hweak : ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
      (∑ i, z i • a i) = 0 → z = 0)
    (hS : 0 < S) (hbuf : S + d*(D+1) ≤ T) (ht : ∀ i, T ≤ t i ∧ t i ≤ T+D)
    (hp : ∀ i j, i ≠ j → (t i).Coprime (t j)) (hk : ∀ i, 0 < k i ∧ k i ≤ q)
    (hck : ∀ i, (t i).Coprime (k i))
    (hcast : ∀ i, (k i : ZMod q) = a i.castSucc - a (Fin.last d)) :
    ∀ z : Fin (d+1) → ℤ, (∀ i, (z i).natAbs < 2*S) → (∑ i, z i * W q t k i = 0) → z = 0 := by
  intro z hshort hz
  have hT : 0 < T := hS.trans_le ((Nat.le_add_right _ _).trans hbuf)
  obtain ⟨v, hv, hred⟩ := reduce_relation t k z (fun i ↦ hT.trans_le (ht i).1) hp hck hz
  obtain ⟨hvs, hvsum⟩ := quotient_bounds t k z v hbuf ht (fun i ↦ (hk i).2) hshort hv hred
  have hmod : ∑ i, (v i : ZMod q) * (k i : ZMod q) = 0 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, zero_add, Int.cast_zero] using congrArg (fun x : ℤ ↦ (x : ZMod q)) hred
  let w : Fin (d+1) → ℤ := Fin.lastCases (-(∑ i, v i)) v
  have hw : w = 0 := by
    apply hweak
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [w, Fin.lastCases_last, abs_neg] using hvsum
      · simpa only [w, Fin.lastCases_castSucc] using hvs j
    · rw [Fin.sum_univ_castSucc w]
      simp [w]
    · rw [Fin.sum_univ_castSucc (fun i ↦ w i • a i)]
      simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, zsmul_eq_mul, Int.cast_neg,
        Int.cast_sum, neg_mul]
      simp only [hcast, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hmod
      simpa only [sub_eq_add_neg] using hmod
  have hv0 (i : Fin d) : v i = 0 := by
    simpa only [w, Fin.lastCases_castSucc, Pi.zero_apply] using congrFun hw i.castSucc
  have hz0 (i : Fin d) : z i.castSucc = 0 := by rw [hv i, hv0 i, mul_zero]
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hzq : (∑ i, z i) * (q : ℤ) = 0 := by simpa [hv0] using hred
  have hsum := (mul_eq_zero.mp hzq).resolve_right hq
  funext i
  refine Fin.lastCases ?_ (fun j ↦ hz0 j) i
  simpa only [Fin.sum_univ_castSucc z, hz0, Finset.sum_const_zero, zero_add, Pi.zero_apply] using hsum

end E1CRT
