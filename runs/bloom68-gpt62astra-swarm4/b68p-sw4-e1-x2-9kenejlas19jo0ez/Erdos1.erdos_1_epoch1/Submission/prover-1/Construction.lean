import Submission.CyclicEpisode
import Submission.CRTModuli
import Submission.CRTKernel
import Submission.Digits

/-! # From cyclic labels to distinct subset sums of positive integers

Use a common large dyadic scale `S`. Around that scale, choose pairwise
coprime moduli `t i`, and let `D` be their product. To the common weight `q*D`
add the residue of the `i`-th relative label times the product away from `i`.
The CRT kernel lemma excludes every nonzero relation with coefficients of
magnitude less than `2*S`. Expanding each weight into dyadic places then
converts this box-separation property to ordinary distinct subset sums.
-/
namespace E1Construction

private theorem posResidue (q : ℕ) [NeZero q] (a : ZMod q) :
    ∃ k : ℕ, (0 < k ∧ k ≤ q) ∧ (k : ZMod q) = a := by
  by_cases ha : a = 0
  · exact ⟨q, ⟨NeZero.pos q, le_rfl⟩, (ZMod.natCast_self q).trans ha.symm⟩
  · exact ⟨a.val, ⟨Nat.pos_of_ne_zero (fun h ↦ ha (a.val_eq_zero.mp h)), a.val_lt.le⟩,
      a.natCast_zmod_val⟩

private theorem weightBound {d q : ℕ} (k t : Fin d → ℕ)
    (hk : ∀ i, k i ≤ q) (ht : ∀ i, 0 < t i) :
    ∀ i, (E1CRT.W q t k i).natAbs ≤ 2*q*∏ j, t j := by
  apply Fin.lastCases
  · calc
      _ = q*(∏ j, t j) := by rw [E1CRT.W_last]; rfl
      _ ≤ q*(∏ j, t j) + q*(∏ j, t j) := by omega
      _ = _ := by ring
  · intro i
    have hR : (∏ j ∈ Finset.univ.erase i, t j) ≤ (∏ j, t j) := by
      rw [← Finset.mul_prod_erase _ t (Finset.mem_univ i)]
      exact Nat.le_mul_of_pos_left _ (ht i)
    calc
      _ = q*(∏ j, t j) + k i*(∏ j ∈ Finset.univ.erase i, t j) := by rw [E1CRT.W_castSucc]; rfl
      _ ≤ q*(∏ j, t j) + q*(∏ j, t j) := Nat.add_le_add_left (Nat.mul_le_mul (hk i) hR) _
      _ = _ := by ring

private theorem scalarBound (d q : ℕ) [NeZero q] (a : Fin (d+1) → ZMod q)
    (hweak : ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
      (∑ i, z i • a i) = 0 → z = 0) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A ⊆ Finset.Icc 1 N ∧
        (fun (⟨s, _⟩ : A.powerset) ↦ s.sum id).Injective ∧
        N * 2^(d+1) ≤ 4*q*2^A.card := by
  classical
  choose k hk hres using fun i : Fin d ↦ posResidue q (a i.castSucc - a (Fin.last d))
  obtain ⟨r,T,Dlt,t,hr,hT,ht,htc,hkc,hprod⟩ := E1CRT.exists_moduli d q k hk
  let S := 2^(r-1)
  let D := ∏ i, t i
  have hS : 0 < S := Nat.two_pow_pos _
  have hST : S ≤ T := (Nat.le_add_right _ _).trans hT
  have htp (i) : 0 < t i := hS.trans_le (hST.trans (ht i).1)
  have hDp : 0 < D := Finset.prod_pos (fun i _ ↦ htp i)
  have hqp : 0 < q := NeZero.pos q
  have twoS : 2^r = 2*S := calc
    2^r = 2^((r-1)+1) := by congr 1; omega
    _ = 2*S := pow_succ' _ _
  have hker := E1CRT.kernel a t k hweak hS hT ht htc hk hkc hres
  rw [← twoS] at hker
  obtain ⟨A,hA,hsub,hinj⟩ := E1D.box_to_DSS (Nat.zero_lt_succ d) hr (E1CRT.W q t k)
    (weightBound k t (fun i ↦ (hk i).2) htp) hker
  refine ⟨S*(2*q*D), A, by positivity, hsub, hinj, ?_⟩
  have hpow : 2^A.card = 2^(d+1)*S^(d+1) := by
    rw [hA, Nat.mul_comm (d+1) r, pow_mul, twoS, mul_pow]
  calc
    S*(2*q*D)*2^(d+1) = (S*(2*q)*2^(d+1))*D := by ring
    _ ≤ (S*(2*q)*2^(d+1))*(2*S^d) := Nat.mul_le_mul_left _ hprod
    _ = 4*q*2^A.card := by rw [hpow, pow_succ S]; ring

/-- The peak of a sum-distinct set, divided by the size of its powerset,
can be made at most `8/(k+4)` for every `k`. -/
theorem witness (k : ℕ) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨s, _⟩ : A.powerset) ↦ s.sum id).Injective ∧ (k+4)*N ≤ 8*2^A.card := by
  obtain ⟨d,q,hq,a,hqsmall,hweak⟩ := E1Episode.exists_cyclic_weak k
  let := hq
  obtain ⟨N,A,hN,hsub,hinj,hcut⟩ := scalarBound d q a hweak
  refine ⟨N,A,hN,hsub,hinj,?_⟩
  apply Nat.le_of_mul_le_mul_left (c := 2^(d+1)) _ (Nat.two_pow_pos _)
  calc
    2^(d+1)*((k+4)*N) = (k+4)*(N*2^(d+1)) := by ring
    _ ≤ (k+4)*(4*q*2^A.card) := Nat.mul_le_mul_left _ hcut
    _ = (4*2^A.card)*((k+4)*q) := by ring
    _ ≤ (4*2^A.card)*(2*2^(d+1)) := Nat.mul_le_mul_left _ hqsmall
    _ = 2^(d+1)*(8*2^A.card) := by ring

end E1Construction
