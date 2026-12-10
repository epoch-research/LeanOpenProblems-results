import FormalConjecturesUtil

/-! # Pairwise coprime radices and divisibility of complementary products -/

namespace HaarCube

/-- Positive affine progressions with prescribed radices can be made pairwise coprime
at every common parameter. -/
theorem coprime_radices {n : ℕ} (r : Fin n → ℕ) (hr : ∀ i, 0 < r i) :
    ∃ (c : Fin n → ℕ) (K : ℕ), 0 < K ∧ (∀ i, 0 < c i) ∧
      ∀ s : ℕ, Pairwise (fun i j => Nat.Coprime (K * s * r i + c i) (K * s * r j + c j)) := by
  let R := Finset.univ.sup r
  let c (i : Fin n) := Nat.nth Nat.Prime (R + i.val)
  have hprime (i : Fin n) : Nat.Prime (c i) := Nat.prime_nth_prime _
  have hlarge (i j : Fin n) : r i < c j := by
    have hi : r i ≤ R := Finset.le_sup (f := r) (Finset.mem_univ i)
    exact lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime (R + j.val))
  have hcinj : Function.Injective c := by
    intro i j h
    have heq := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    exact Fin.ext (Nat.add_left_cancel heq)

  let Δ (a : Fin n × Fin n) := Nat.dist (r a.1 * c a.2) (r a.2 * c a.1)
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  let K := ∏ a ∈ pairs, Δ a
  have hK : 0 < K := by
    apply Finset.prod_pos
    intro a ha
    have hne : a.1 ≠ a.2 := (Finset.mem_offDiag.mp ha).2.2
    apply Nat.dist_pos_of_ne
    intro heq
    have hd : c a.1 ∣ r a.1 * c a.2 := by rw [heq]; exact dvd_mul_left _ _
    rcases (hprime a.1).dvd_mul.mp hd with hrdiv | hcdiv
    · exact Nat.not_dvd_of_pos_of_lt (hr a.1) (hlarge a.1 a.1) hrdiv
    · exact hne (hcinj ((Nat.prime_dvd_prime_iff_eq (hprime a.1) (hprime a.2)).mp hcdiv))

  refine ⟨c, K, hK, fun i => (hprime i).pos, ?_⟩
  intro s i j hij
  apply Nat.coprime_of_dvd
  intro p hp hi hj
  -- Cross multiplication cancels the common term involving K * s.
  have hpΔ : p ∣ Δ (i, j) := by
    have hd : Nat.dist (r i * (K * s * r j + c j)) (r j * (K * s * r i + c i)) = Δ (i, j) :=
      Nat.dist_eq_intro (by ring)
    rw [← hd]
    have h₁ := hj.mul_left (r i)
    have h₂ := hi.mul_left (r j)
    exact Nat.dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)
  have hijmem : (i, j) ∈ pairs :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
  have hpK : p ∣ K := hpΔ.trans (Finset.dvd_prod_of_mem Δ hijmem)
  have hpc (k : Fin n) (hk : p ∣ K * s * r k + c k) : p = c k :=
    (Nat.prime_dvd_prime_iff_eq hp (hprime k)).mp
      ((Nat.dvd_add_right ((hpK.mul_right s).mul_right (r k))).mp hk)
  exact hij (hcinj ((hpc i hi).symm.trans (hpc j hj)))

/-- Divisibility by the full product forces divisibility of each coefficient by its
own modulus, since every other summand contains that modulus. -/
theorem split_moduli {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (hm : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (y : ι → ℤ)
    (h : (∏ i, (m i : ℤ)) ∣ ∑ i, (∏ j ∈ Finset.univ.erase i, (m j : ℤ)) * y i) :
    ∀ i, (m i : ℤ) ∣ y i := by
  intro i
  let P (k : ι) := ∏ j ∈ Finset.univ.erase k, (m j : ℤ)
  have hc : IsCoprime (m i : ℤ) (P i) :=
    IsCoprime.prod_right fun j hj => (hm (Finset.ne_of_mem_erase hj).symm).isCoprime
  have hsum : (m i : ℤ) ∣ ∑ k, P k * y k :=
    (Finset.dvd_prod_of_mem (fun k => (m k : ℤ)) (Finset.mem_univ i)).trans h
  have hrest : (m i : ℤ) ∣ ∑ k ∈ Finset.univ.erase i, P k * y k := by
    apply Finset.dvd_sum
    intro k hk
    have hik : i ∈ Finset.univ.erase k :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hk).symm, Finset.mem_univ _⟩
    exact (Finset.dvd_prod_of_mem (fun j => (m j : ℤ)) hik).mul_right (y k)
  rw [← Finset.sum_erase_add _ (fun k => P k * y k) (Finset.mem_univ i)] at hsum
  exact hc.dvd_of_dvd_mul_left ((dvd_add_right hrest).mp hsum)

end HaarCube
