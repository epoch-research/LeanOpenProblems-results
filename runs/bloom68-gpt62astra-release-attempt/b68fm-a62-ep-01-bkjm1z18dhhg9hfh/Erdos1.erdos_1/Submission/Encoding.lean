import Submission.SmithData
import Submission.SlabStability
import Submission.RadixRow
import Submission.BinaryRow

/-! # From an integer slab-free lattice to distinct natural-number subset sums

Dilate its Smith radices until they have the form `q * r i + c i`, pairwise
coprime and differing from `2^(t-1) * r i` by only bounded offsets. The
complementary radix products then encode the slab and all the congruences in
one integer row. Expanding its entries into binary blocks costs only a fixed
factor in the determinant bound.
-/

namespace HaarCube

open Matrix Filter
open scoped Topology

/-- A bounded additive increase in the side of a fixed-dimensional box costs
at most a factor two in volume if the side is a sufficiently large power of two. -/
private theorem box_volume (n H : ℕ) : ∃ u : ℕ,
    (2 ^ u + H) ^ n ≤ 2 * (2 ^ u) ^ n := by
  have htop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hzero : Tendsto (fun u : ℕ => (H : ℝ) / 2 ^ u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hone : Tendsto (fun u : ℕ => (1 + (H : ℝ) / 2 ^ u) ^ n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hzero).pow n
  obtain ⟨u, hu⟩ := (hone.eventually_lt_const (by norm_num : (1 : ℝ) < 2)).exists
  refine ⟨u, ?_⟩
  have hx : (0 : ℝ) < 2 ^ u := by positivity
  have hfactor : 1 + (H : ℝ) / 2 ^ u = (2 ^ u + H) / 2 ^ u := by
    field_simp
  rw [hfactor, div_pow, div_lt_iff₀ (pow_pos hx n)] at hu
  exact_mod_cast hu.le

/-- Choose the binary block length and the common multiple `q = K*s`.
The margin `L` can be as large as desired, independent of the bound on volume. -/
private theorem scale_radices {n : ℕ} (r c : Fin n → ℕ) (hr : ∀ i, 0 < r i)
    (K : ℕ) (hK : 0 < K) (L : ℕ) : ∃ u s : ℕ,
    0 < K*s ∧ 2^(u+1) + L ≤ 2*(K*s) ∧ L ≤ K*s ∧
    (∏ i, (K*s*r i + c i)) ≤ 2 * (2^u)^n * ∏ i, r i := by
  let C := Finset.univ.sup c
  obtain ⟨u, hu⟩ := box_volume n (L + K + C)
  let X := 2^u
  let s := (X + L) / K + 1
  have hlo : X + L < K * s := Nat.lt_mul_div_succ _ hK
  have hhi : K * s ≤ X + L + K := by
    simpa [s, Nat.mul_add] using Nat.add_le_add_right (Nat.mul_div_le (X + L) K) K
  have hm (i : Fin n) : K*s*r i + c i ≤ (X + (L+K+C)) * r i := calc
    _ ≤ (X+L+K)*r i + C*r i := Nat.add_le_add (Nat.mul_le_mul_right (r i) hhi)
      ((Finset.le_sup (f := c) (Finset.mem_univ i)).trans (Nat.le_mul_of_pos_right C (hr i)))
    _ = _ := by ring
  refine ⟨u, s, (Nat.zero_le _).trans_lt hlo, ?_, (Nat.le_add_left L X).trans hlo.le, ?_⟩
  · rw [pow_succ]
    change X * 2 + L ≤ 2 * (K*s)
    calc
      _ ≤ 2 * (X + L) := by omega
      _ ≤ 2 * (K*s) := Nat.mul_le_mul_left _ hlo.le
  · calc
      _ ≤ ∏ i, (X + (L+K+C)) * r i := Finset.prod_le_prod' fun i _ => hm i
      _ = (X + (L+K+C))^n * ∏ i, r i := by simp [Finset.prod_mul_distrib]
      _ ≤ _ := Nat.mul_le_mul_right _ hu

/-- A slab-free integer lattice produces a finite sum-distinct set whose
normalized maximum is at most four times its normalized determinant. -/
theorem lattice_witness {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0)
    (hf : SlabFree M) : ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (S : A.powerset) => S.val.sum id).Injective ∧ N ≠ 0 ∧
      N * 2 ^ n ≤ 4 * M.det.natAbs * 2 ^ A.card := by
  classical
  obtain ⟨U, r, hr, hprod, hspan⟩ := smith_data M hM
  obtain ⟨c, K, hK, hc, hco⟩ := coprime_radices r hr
  obtain ⟨Ls, hst⟩ := slab_stability M hf U r c hr hspan
  let E := LinearMap.toMatrix' U.symm.toLinearMap
  obtain ⟨Le, hb⟩ := radix_bound E
  obtain ⟨u, s, hqs, hl, hle, hpr⟩ := scale_radices r c hr K hK (Ls+Le)
  let q := K*s
  let m := fun i => q*r i + c i
  have hml (i) : Le ≤ m i := le_trans (by omega : Le ≤ q)
    ((Nat.le_mul_of_pos_right q (hr i)).trans (Nat.le_add_right _ _))
  have hmp (i) : 0 < m i := Nat.add_pos_right _ (hc i)
  have hfree : RowFree (radixRow E m) (2^(u+1)) := by
    intro z hz hsum
    obtain ⟨k, hy, hs⟩ := radix_decode E m hmp (hco s) z hsum
    let w := fun i : Fin n => z (.inr i)
    have hy' (i : Fin n) : (U.symm w) i = ((q*r i+c i : ℕ) : ℤ) * k i := by
      have he : E *ᵥ w = U.symm w := LinearMap.toMatrix'_mulVec _ _
      rw [← he]
      exact hy i
    obtain ⟨hw, ha⟩ := hst q (2^(u+1)) hqs (by dsimp [q]; omega) w k (z (.inl ()))
      (fun i => hz (.inr i)) (hz (.inl ())) hy' hs
    funext i
    rcases i with ⟨⟩ | j
    · exact ha
    · exact congrFun hw j
  obtain ⟨N, A, hA, hi, hn, hcard, hN⟩ :=
    binary_witness (Nat.succ_pos u) _ hfree (hb m hml)
  refine ⟨N, A, hA, hi, hn, ?_⟩
  have hp : (∏ i, m i) ≤ 2*(2^u)^n * M.det.natAbs := by rwa [← hprod]
  have hcA : A.card = (1+n)*(u+1) := by simpa using hcard
  calc
    N * 2 ^ n ≤ (2^(u+1) * (2* ∏ i, m i)) * 2^n := Nat.mul_le_mul_right _ hN
    _ ≤ (2^(u+1) * (2 * (2*(2^u)^n * M.det.natAbs))) * 2^n := by gcongr
    _ = 4 * M.det.natAbs * 2 ^ A.card := by
      rw [hcA, Nat.mul_comm (1+n) (u+1), Nat.pow_mul, pow_add _ 1 n, pow_one,
        pow_succ 2 u, mul_pow]
      ring

end HaarCube
