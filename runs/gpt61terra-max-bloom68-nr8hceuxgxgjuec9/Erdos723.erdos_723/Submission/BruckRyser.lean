import Submission.OddSimilitude
import Submission.PrimePlane

/-!
# Bruck--Ryser from the p-adic isotropic-half theorem

The all-odd-valuation obstruction and sum-of-two-squares consequence for
arbitrary finite projective planes. This is a known necessary condition and
is not a proof of the prime-power conjecture (Erdős 723).
-/

open Matrix Finset Module LinearMap Configuration
namespace LocalRecursion
open JointLattice JointLattice.Local
set_option maxRecDepth 512
set_option maxHeartbeats 1500000

section PadicMatrix
variable (p : ℕ) [Fact p.Prime]

/-- Gram matrix of the p-adic zero-sum lattice in its usual difference basis. -/
noncomputable def gramP (m : ℕ) : Matrix (T m) (T m) ℤ_[p] :=
  1 + Matrix.of (fun _ _ => 1)

lemma gramP_reduce (m : ℕ) : (gramP p m).map PadicInt.toZMod = gram p m := by
  classical
  ext i j
  simp [gramP, JointLattice.gram, Matrix.one_apply]

lemma isUnit_of_residue_ne_zero (a : ℤ_[p]) (h : PadicInt.toZMod a ≠ 0) : IsUnit a := by
  by_contra hu
  have hm : a ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal a).2 hu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  exact h hm

lemma gramP_unimodular {m : ℕ} (hpm : p ∣ m) : IsUnit (gramP p m).det := by
  apply isUnit_of_residue_ne_zero p
  have he := RingHom.map_det (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (gramP p m)
  change PadicInt.toZMod (gramP p m).det = ((gramP p m).map PadicInt.toZMod).det at he
  rw [gramP_reduce, gram_det p hpm] at he
  rw [he]
  exact one_ne_zero

/-- The zero-sum form of a projective plane is nonsplit in the relevant
rank. Hence a p-adic similitude with an odd-valuation scalar is impossible. -/
theorem no_odd_zero_sum_similitude {m k : ℕ}
    (hp4 : p % 4 = 3) (hpm : p ∣ m) (hm : Odd m)
    (n : ℤ_[p]) (hn : n ≠ 0) (hv : n.valuation = 2 * k + 1)
    (B : Matrix (T m) (T m) ℤ_[p])
    (hB : Bᵀ * gramP p m * B = n • gramP p m) : False := by
  classical
  have hcard : Fintype.card (T m) = m + m := by simp [T, I, Fintype.card_sum]
  obtain ⟨W, hW, hi⟩ := exists_isotropic_half_of_odd_similitude p m k hcard n hn hv
    (gramP p m) B (gramP_unimodular p hpm) hB
  have hi' : ∀ x ∈ W, ∀ y ∈ W, form p m x y = 0 := by
    simpa only [JointLattice.form, gramP_reduce] using hi
  have hlt := isotropic_dim_lt p hp4 hpm hm W hi'
  change Module.finrank (ZMod p) W < m at hlt
  omega

/-- Columns `e_i - e_none`, the p-adic zero-sum lattice basis. -/
noncomputable def deltaP (m : ℕ) : Matrix (O m) (T m) ℤ_[p] := fun i j =>
  match i with
  | none => -1
  | some k => if k = j then 1 else 0

noncomputable def allonesP (m : ℕ) : Matrix (O m) (O m) ℤ_[p] := Matrix.of fun _ _ => 1

lemma deltaP_gram (m : ℕ) : (deltaP p m)ᵀ * deltaP p m = gramP p m := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, deltaP]
  simp [gramP, Matrix.one_apply, eq_comm, add_comm]

lemma deltaP_allones (m : ℕ) : (deltaP p m)ᵀ * allonesP p m = 0 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option,
    deltaP, allonesP, Matrix.of_apply, Matrix.zero_apply]
  simp

noncomputable def inducedP {m : ℕ} (N : Matrix (O m) (O m) ℤ_[p]) :
    Matrix (T m) (T m) ℤ_[p] :=
  fun i j => N (some i) (some j) - N (some i) none

lemma deltaP_induced {m : ℕ} (N : Matrix (O m) (O m) ℤ_[p]) (c : ℤ_[p])
    (hcol : ∀ j : O m, ∑ i : O m, N i j = c) :
    N * deltaP p m = deltaP p m * inducedP p N := by
  classical
  ext i j
  cases i with
  | some i =>
    simp [Matrix.mul_apply, Fintype.sum_option, deltaP, inducedP, sub_eq_add_neg, add_comm]
  | none =>
    have hs : N none (some j) + ∑ k : T m, N (some k) (some j) =
        N none none + ∑ k : T m, N (some k) none := by
      simpa only [Fintype.sum_option] using (hcol (some j)).trans (hcol none).symm
    simp only [Matrix.mul_apply, Fintype.sum_option, deltaP, inducedP]
    simp only [mul_neg_one, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, one_mul,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    linear_combination hs

/-- Restriction of a constant-column-sum incidence-Gram factor to the
zero-sum lattice is a p-adic similitude. -/
theorem inducedP_similitude {m : ℕ} (n : ℤ_[p])
    (N : Matrix (O m) (O m) ℤ_[p]) (c : ℤ_[p])
    (hcol : ∀ j : O m, ∑ i : O m, N i j = c)
    (hgram : Nᵀ * N = n • (1 : Matrix (O m) (O m) ℤ_[p]) + allonesP p m) :
    (inducedP p N)ᵀ * gramP p m * inducedP p N = n • gramP p m := by
  classical
  have hDB : N * deltaP p m = deltaP p m * inducedP p N := deltaP_induced p N c hcol
  calc
    (inducedP p N)ᵀ * gramP p m * inducedP p N =
        (deltaP p m * inducedP p N)ᵀ * (deltaP p m * inducedP p N) := by
      rw [Matrix.transpose_mul, ← deltaP_gram]
      simp only [Matrix.mul_assoc]
    _ = (N * deltaP p m)ᵀ * (N * deltaP p m) := by rw [hDB]
    _ = (deltaP p m)ᵀ * (Nᵀ * N) * deltaP p m := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = (deltaP p m)ᵀ * (n • (1 : Matrix (O m) (O m) ℤ_[p]) + allonesP p m) * deltaP p m := by rw [hgram]
    _ = n • gramP p m := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
        deltaP_allones, Matrix.zero_mul, add_zero, Matrix.smul_mul, deltaP_gram]

end PadicMatrix

section Plane
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]
variable [ProjectivePlane P L]

/-- For a projective plane of order 1 or 2 mod 4, no prime 3 mod 4
has odd valuation in the order. -/
theorem no_plane_odd_valuation (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hn4 : ProjectivePlane.order P L % 4 = 1 ∨ ProjectivePlane.order P L % 4 = 2)
    (hodd : Odd (padicValNat p (ProjectivePlane.order P L))) : False := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let n : ℕ := ProjectivePlane.order P L
  have hn0 : n ≠ 0 := by
    have hh := ProjectivePlane.one_lt_order P L
    omega
  obtain ⟨k, hk⟩ := hodd.exists_bit1
  have hval : 1 ≤ padicValNat p n := by rw [hk]; omega
  have hpn : p ∣ n := dvd_of_one_le_padicValNat hval
  obtain ⟨m, hpm, hm, hcard⟩ := half_dimension_arithmetic n p hp hp4 hn4 hpn
  have hcP : Fintype.card P = Fintype.card (O m) := by
    rw [ProjectivePlane.card_points P L]
    change n ^ 2 + n + 1 = Fintype.card (O m)
    simp only [O, T, I, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    exact hcard
  have hcL : Fintype.card L = Fintype.card (O m) := by
    rw [ProjectivePlane.card_lines P L]
    change n ^ 2 + n + 1 = Fintype.card (O m)
    simp only [O, T, I, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    exact hcard
  let ep : O m ≃ P := Fintype.equivOfCardEq hcP.symm
  let el : O m ≃ L := Fintype.equivOfCardEq hcL.symm
  let inc := Erdos723IncidenceResearch.incidence (P := P) (L := L) ℤ_[p]
  let N : Matrix (O m) (O m) ℤ_[p] := inc.submatrix ep el
  have hcol : ∀ j : O m, ∑ i : O m, N i j = (n : ℤ_[p]) + 1 := by
    intro j
    have hs : (∑ i : O m, N i j) = ∑ q : P, inc q (el j) := by
      simpa [N, Matrix.submatrix_apply] using ep.sum_comp (fun q : P => inc q (el j))
    rw [hs]
    exact Erdos723IncidenceResearch.incidence_col_sum (P := P) (L := L) (R := ℤ_[p]) (el j)
  have hgram : Nᵀ * N = (n : ℤ_[p]) • (1 : Matrix (O m) (O m) ℤ_[p]) + allonesP p m := by
    ext i j
    have hsum : (Nᵀ * N) i j = ∑ q : P, inc q (el i) * inc q (el j) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simpa [N, Matrix.submatrix_apply] using ep.sum_comp (fun q : P => inc q (el i) * inc q (el j))
    rw [hsum]
    have hh := Erdos723IncidenceResearch.dual_gram_entry (P := P) (L := L) (R := ℤ_[p]) (el i) (el j)
    rw [Matrix.mul_apply] at hh
    simp only [Matrix.transpose_apply] at hh
    change (∑ q : P, inc q (el i) * inc q (el j)) = _ at hh
    rw [hh]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allonesP, Matrix.of_apply]
    by_cases h : i = j
    · subst j
      simp [n]
    · have hel : el i ≠ el j := fun he => h (el.injective he)
      simp [h, hel]
  have hv : (n : ℤ_[p]).valuation = 2 * k + 1 := by
    have h := PadicInt.valuation_coe (n : ℤ_[p])
    rw [PadicInt.coe_natCast, Padic.valuation_natCast, hk] at h
    exact_mod_cast h.symm
  have hn : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast hn0
  exact no_odd_zero_sum_similitude p hp4 hpm hm (n : ℤ_[p]) hn hv (inducedP p N)
    (inducedP_similitude p (n : ℤ_[p]) N ((n : ℤ_[p]) + 1) hcol hgram)

/-- Each prime 3 mod 4 has even p-adic valuation in the order. -/
theorem even_valuation (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hn4 : ProjectivePlane.order P L % 4 = 1 ∨ ProjectivePlane.order P L % 4 = 2) :
    Even (padicValNat p (ProjectivePlane.order P L)) := by
  by_contra h
  exact no_plane_odd_valuation p hp hp4 hn4 (Nat.not_even_iff_odd.mp h)

/-- Bruck--Ryser: the order is a sum of two natural-number squares. -/
theorem sum_two_squares
    (hn4 : ProjectivePlane.order P L % 4 = 1 ∨ ProjectivePlane.order P L % 4 = 2) :
    ∃ x y : ℕ, ProjectivePlane.order P L = x ^ 2 + y ^ 2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hmem hp4
  exact even_valuation p (Nat.prime_of_mem_primeFactors hmem) hp4 hn4
end Plane

/-- Explicit-structure interface matching the projective-plane specification. -/
theorem sum_two_squares_spec_interface :
    ∀ {P L : Type} (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ pp : ProjectivePlane P L,
      (pp.order % 4 = 1 ∨ pp.order % 4 = 2) →
      ∃ x y : ℕ, pp.order = x ^ 2 + y ^ 2 := by
  intro P L mem fp fl pp hn4
  let : Membership P L := mem
  let : Fintype P := fp
  let : Fintype L := fl
  let : ProjectivePlane P L := pp
  exact sum_two_squares (P := P) (L := L) hn4

/-- Explicit-structure all-odd-valuation statement. -/
theorem even_valuation_spec_interface :
    ∀ {P L : Type} (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ pp : ProjectivePlane P L, ∀ p : ℕ,
      p.Prime → p % 4 = 3 → (pp.order % 4 = 1 ∨ pp.order % 4 = 2) →
      Even (padicValNat p pp.order) := by
  intro P L mem fp fl pp p hp hp4 hn4
  let : Membership P L := mem
  let : Fintype P := fp
  let : Fintype L := fl
  let : ProjectivePlane P L := pp
  exact even_valuation (P := P) (L := L) p hp hp4 hn4
end LocalRecursion
