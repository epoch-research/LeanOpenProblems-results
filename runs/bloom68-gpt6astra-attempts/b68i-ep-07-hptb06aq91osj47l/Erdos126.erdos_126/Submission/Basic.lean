import FormalConjecturesUtil

/-!
# Arithmetic and matrix infrastructure for Erdős 126

This module provides the valuation, logarithm, and finite Gram-matrix lemmas
used in the proof, together with the abstract finite `Configuration` to which
the moment and cardinality estimates apply.
-/

open scoped BigOperators Matrix

namespace Erdos126Proof


lemma primeFreePart_spec (p a : ℕ) (hp : p.Prime) (ha : a ≠ 0) :
    p ^ padicValNat p a * a.divMaxPow p = a ∧ ¬ p ∣ a.divMaxPow p :=
  ⟨Nat.pow_padicValNat_mul_divMaxPow p a, Nat.not_dvd_divMaxPow hp.one_lt ha⟩

lemma ratVal_nat_div (p a b : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValRat p ((a : ℚ) / b) = (a.factorization p : ℤ) - b.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast hb)]
  simp [Nat.factorization_def _ hp]

lemma sameResidue_iff (p k : ℕ) (hp : p.Prime) (u v : ℤ) (huv : u ≠ v) :
    (u : ZMod (p ^ k)) = (v : ZMod (p ^ k)) ↔ k ≤ padicValInt p (v - u) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow, padicValInt_dvd_iff]
  simp [sub_ne_zero.mpr huv.symm]

lemma log_nat_div (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.log ((a : ℝ) / b) =
      a.factorization.sum (fun p e => (e : ℝ) * Real.log p) -
      b.factorization.sum (fun p e => (e : ℝ) * Real.log p) := by
  rw [Real.log_div (by exact_mod_cast ha) (by exact_mod_cast hb),
    Real.log_nat_eq_sum_factorization, Real.log_nat_eq_sum_factorization]

lemma log_rat_reduced (q : ℚ) (hq : q ≠ 0) :
    Real.log |(q : ℝ)| =
      q.num.natAbs.factorization.sum (fun p e => (e : ℝ) * Real.log p) -
      q.den.factorization.sum (fun p e => (e : ℝ) * Real.log p) := by
  rw [Real.log_abs, Rat.cast_def, Real.log_div]
  · rw [← Real.log_abs, ← Int.cast_abs, ← Nat.cast_natAbs, Real.log_nat_eq_sum_factorization,
      Real.log_nat_eq_sum_factorization]
  · exact_mod_cast Rat.num_ne_zero.mpr hq
  · exact_mod_cast q.den_ne_zero

lemma intVal_add_eq_min (p : ℕ) (hp : p.Prime) (x y : ℤ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hval : padicValInt p x ≠ padicValInt p y) :
    padicValInt p (x + y) = min (padicValInt p x) (padicValInt p y) := by
  let : Fact p.Prime := ⟨hp⟩
  have hval' : padicValRat p (x : ℚ) ≠ padicValRat p (y : ℚ) := by
    simp only [padicValRat.of_int]
    exact_mod_cast hval
  have h := padicValRat.add_eq_min (p := p)
    (q := (x : ℚ)) (r := (y : ℚ))
    (by exact_mod_cast hxy) (by exact_mod_cast hx) (by exact_mod_cast hy) hval'
  rw [← Int.cast_add, padicValRat.of_int, padicValRat.of_int,
    padicValRat.of_int, ← Nat.cast_min] at h
  exact_mod_cast h

lemma different_shells_cancel (p : ℕ) (hp : p.Prime) (x y : ℤ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hadd : x + y ≠ 0) (hsub : x - y ≠ 0)
    (hval : padicValInt p x ≠ padicValInt p y) :
    padicValInt p (x - y) = padicValInt p (x + y) := by
  have hneg : padicValInt p (-y) = padicValInt p y := by simp [padicValInt]
  rw [sub_eq_add_neg, intVal_add_eq_min p hp x (-y) hx (neg_ne_zero.mpr hy)
    (by simpa [sub_eq_add_neg] using hsub) (by simpa [hneg] using hval),
    hneg, intVal_add_eq_min p hp x y hx hy hadd hval]

lemma odd_unit_no_antipode (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) : ¬ Int.ModEq (p : ℤ) u (-u) := by
  intro h
  have hd : (p : ℤ) ∣ 2 * u := by
    have hh := dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
    simpa [neg_sub, sub_neg_eq_add, two_mul] using hh
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd with h2 | hpu
  · apply hp2
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h2)
  · exact hu hpu

lemma two_unit_no_antipode (u : ℤ) (hu : ¬ (2 : ℤ) ∣ u) :
    ¬ Int.ModEq 4 u (-u) := by
  intro h
  have hd : (2 : ℤ) * 2 ∣ 2 * u := by
    have hh := dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
    simpa [neg_sub, sub_neg_eq_add, two_mul] using hh
  exact hu ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hd)

lemma two_unit_mod_two (u v : ℤ) (hu : ¬ (2 : ℤ) ∣ u) (hv : ¬ (2 : ℤ) ∣ v) :
    Int.ModEq 2 u v ∧ Int.ModEq 2 u (-v) := by
  rw [Int.dvd_iff_emod_eq_zero] at hu hv
  constructor <;> change _ % 2 = _ % 2 <;> omega


lemma not_both_div_sub_add (N u v : ℤ) (hu : ¬ Int.ModEq N u (-u)) :
    ¬ (N ∣ u - v ∧ N ∣ u + v) := by
  rintro ⟨hd, hs⟩
  have hsame : Int.ModEq N v u := Int.modEq_iff_dvd.mpr hd
  have hopp : Int.ModEq N (-v) u := Int.modEq_iff_dvd.mpr (by simpa using hs)
  exact hu (hopp.symm.trans hsame.neg)

lemma unit_min_val_sub_add (p : ℕ) (hp : p.Prime) (u v : ℤ)
    (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v)
    (hd : u - v ≠ 0) (hs : u + v ≠ 0) :
    min (padicValInt p (u - v)) (padicValInt p (u + v)) = if p = 2 then 1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    simp only [ite_true]
    obtain ⟨hmod, hnegmod⟩ := two_unit_mod_two u v hu hv
    have hdiv : (2 : ℤ) ∣ u - v := Int.modEq_iff_dvd.mp hmod.symm
    have hsum : (2 : ℤ) ∣ u + v := by
      simpa using Int.modEq_iff_dvd.mp hnegmod.symm
    have h1 : 1 ≤ padicValInt 2 (u - v) :=
      ((padicValInt_dvd_iff 1 (u - v)).mp (by simpa using hdiv)).resolve_left hd
    have h2 : 1 ≤ padicValInt 2 (u + v) :=
      ((padicValInt_dvd_iff 1 (u + v)).mp (by simpa using hsum)).resolve_left hs
    have hnot := not_both_div_sub_add 4 u v (two_unit_no_antipode u hu)
    have hnotval : ¬ (2 ≤ padicValInt 2 (u - v) ∧ 2 ≤ padicValInt 2 (u + v)) := by
      rintro ⟨hd2, hs2⟩
      apply hnot
      constructor
      · simpa using (padicValInt_dvd_iff 2 (u - v)).mpr (Or.inr hd2)
      · simpa using (padicValInt_dvd_iff 2 (u + v)).mpr (Or.inr hs2)
    omega
  · simp only [hp2, ite_false]
    have hnot := not_both_div_sub_add p u v (odd_unit_no_antipode p hp hp2 u hu)
    have hnotval : ¬ (1 ≤ padicValInt p (u - v) ∧ 1 ≤ padicValInt p (u + v)) := by
      rintro ⟨hd1, hs1⟩
      apply hnot
      constructor
      · simpa using (padicValInt_dvd_iff 1 (u - v)).mpr (Or.inr hd1)
      · simpa using (padicValInt_dvd_iff 1 (u + v)).mpr (Or.inr hs1)
    omega


lemma intVal_ratio_scale_cancel (p : ℕ) (hp : p.Prime) (t u v : ℤ)
    (ht : t ≠ 0) (hd : u - v ≠ 0) (hs : u + v ≠ 0) :
    (padicValInt p (t * u - t * v) : ℤ) - padicValInt p (t * u + t * v) =
      (padicValInt p (u - v) : ℤ) - padicValInt p (u + v) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← mul_sub, ← mul_add, padicValInt.mul ht hd, padicValInt.mul ht hs]
  push_cast
  ring

/-- A canonical integer sign, without quotients or a choice of class representatives. -/
def residueSign (N u : ℤ) : ℤ := if u % N < (-u) % N then 1 else -1

lemma residueSign_sq (N u : ℤ) : residueSign N u ^ 2 = 1 := by
  unfold residueSign
  split_ifs <;> norm_num

lemma residueSign_eq_of_modEq (N u v : ℤ) (h : Int.ModEq N u v) :
    residueSign N u = residueSign N v := by
  unfold residueSign
  rw [h.eq, h.neg.eq]

lemma residueSign_neg (N u : ℤ) (h : ¬ Int.ModEq N u (-u)) :
    residueSign N (-u) = -residueSign N u := by
  change u % N ≠ (-u) % N at h
  unfold residueSign
  simp only [neg_neg]
  split_ifs <;> omega

lemma residueSign_opposite (N u v : ℤ) (hv : ¬ Int.ModEq N v (-v))
    (h : Int.ModEq N u (-v)) : residueSign N u = -residueSign N v := by
  rw [residueSign_eq_of_modEq N u (-v) h, residueSign_neg N v hv]


lemma log_nat_eq_sum_over (a : ℕ) (S : Finset ℕ) (hS : a.primeFactors ⊆ S) :
    Real.log a = ∑ p ∈ S, (a.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_subset (by simpa using hS)
  intro p _ hp
  have hz : a.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [hz]

lemma partial_log_factorization_le (a : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, (a.factorization p : ℝ) * Real.log p) ≤ Real.log a := by
  rw [log_nat_eq_sum_over a (S ∪ a.primeFactors) Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p _ _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma valuation_log_sum_le_log_div (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Finset ℕ) (hbS : b.primeFactors ⊆ S) :
    (∑ p ∈ S, ((a.factorization p : ℝ) - (b.factorization p : ℝ)) * Real.log p)
      ≤ Real.log ((a : ℝ) / b) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [← log_nat_eq_sum_over b S hbS,
    Real.log_div (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact sub_le_sub_right (partial_log_factorization_le a S) _


section Matrices
variable {I C : Type*} [Fintype I] [Fintype C]

lemma real_gram_psd (B : Matrix C I ℝ) : (B.transpose * B).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self B

omit [Fintype I] in
lemma real_gram_entry (B : Matrix C I ℝ) (i j : I) :
    (B.transpose * B) i j = ∑ c, B c i * B c j := rfl

lemma real_gram_trace_mul_nonneg (B : Matrix C I ℝ) (A : Matrix I I ℝ)
    (hA : A.PosSemidef) : 0 ≤ ((B.transpose * B) * A).trace := by
  have h := (hA.mul_mul_conjTranspose_same B).trace_nonneg
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.trace_mul_cycle B A B.transpose] using h

omit [Fintype I] in
lemma real_gram_entry_sq_le (B : Matrix C I ℝ) (i j : I) :
    ((B.transpose * B) i j) ^ 2 ≤
      (B.transpose * B) i i * (B.transpose * B) j j := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => B c i) (fun c => B c j)

lemma real_gram_trace_sq_le (B : Matrix C I ℝ) :
    ((B.transpose * B) * (B.transpose * B)).trace ≤ (B.transpose * B).trace ^ 2 := by
  let K := B.transpose * B
  have hsym : ∀ i j, K i j = K j i := by
    intro i j
    simp only [K, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro c _
    ring
  change (K * K).trace ≤ K.trace ^ 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [← hsym i j]
  exact (by simpa only [sq] using real_gram_entry_sq_le B i j)

lemma psd_exists_real_gram (A : Matrix I I ℝ) (hA : A.PosSemidef) :
    ∃ (m : ℕ) (B : Matrix (Fin m) I ℝ), A = B.transpose * B := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  refine ⟨m, v, ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial]
  rfl

lemma psd_trace_mul_nonneg (A L : Matrix I I ℝ) (hA : A.PosSemidef) (hL : L.PosSemidef) :
    0 ≤ (A * L).trace := by
  obtain ⟨m, B, rfl⟩ := psd_exists_real_gram A hA
  exact real_gram_trace_mul_nonneg B L hL

lemma psd_trace_sq_le (A : Matrix I I ℝ) (hA : A.PosSemidef) :
    (A * A).trace ≤ A.trace ^ 2 := by
  obtain ⟨m, B, rfl⟩ := psd_exists_real_gram A hA
  exact real_gram_trace_sq_le B

lemma hermitian_trace_mul_self [DecidableEq I] (A : Matrix I I ℝ) (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
  classical
  conv_lhs => rw [hA.spectral_theorem, ← map_mul]
  simp only [Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, sq]


lemma hermitian_trace_sq_le_rank_mul (A : Matrix I I ℝ) (hA : A.IsHermitian) :
    A.trace ^ 2 ≤ (A.rank : ℝ) * (A * A).trace := by
  classical
  rw [hA.trace_eq_sum_eigenvalues, hA.rank_eq_card_non_zero_eigs,
    hermitian_trace_mul_self A hA]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => if hA.eigenvalues i ≠ 0 then (1 : ℝ) else 0) hA.eigenvalues
  have he : ∀ i, (if hA.eigenvalues i ≠ 0 then (1 : ℝ) else 0) * hA.eigenvalues i =
      hA.eigenvalues i := by
    intro i
    split_ifs with hzero <;> simp_all
  have hf : ∀ i, (if hA.eigenvalues i ≠ 0 then (1 : ℝ) else 0) ^ 2 =
      (if hA.eigenvalues i ≠ 0 then (1 : ℝ) else 0) := by
    intro i
    split_ifs <;> norm_num
  simp only [he, hf, Finset.sum_boole, Fintype.card_subtype] at h ⊢
  exact h


-- A residue-level signed class kernel needs only this elementary incidence lemma.
def keyIncidence [DecidableEq C] (label : I → C) (sign : I → ℝ) : Matrix C I ℝ :=
  fun c i => if label i = c then sign i else 0

omit [Fintype I] in
lemma keyIncidence_entry [DecidableEq C] (label : I → C) (sign : I → ℝ) (i j : I) :
    ((keyIncidence label sign).transpose * keyIncidence label sign) i j =
      if label i = label j then sign i * sign j else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, keyIncidence]
  rw [Finset.sum_eq_single (label i)]
  · by_cases h : label i = label j <;> simp [h, eq_comm]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

end Matrices

section TruncatedKeys
variable {I β : Type*} [Fintype I] [DecidableEq β]

/-- The label type may be infinite: use only the finitely many observed labels. -/
def equalityKernel (label : I → β) (weight : I → ℝ) : Matrix I I ℝ :=
  fun i j => if label i = label j then weight i * weight j else 0

lemma equalityKernel_psd (label : I → β) (weight : I → ℝ) :
    (equalityKernel label weight).PosSemidef := by
  classical
  let label' : I → {b // b ∈ Finset.univ.image label} :=
    fun i => ⟨label i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  convert real_gram_psd (keyIncidence label' weight) using 1
  ext i j
  rw [keyIncidence_entry]
  simp [equalityKernel, label']

/-- At level `k`, retain index `i` only when `k < height i`.
There is no nesting assumption: PSD follows for arbitrary finite partitions at each level. -/
def truncatedKernel (D : ℕ) (height : I → ℕ) (sign : I → ℝ) (label : ℕ → I → β) :
    Matrix I I ℝ :=
  ∑ k ∈ Finset.range D, equalityKernel (label k) (fun i => if k < height i then sign i else 0)

lemma truncatedKernel_psd (D : ℕ) (height : I → ℕ) (sign : I → ℝ) (label : ℕ → I → β) :
    (truncatedKernel D height sign label).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun k _ => equalityKernel_psd _ _)

omit [Fintype I] in
lemma truncatedKernel_entry (D : ℕ) (height : I → ℕ) (sign : I → ℝ)
    (label : ℕ → I → β) (i j : I) :
    truncatedKernel D height sign label i j =
      sign i * sign j * (((Finset.range D).filter
        (fun k => k < height i ∧ k < height j ∧ label k i = label k j)).card : ℝ) := by
  classical
  simp only [truncatedKernel, Matrix.sum_apply, equalityKernel]
  calc
    _ = ∑ k ∈ Finset.range D,
        (if k < height i ∧ k < height j ∧ label k i = label k j
          then sign i * sign j else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp_all
    _ = sign i * sign j * ∑ k ∈ Finset.range D,
        (if k < height i ∧ k < height j ∧ label k i = label k j then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    _ = _ := by rw [Finset.sum_boole]

omit [Fintype I] in
lemma truncatedKernel_diag (D : ℕ) (height : I → ℕ) (sign : I → ℝ)
    (label : ℕ → I → β) (hD : ∀ i, height i ≤ D) (hsign : ∀ i, sign i ^ 2 = 1) (i : I) :
    truncatedKernel D height sign label i i = height i := by
  classical
  rw [truncatedKernel_entry]
  have hset : (Finset.range D).filter
      (fun k => k < height i ∧ k < height i ∧ label k i = label k i) =
      Finset.range (height i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, and_self, and_true]
    have := hD i
    omega
  rw [hset, Finset.card_range, ← sq, hsign, one_mul]

omit [Fintype I] in
lemma truncatedKernel_entry_min (D : ℕ) (height : I → ℕ) (sign : I → ℝ)
    (label : ℕ → I → β) (hD : ∀ i, height i ≤ D) (i j : I) (depth : ℕ)
    (hdepth : ∀ k < D, label k i = label k j ↔ k < depth) :
    truncatedKernel D height sign label i j =
      sign i * sign j * (min (height i) (min (height j) depth) : ℕ) := by
  classical
  rw [truncatedKernel_entry]
  congr 2
  have hset : (Finset.range D).filter
      (fun k => k < height i ∧ k < height j ∧ label k i = label k j) =
      Finset.range (min (height i) (min (height j) depth)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    have := hD i
    by_cases hk : k < D
    · rw [hdepth k hk]
      omega
    · constructor
      · intro h
        exact (hk h.1).elim
      · intro h
        exact (hk (lt_of_lt_of_le h.1 (hD i))).elim
  rw [hset, Finset.card_range]

end TruncatedKeys




/-- The valuation of the signed Cayley ratio, with a zero diagonal. -/
def valuationDiff (p a b : ℕ) : ℤ :=
  if a = b then 0 else
    (padicValInt p ((a : ℤ) - b) : ℤ) - padicValNat p (a + b)

noncomputable def weightedValuation (p a b : ℕ) : ℝ :=
  (valuationDiff p a b : ℝ) * Real.log p

def cayleyRatio (a b : ℕ) : ℚ := ((a : ℚ) - b) / ((a : ℚ) + b)

noncomputable def denominatorDistance (a b : ℕ) : ℝ := Real.log (cayleyRatio a b).den

/-- Finite matrix and distance data for the cardinality argument. -/
structure Configuration (I P : Type*) [Fintype I] [Fintype P] where
  distance : I → I → ℝ
  valuation : P → I → I → ℝ
  kernel : P → Matrix I I ℝ
  gap : ℝ
  gap_pos : 0 < gap
  distance_self : ∀ i, distance i i = 0
  distance_comm : ∀ i j, distance i j = distance j i
  gap_le_distance : ∀ i j, i ≠ j → gap ≤ distance i j
  triangle : ∀ i j k, distance i k ≤ distance i j + distance j k + gap
  distance_eq_sum : ∀ i j, distance i j = ∑ p, max (-valuation p i j) 0
  valuation_sum_neg : ∀ i j, i ≠ j → (∑ p, valuation p i j) < 0
  local_trans : ∀ p x y z, x ≠ y → x ≠ z → y ≠ z →
    valuation p x y < 0 → valuation p x z < 0 →
    min (-valuation p x y) (-valuation p x z) ≤ valuation p y z
  kernel_psd : ∀ p, (kernel p).PosSemidef
  kernel_of_neg : ∀ p i j, i ≠ j → valuation p i j < 0 →
    kernel p i j = valuation p i j
  kernel_of_nonneg : ∀ p i j, i ≠ j → 0 ≤ valuation p i j →
    0 ≤ kernel p i j ∧ kernel p i j ≤ valuation p i j
  kernel_diag_le : ∀ p (D : ℝ), 0 ≤ D →
    (∀ i j, i ≠ j → max (-valuation p i j) 0 ≤ D) →
    ∀ i, kernel p i i ≤ D

namespace Configuration
variable {I P : Type*} [Fintype I] [Fintype P]

lemma distance_nonneg (C : Configuration I P) (i j : I) : 0 ≤ C.distance i j := by
  rw [C.distance_eq_sum]
  exact Finset.sum_nonneg (fun p _ => le_max_right _ _)

def moment (C : Configuration I P) : ℝ := ∑ i, ∑ j, C.distance i j ^ 2

end Configuration
end Erdos126Proof
