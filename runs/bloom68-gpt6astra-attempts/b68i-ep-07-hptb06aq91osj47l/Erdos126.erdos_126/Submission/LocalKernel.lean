import Submission.Basic

/-!
# The local signed residue kernel

At each prime, normalize prime-free parts by a sign chosen at the first
nontrivial residue level.  Equal normalized residues give positive semidefinite
signed equality kernels.  Truncating each index independently gives the sharp
diagonal bound while preserving all negative off-diagonal entries.
-/

open scoped BigOperators Matrix

namespace Erdos126Proof
namespace LocalKernel

/-- At the prime `2`, the first nontrivial antipodal modulus is `4`. -/
def base (p : ℕ) : ℕ := if p = 2 then 1 else 0

def unitSign (p : ℕ) (u : ℤ) : ℤ :=
  residueSign ((p : ℤ) ^ (base p + 1)) u

lemma unitSign_sq (p : ℕ) (u : ℤ) : unitSign p u ^ 2 = 1 :=
  residueSign_sq _ _

lemma unit_no_antipode (p : ℕ) (hp : p.Prime) (u : ℤ)
    (hu : ¬ (p : ℤ) ∣ u) :
    ¬ Int.ModEq ((p : ℤ) ^ (base p + 1)) u (-u) := by
  by_cases h : p = 2
  · subst p
    simpa [base] using two_unit_no_antipode u hu
  · simpa [base, h] using odd_unit_no_antipode p hp h u hu

lemma modEq_pow_iff (p k : ℕ) (hp : p.Prime) (u v : ℤ)
    (hd : u - v ≠ 0) :
    Int.ModEq ((p : ℤ) ^ k) u v ↔ k ≤ padicValInt p (u - v) := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    exact ((padicValInt_dvd_iff k (u - v)).mp
      (Int.modEq_iff_dvd.mp h.symm)).resolve_left hd
  · intro h
    exact (Int.modEq_iff_dvd.mpr
      ((padicValInt_dvd_iff k (u - v)).mpr (Or.inr h))).symm

lemma modEq_sign_mul_iff (N s u v : ℤ) (hs : s ^ 2 = 1) :
    Int.ModEq N (s * u) (s * v) ↔ Int.ModEq N u v := by
  constructor
  · intro h
    have h' := h.mul_left s
    simpa only [← mul_assoc, ← sq, hs, one_mul] using h'
  · exact fun h => h.mul_left s

lemma unitSign_cases (p : ℕ) (u : ℤ) : unitSign p u = 1 ∨ unitSign p u = -1 := by
  unfold unitSign residueSign
  split_ifs <;> simp

lemma signed_modEq_imp (p : ℕ) (N u v : ℤ)
    (h : Int.ModEq N (unitSign p u * u) (unitSign p v * v)) :
    Int.ModEq N u v ∨ Int.ModEq N u (-v) := by
  rcases unitSign_cases p u with hu | hu <;>
    rcases unitSign_cases p v with hv | hv
  · exact Or.inl (by simpa [hu, hv] using h)
  · exact Or.inr (by simpa [hu, hv] using h)
  · exact Or.inr (by simpa [hu, hv] using h.neg)
  · exact Or.inl (by simpa [hu, hv] using h.neg)

def unitDiff (p : ℕ) (u v : ℤ) : ℤ :=
  (padicValInt p (u - v) : ℤ) - padicValInt p (u + v)

/-- The arithmetic content of the construction, before restoring the common
power of `p`.  Strictly negative differences select opposite signs, strictly
positive differences select equal signs, and the residue depth is `|d|`. -/
lemma unit_encoding (p : ℕ) (hp : p.Prime) (u v : ℤ)
    (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v)
    (hd : u - v ≠ 0) (hs : u + v ≠ 0) :
    (∀ k : ℕ,
      Int.ModEq ((p : ℤ) ^ (base p + k + 1))
        (unitSign p u * u) (unitSign p v * v) ↔ k < (unitDiff p u v).natAbs) ∧
    (unitDiff p u v < 0 → unitSign p u * unitSign p v = -1) ∧
    (0 < unitDiff p u v → unitSign p u * unitSign p v = 1) := by
  have hmin := unit_min_val_sub_add p hp u v hu hv hd hs
  change min (padicValInt p (u - v)) (padicValInt p (u + v)) = base p at hmin
  rcases lt_trichotomy (padicValInt p (u - v)) (padicValInt p (u + v)) with
    hlt | heq | hgt
  · have hb : padicValInt p (u - v) = base p := by omega
    have hmod : Int.ModEq ((p : ℤ) ^ (base p + 1)) u (-v) := by
      apply (modEq_pow_iff p (base p + 1) hp u (-v) (by simpa using hs)).mpr
      simpa only [sub_neg_eq_add] using (show base p + 1 ≤ padicValInt p (u + v) by omega)
    have hsign : unitSign p u = -unitSign p v :=
      residueSign_opposite _ u v (unit_no_antipode p hp v hv) hmod
    have habs : ((unitDiff p u v).natAbs : ℤ) =
        (padicValInt p (u + v) : ℤ) - padicValInt p (u - v) := by
      have hnonneg : 0 ≤ -unitDiff p u v := by dsimp [unitDiff]; omega
      have h := Int.natAbs_of_nonneg hnonneg
      rw [Int.natAbs_neg] at h
      exact h.trans (by simp only [unitDiff, neg_sub])
    refine ⟨?_, ?_, ?_⟩
    · intro k
      calc
        _ ↔ Int.ModEq ((p : ℤ) ^ (base p + k + 1)) u (-v) := by
          rw [hsign]
          simpa only [neg_mul, mul_neg, neg_neg] using
            modEq_sign_mul_iff ((p : ℤ) ^ (base p + k + 1))
              (-unitSign p v) u (-v) (by simpa using unitSign_sq p v)
        _ ↔ base p + k + 1 ≤ padicValInt p (u + v) := by
          simpa only [sub_neg_eq_add] using
            modEq_pow_iff p (base p + k + 1) hp u (-v) (by simpa using hs)
        _ ↔ k < (unitDiff p u v).natAbs := by omega
    · intro _
      rw [hsign, neg_mul, ← sq, unitSign_sq]
    · dsimp [unitDiff]
      omega
  · have hb : padicValInt p (u - v) = base p := by omega
    have hzero : unitDiff p u v = 0 := by simp [unitDiff, heq]
    refine ⟨?_, by simp [hzero], by simp [hzero]⟩
    intro k
    simp only [hzero, Int.natAbs_zero, Nat.not_lt_zero, iff_false]
    intro h
    rcases signed_modEq_imp p _ u v h with h | h
    · have := (modEq_pow_iff p (base p + k + 1) hp u v hd).mp h
      omega
    · have := (modEq_pow_iff p (base p + k + 1) hp u (-v)
        (by simpa using hs)).mp h
      simp only [sub_neg_eq_add] at this
      omega
  · have hb : padicValInt p (u + v) = base p := by omega
    have hmod : Int.ModEq ((p : ℤ) ^ (base p + 1)) u v :=
      (modEq_pow_iff p (base p + 1) hp u v hd).mpr (by omega)
    have hsign : unitSign p u = unitSign p v :=
      residueSign_eq_of_modEq _ u v hmod
    have habs : ((unitDiff p u v).natAbs : ℤ) = unitDiff p u v :=
      Int.natAbs_of_nonneg (by dsimp [unitDiff]; omega)
    refine ⟨?_, ?_, ?_⟩
    · intro k
      calc
        _ ↔ Int.ModEq ((p : ℤ) ^ (base p + k + 1)) u v := by
          rw [hsign]
          exact modEq_sign_mul_iff _ _ u v (unitSign_sq p v)
        _ ↔ base p + k + 1 ≤ padicValInt p (u - v) :=
          modEq_pow_iff p (base p + k + 1) hp u v hd
        _ ↔ k < (unitDiff p u v).natAbs := by dsimp [unitDiff] at habs ⊢; omega
    · dsimp [unitDiff]
      omega
    · intro _
      rw [hsign, ← sq, unitSign_sq]


/-- The sign is chosen once, not separately at each residue level. -/
def natSign (p a : ℕ) : ℤ := unitSign p (a.divMaxPow p : ℤ)

def label (p k a : ℕ) : ℕ × ℤ :=
  (padicValNat p a,
    (natSign p a * (a.divMaxPow p : ℤ)) % ((p : ℤ) ^ (base p + k + 1)))

lemma diff_comm (p a b : ℕ) : valuationDiff p a b = valuationDiff p b a := by
  by_cases h : a = b
  · subst b
    simp [valuationDiff]
  · have hval : padicValInt p ((a : ℤ) - b) = padicValInt p ((b : ℤ) - a) := by
      rw [← neg_sub (b : ℤ) (a : ℤ)]
      simp only [padicValInt, Int.natAbs_neg]
    simp [valuationDiff, h, Ne.symm h, hval, Nat.add_comm]

/-- Restoring the prime-power shell yields the labels used in the finite
matrix kernel.  This is asserted only for distinct positive inputs. -/
lemma nat_encoding (p : ℕ) (hp : p.Prime) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (∀ k : ℕ, label p k a = label p k b ↔ k < (valuationDiff p a b).natAbs) ∧
    (valuationDiff p a b < 0 → natSign p a * natSign p b = -1) ∧
    (0 < valuationDiff p a b → natSign p a * natSign p b = 1) := by
  have hd : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have hs : (a : ℤ) + b ≠ 0 := by positivity
  by_cases ht : padicValNat p a = padicValNat p b
  · obtain ⟨hau, hu⟩ := primeFreePart_spec p a hp (Nat.ne_of_gt ha)
    obtain ⟨hbv, hv⟩ := primeFreePart_spec p b hp (Nat.ne_of_gt hb)
    have hu0 : a.divMaxPow p ≠ 0 := by
      intro h
      rw [h, mul_zero] at hau
      omega
    have hv0 : b.divMaxPow p ≠ 0 := by
      intro h
      rw [h, mul_zero] at hbv
      omega
    have huv : a.divMaxPow p ≠ b.divMaxPow p := by
      intro h
      apply hab
      rw [← hau, ← hbv, ht, h]
    have hud : (a.divMaxPow p : ℤ) - b.divMaxPow p ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast huv)
    have hus : (a.divMaxPow p : ℤ) + b.divMaxPow p ≠ 0 := by
      have : 0 < a.divMaxPow p := Nat.pos_of_ne_zero hu0
      positivity
    have hai : (a : ℤ) = (p : ℤ) ^ padicValNat p a * (a.divMaxPow p : ℤ) := by
      exact_mod_cast hau.symm
    have hbi : (b : ℤ) = (p : ℤ) ^ padicValNat p a * (b.divMaxPow p : ℤ) := by
      rw [ht]
      exact_mod_cast hbv.symm
    have hdiff : valuationDiff p a b =
        unitDiff p (a.divMaxPow p : ℤ) (b.divMaxPow p : ℤ) := by
      have h := intVal_ratio_scale_cancel p hp ((p : ℤ) ^ padicValNat p a)
        (a.divMaxPow p : ℤ) (b.divMaxPow p : ℤ)
        (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hud hus
      rw [← hai, ← hbi] at h
      simpa only [valuationDiff, if_neg hab, unitDiff, ← Nat.cast_add,
        padicValInt.of_nat] using h
    obtain ⟨hlevel, hneg, hpos⟩ := unit_encoding p hp
      (a.divMaxPow p : ℤ) (b.divMaxPow p : ℤ)
      (by exact_mod_cast hu) (by exact_mod_cast hv) hud hus
    refine ⟨?_, ?_, ?_⟩
    · intro k
      simp only [label, Prod.mk.injEq, ht, true_and]
      rw [hdiff]
      exact hlevel k
    · simpa only [hdiff, natSign] using hneg
    · simpa only [hdiff, natSign] using hpos
  · have hc := different_shells_cancel p hp (a : ℤ) (b : ℤ)
      (by exact_mod_cast Nat.ne_of_gt ha) (by exact_mod_cast Nat.ne_of_gt hb)
      hs hd (by simpa only [padicValInt.of_nat] using ht)
    have hc' : padicValInt p ((a : ℤ) - b) = padicValNat p (a + b) := by
      simpa only [← Nat.cast_add, padicValInt.of_nat] using hc
    have hz : valuationDiff p a b = 0 := by simp [valuationDiff, hab, hc']
    refine ⟨?_, by simp [hz], by simp [hz]⟩
    intro k
    simp only [hz, Int.natAbs_zero, Nat.not_lt_zero, iff_false]
    intro h
    exact ht (congrArg (Prod.fst : ℕ × ℤ → ℕ) h)


section FiniteKernel

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- No diagonal value enters this maximum; for a singleton its value is zero. -/
def height (a : I → ℕ) (p : ℕ) (i : I) : ℕ :=
  (Finset.univ.erase i).sup (fun j => (-valuationDiff p (a i) (a j)).toNat)

lemma height_le_sup (a : I → ℕ) (p : ℕ) (i : I) :
    height a p i ≤ Finset.univ.sup (height a p) := Finset.le_sup (Finset.mem_univ i)

noncomputable def rawKernel (a : I → ℕ) (p : ℕ) : Matrix I I ℝ :=
  truncatedKernel (Finset.univ.sup (height a p)) (height a p)
    (fun i => (natSign p (a i) : ℝ)) (fun k i => label p k (a i))

lemma rawKernel_psd (a : I → ℕ) (p : ℕ) : (rawKernel a p).PosSemidef :=
  truncatedKernel_psd _ _ _ _

lemma rawKernel_diag (a : I → ℕ) (p : ℕ) (i : I) :
    rawKernel a p i i = (height a p i : ℝ) := by
  apply truncatedKernel_diag _ _ _ _ (height_le_sup a p)
  intro j
  exact_mod_cast unitSign_sq p ((a j).divMaxPow p)

lemma rawKernel_entry (a : I → ℕ) (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective a) (p : ℕ) (hp : p.Prime) (i j : I) (hij : i ≠ j) :
    rawKernel a p i j =
      (natSign p (a i) : ℝ) * (natSign p (a j) : ℝ) *
        (min (height a p i) (min (height a p j) (valuationDiff p (a i) (a j)).natAbs) : ℕ) := by
  apply truncatedKernel_entry_min _ _ _ _ (height_le_sup a p)
  intro k _
  exact (nat_encoding p hp (a i) (a j) (ha i) (ha j) (hinj.ne hij)).1 k

lemma neg_toNat_le_height (a : I → ℕ) (p : ℕ) (i j : I) (hij : i ≠ j) :
    (-valuationDiff p (a i) (a j)).toNat ≤ height a p i :=
  Finset.le_sup (f := fun j => (-valuationDiff p (a i) (a j)).toNat)
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

lemma rawKernel_of_neg (a : I → ℕ) (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective a) (p : ℕ) (hp : p.Prime)
    (i j : I) (hij : i ≠ j) (hneg : valuationDiff p (a i) (a j) < 0) :
    rawKernel a p i j = (valuationDiff p (a i) (a j) : ℝ) := by
  have habs : (valuationDiff p (a i) (a j)).natAbs =
      (-valuationDiff p (a i) (a j)).toNat := by omega
  have hi : (valuationDiff p (a i) (a j)).natAbs ≤ height a p i := by
    rw [habs]
    exact neg_toNat_le_height a p i j hij
  have hj : (valuationDiff p (a i) (a j)).natAbs ≤ height a p j := by
    rw [habs, diff_comm p (a i) (a j)]
    exact neg_toNat_le_height a p j i hij.symm
  have hsign : (natSign p (a i) : ℝ) * (natSign p (a j) : ℝ) = -1 := by
    exact_mod_cast (nat_encoding p hp (a i) (a j) (ha i) (ha j) (hinj.ne hij)).2.1 hneg
  have hcast : ((valuationDiff p (a i) (a j)).natAbs : ℝ) =
      -(valuationDiff p (a i) (a j) : ℝ) := by
    have h : ((valuationDiff p (a i) (a j)).natAbs : ℤ) =
        -valuationDiff p (a i) (a j) := by omega
    simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) h
  rw [rawKernel_entry a ha hinj p hp i j hij, hsign,
    min_eq_right hj, min_eq_right hi, hcast]
  ring

lemma rawKernel_of_nonneg (a : I → ℕ) (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective a) (p : ℕ) (hp : p.Prime)
    (i j : I) (hij : i ≠ j) (hpos : 0 ≤ valuationDiff p (a i) (a j)) :
    0 ≤ rawKernel a p i j ∧ rawKernel a p i j ≤ (valuationDiff p (a i) (a j) : ℝ) := by
  by_cases hz : valuationDiff p (a i) (a j) = 0
  · simp [rawKernel_entry a ha hinj p hp i j hij, hz]
  · have hlt : 0 < valuationDiff p (a i) (a j) := by omega
    have hsign : (natSign p (a i) : ℝ) * (natSign p (a j) : ℝ) = 1 := by
      exact_mod_cast (nat_encoding p hp (a i) (a j) (ha i) (ha j) (hinj.ne hij)).2.2 hlt
    rw [rawKernel_entry a ha hinj p hp i j hij, hsign, one_mul]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    calc
      _ ≤ ((valuationDiff p (a i) (a j)).natAbs : ℝ) := by
        exact_mod_cast (min_le_right (height a p i)
          (min (height a p j) (valuationDiff p (a i) (a j)).natAbs)).trans
          (min_le_right (height a p j) (valuationDiff p (a i) (a j)).natAbs)
      _ = _ := by
        simpa only [Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hpos)

/-- A bound on each negative entry bounds the scaled height, including empty
and singleton index types. -/
lemma height_scaled_le (a : I → ℕ) (p : ℕ) (r D : ℝ) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hbound : ∀ i j, i ≠ j → ((-valuationDiff p (a i) (a j)).toNat : ℝ) * r ≤ D)
    (i : I) : (height a p i : ℝ) * r ≤ D := by
  by_cases hz : height a p i = 0
  · simpa [hz] using hD
  · have hpos : 0 < height a p i := Nat.pos_of_ne_zero hz
    obtain ⟨j, hj, hle⟩ : ∃ j ∈ Finset.univ.erase i,
        height a p i ≤ (-valuationDiff p (a i) (a j)).toNat :=
      (Finset.le_sup_iff hpos).mp le_rfl
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hr).trans
      (hbound i j (Finset.mem_erase.mp hj).1.symm)

end FiniteKernel

end LocalKernel

open LocalKernel in
/-- The local positive semidefinite certificate.  Negative off-diagonal
weighted valuations are preserved exactly, nonnegative ones are decreased
without changing sign, and every diagonal is bounded by any uniform bound on
the negative off-diagonal weighted valuations. -/
theorem local_kernel_exists {I : Type*} [Fintype I]
    (a : I → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (p : ℕ) (hp : p.Prime) :
    ∃ K : Matrix I I ℝ,
      K.PosSemidef ∧
      (∀ i j, i ≠ j → weightedValuation p (a i) (a j) < 0 →
        K i j = weightedValuation p (a i) (a j)) ∧
      (∀ i j, i ≠ j → 0 ≤ weightedValuation p (a i) (a j) →
        0 ≤ K i j ∧ K i j ≤ weightedValuation p (a i) (a j)) ∧
      (∀ D : ℝ, 0 ≤ D →
        (∀ i j, i ≠ j → max (-weightedValuation p (a i) (a j)) 0 ≤ D) →
        ∀ i, K i i ≤ D) := by
  classical
  have hlog : 0 < Real.log (p : ℝ) := hp.log_pos
  refine ⟨Real.log (p : ℝ) • rawKernel a p,
    (rawKernel_psd a p).smul hlog.le, ?_, ?_, ?_⟩
  · intro i j hij hneg
    have hd : valuationDiff p (a i) (a j) < 0 := by
      have h : (valuationDiff p (a i) (a j) : ℝ) < 0 :=
        (mul_lt_mul_iff_of_pos_right hlog).mp (by simpa [weightedValuation] using hneg)
      exact_mod_cast h
    change Real.log (p : ℝ) * rawKernel a p i j = _
    rw [rawKernel_of_neg a ha hinj p hp i j hij hd, weightedValuation, mul_comm]
  · intro i j hij hnonneg
    have hd : 0 ≤ valuationDiff p (a i) (a j) := by
      have h : (0 : ℝ) ≤ (valuationDiff p (a i) (a j) : ℝ) :=
        (mul_nonneg_iff_of_pos_right hlog).mp hnonneg
      exact_mod_cast h
    obtain ⟨hzero, hle⟩ := rawKernel_of_nonneg a ha hinj p hp i j hij hd
    change 0 ≤ Real.log (p : ℝ) * rawKernel a p i j ∧
      Real.log (p : ℝ) * rawKernel a p i j ≤ _
    refine ⟨mul_nonneg hlog.le hzero, ?_⟩
    simpa only [weightedValuation, mul_comm] using mul_le_mul_of_nonneg_left hle hlog.le
  · intro D hD hbound i
    change Real.log (p : ℝ) * rawKernel a p i i ≤ D
    rw [rawKernel_diag, mul_comm]
    apply height_scaled_le a p (Real.log (p : ℝ)) D hlog.le hD ?_ i
    intro x y hxy
    by_cases hd : valuationDiff p (a x) (a y) ≤ 0
    · have hcast : ((-valuationDiff p (a x) (a y)).toNat : ℝ) =
          -(valuationDiff p (a x) (a y) : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using
          congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (neg_nonneg.mpr hd))
      rw [hcast, neg_mul]
      exact (le_max_left _ 0).trans (hbound x y hxy)
    · have hz : (-valuationDiff p (a x) (a y)).toNat = 0 := by omega
      simpa [hz] using hD

end Erdos126Proof
