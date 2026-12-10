import Submission.PartitionLayer
import Submission.ValuationLayers
import Submission.ArithmeticMatching

/-!
# A quadratic prime-support bound for pair sums

At each prime, the fibers of the valuation and signed prime-power residue form
laminar partitions. Eligible mixed fibers, weighted by the logarithm of the
prime and divided by their cardinality, realize the arithmetic cancellation
kernel. The signed kernel is strictly negative off the diagonal, so the
abstract signed-laminar bound gives the quadratic cardinality estimate.
-/

open scoped BigOperators NNReal

namespace PadicClique

noncomputable section

/-- The key at a prime-power level retains both valuation and signed residue. -/
def key (p k n : ℕ) : ℕ × ℤ :=
  (padicValNat p n, ValuationLayers.signedResidue p k n)

/-- Levels above the baseline valuation, including the correction at `2`. -/
def eligible (p k n : ℕ) : Prop :=
  padicValNat p n + (if p = 2 then 1 else 0) < k

instance decidableEligible (p k n : ℕ) : Decidable (eligible p k n) := by
  unfold eligible
  infer_instance

lemma eligible_congr {p k a b : ℕ} (h : key p k a = key p k b) :
    eligible p k a ↔ eligible p k b := by
  have hv := congrArg Prod.fst h
  change padicValNat p a = padicValNat p b at hv
  simp only [eligible, hv]

lemma key_refines {p k l a b : ℕ} (hkl : k ≤ l) (h : key p l a = key p l b) :
    key p k a = key p k b := by
  have hv := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  exact Prod.ext hv (ValuationLayers.signedResidue_eq_of_le hkl hr)

/-- Counting opposite-color layers gives exactly the cancellation above the
baseline. The cutoff need only bound the valuation of the sum. -/
theorem cancellation_layers_eq (D p a b : ℕ) (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hD : padicValNat p (a + b) ≤ D) :
    (∑ k : Fin (D + 1), if eligible p k.val a ∧ key p k.val a = key p k.val b ∧
      PrimeSumBound.color p a ≠ PrimeSumBound.color p b then (1 : ℝ) else 0) =
      (padicValNat p (a + b) : ℝ) - (ValuationLayers.baseline p a b : ℝ) := by
  by_cases hv : padicValNat p a = padicValNat p b
  · by_cases hc : PrimeSumBound.color p a = PrimeSumBound.color p b
    · have hs := ValuationLayers.valuation_add_eq_baseline_of_color_eq hp ha hb hc
      simp [hc, hs]
    · calc
        _ = ∑ k : Fin (D + 1), if ValuationLayers.baseline p a b < k.val ∧
            k.val ≤ padicValNat p (a + b) then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          simp [eligible, key, hv, hc,
            ValuationLayers.baseline_eq_of_valuation_eq hv,
            ValuationLayers.signedResidue_eq_iff_le_valuation_add hp hc]
        _ = _ := ValuationLayers.sum_layers_eq_sub
          (ValuationLayers.baseline_le_valuation_add hp ha hb) hD
  · simp [key, hv, ValuationLayers.valuation_add_eq_min_of_ne hp ha hb hv,
      ValuationLayers.baseline_eq_min_of_ne hv]

private lemma signVal_mul_of_ne {s t : Bool} (h : s ≠ t) :
    SignedLaminar.signVal s * SignedLaminar.signVal t = -1 := by
  cases s <;> cases t <;> simp_all [SignedLaminar.signVal]

/-- The raw signed layers are bounded by the difference between the valuations
of the distance and the sum. No bound on the distance valuation is required. -/
theorem signed_layers_le (D p a b : ℕ) (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hD : padicValNat p (a + b) ≤ D) :
    (∑ k : Fin (D + 1), if eligible p k.val a ∧ key p k.val a = key p k.val b
      then SignedLaminar.signVal (PrimeSumBound.color p a) *
        SignedLaminar.signVal (PrimeSumBound.color p b) else 0) ≤
      (padicValNat p (Nat.dist a b) : ℝ) - (padicValNat p (a + b) : ℝ) := by
  by_cases hv : padicValNat p a = padicValNat p b
  · have hbase := ValuationLayers.baseline_le_valuation_dist hp ha hb hab
    by_cases hc : PrimeSumBound.color p a = PrimeSumBound.color p b
    · calc
        _ = ∑ k : Fin (D + 1), if ValuationLayers.baseline p a b < k.val ∧
            k.val ≤ padicValNat p (Nat.dist a b) then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          simp [eligible, key, hv, hc,
            ValuationLayers.baseline_eq_of_valuation_eq hv,
            ValuationLayers.signedResidue_eq_iff_le_valuation_dist hp hab hc]
        _ ≤ (padicValNat p (Nat.dist a b) : ℝ) -
            (ValuationLayers.baseline p a b : ℝ) :=
          ValuationLayers.sum_layers_le_sub D hbase
        _ = _ := by
          rw [ValuationLayers.valuation_add_eq_baseline_of_color_eq hp ha hb hc]
    · calc
        _ = -(∑ k : Fin (D + 1), if eligible p k.val a ∧
            key p k.val a = key p k.val b ∧
            PrimeSumBound.color p a ≠ PrimeSumBound.color p b then (1 : ℝ) else 0) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro k _
          simp only [ne_eq, hc, not_false_eq_true, and_true, signVal_mul_of_ne hc]
          split_ifs <;> norm_num
        _ = -((padicValNat p (a + b) : ℝ) -
            (ValuationLayers.baseline p a b : ℝ)) := by
          rw [cancellation_layers_eq D p a b hp ha hb hD]
        _ ≤ _ := by
          have hbase' : (ValuationLayers.baseline p a b : ℝ) ≤
              (padicValNat p (Nat.dist a b) : ℝ) := by exact_mod_cast hbase
          linarith only [hbase']
  · simp [key, hv, ValuationLayers.valuation_add_eq_min_of_ne hp ha hb hv,
      ValuationLayers.valuation_dist_eq_min_of_ne hp ha hb hv]

/-- Agreement of the natural baseline with the real-valued excess used by
`ArithmeticMatching`. -/
lemma E_eq_sub_baseline {V : Type*} (p : ℕ) (a : V → ℕ) (i j : V) :
    ArithmeticMatching.E p a i j = (padicValNat p (a i + a j) : ℝ) -
      (ValuationLayers.baseline p (a i) (a j) : ℝ) := by
  by_cases h : p = 2 ∧ padicValNat p (a i) = padicValNat p (a j)
  · simp [ArithmeticMatching.E, ArithmeticMatching.v, ValuationLayers.baseline, h]
    ring
  · simp [ArithmeticMatching.E, ArithmeticMatching.v, ValuationLayers.baseline, h]

/-- The logarithm of a prime, packaged as a nonnegative weight. -/
def logWeight (p : ℕ) (hp : p.Prime) : ℝ≥0 :=
  ⟨Real.log (p : ℝ), Real.log_nonneg (by exact_mod_cast hp.one_le)⟩

/-- The sign of a vertex is fixed within each prime family. -/
def sgn {V : Type*} (a : V → ℕ) (p : ℕ) (i : V) : Bool :=
  PrimeSumBound.color p (a i)

section Blocks

variable {V : Type*} [Fintype V]

/-- Every anchor indexes its whole key fiber; duplicate blocks are allowed. -/
def block (a : V → ℕ) (D p : ℕ) (b : Fin (D + 1) × V) : Finset V :=
  PartitionLayer.fiber (fun i => key p b.1.val (a i)) b.2

/-- Division by fiber size makes all anchors of a mixed eligible fiber have
total weight `log p`. -/
def weight (a : V → ℕ) (D p : ℕ) (hp : p.Prime) (b : Fin (D + 1) × V) : ℝ :=
  PartitionLayer.weight (fun i => key p b.1.val (a i)) (sgn a p)
    (fun i => eligible p b.1.val (a i)) (logWeight p hp) b.2

theorem block_laminar (a : V → ℕ) (D p : ℕ) (b c : Fin (D + 1) × V) :
    block a D p b ⊆ block a D p c ∨ block a D p c ⊆ block a D p b ∨
      Disjoint (block a D p b) (block a D p c) := by
  rcases le_total b.1.val c.1.val with h | h
  · exact PartitionLayer.fiber_laminar_of_refinement _ _
      (fun _ _ heq => key_refines h heq) b.2 c.2
  · have hlam := PartitionLayer.fiber_laminar_of_refinement
      (fun i => key p c.1.val (a i)) (fun i => key p b.1.val (a i))
      (fun _ _ heq => key_refines h heq) c.2 b.2
    rcases hlam with hsub | hsub | hdisj
    · exact Or.inr (Or.inl hsub)
    · exact Or.inl hsub
    · exact Or.inr (Or.inr hdisj.symm)

theorem weight_nonneg (a : V → ℕ) (D p : ℕ) (hp : p.Prime)
    (b : Fin (D + 1) × V) : 0 ≤ weight a D p hp b :=
  PartitionLayer.weight_nonneg _ _ _ _ _

theorem weight_mixed (a : V → ℕ) (D p : ℕ) (hp : p.Prime)
    (b : Fin (D + 1) × V) (hw : 0 < weight a D p hp b) :
    (∃ i ∈ block a D p b, sgn a p i = true) ∧
      (∃ j ∈ block a D p b, sgn a p j = false) :=
  PartitionLayer.mixed_of_weight_pos _ _ _ _ hw

/-- A finite cutoff containing every valuation of a pair sum in the support. -/
def cutoff (S : Finset ℕ) (a : V → ℕ) : ℕ :=
  S.sup (fun p => Finset.univ.sup (fun i =>
    Finset.univ.sup (fun j => padicValNat p (a i + a j))))

lemma valuation_add_le_cutoff (S : Finset ℕ) (a : V → ℕ)
    {p : ℕ} (hp : p ∈ S) (i j : V) : padicValNat p (a i + a j) ≤ cutoff S a := by
  unfold cutoff
  exact Finset.le_sup_of_le hp (Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup (f := fun j => padicValNat p (a i + a j)) (Finset.mem_univ j)))

variable [DecidableEq V]

/-- A prime family's half unsigned-minus-signed kernel is its cancellation
excess, weighted by `log p`. -/
theorem cancellation_family_eq (a : V → ℕ) (D p : ℕ) (hp : p.Prime) (i j : V)
    (hi : a i ≠ 0) (hj : a j ≠ 0) (hD : padicValNat p (a i + a j) ≤ D) :
    ((∑ b, weight a D p hp b * SignedLaminar.indicator (block a D p b) i *
        SignedLaminar.indicator (block a D p b) j) -
      (∑ b, weight a D p hp b * SignedLaminar.signedIndicator (sgn a p) (block a D p b) i *
        SignedLaminar.signedIndicator (sgn a p) (block a D p b) j)) / 2 =
      Real.log (p : ℝ) * ((padicValNat p (a i + a j) : ℝ) -
        (ValuationLayers.baseline p (a i) (a j) : ℝ)) := by
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  calc
    _ = ∑ k : Fin (D + 1), Real.log (p : ℝ) *
        (if eligible p k.val (a i) ∧ key p k.val (a i) = key p k.val (a j) ∧
          PrimeSumBound.color p (a i) ≠ PrimeSumBound.color p (a j) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      exact PartitionLayer.half_unsigned_sub_signed_eq
        (fun x => key p k.val (a x)) (sgn a p) (fun x => eligible p k.val (a x))
        (logWeight p hp) (fun _ _ heq => eligible_congr heq) i j
    _ = _ := by
      rw [← Finset.mul_sum, cancellation_layers_eq D p (a i) (a j) hp hi hj hD]

/-- Removing one-sided fibers only decreases the signed kernel. -/
theorem signed_family_le (a : V → ℕ) (D p : ℕ) (hp : p.Prime) (i j : V)
    (hi : a i ≠ 0) (hj : a j ≠ 0) (hij : a i ≠ a j)
    (hD : padicValNat p (a i + a j) ≤ D) :
    (∑ b, weight a D p hp b * SignedLaminar.signedIndicator (sgn a p) (block a D p b) i *
      SignedLaminar.signedIndicator (sgn a p) (block a D p b) j) ≤
      Real.log (p : ℝ) * ((padicValNat p (Nat.dist (a i) (a j)) : ℝ) -
        (padicValNat p (a i + a j) : ℝ)) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ k : Fin (D + 1), Real.log (p : ℝ) *
        (if eligible p k.val (a i) ∧ key p k.val (a i) = key p k.val (a j)
          then SignedLaminar.signVal (PrimeSumBound.color p (a i)) *
            SignedLaminar.signVal (PrimeSumBound.color p (a j)) else 0) := by
      apply Finset.sum_le_sum
      intro k _
      exact PartitionLayer.signed_kernel_le
        (fun x => key p k.val (a x)) (sgn a p) (fun x => eligible p k.val (a x))
        (logWeight p hp) (fun _ _ heq => eligible_congr heq) i j
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (signed_layers_le D p (a i) (a j) hp hi hj hij hD)
        (logWeight p hp).property

end Blocks

section Kernels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The assembled opposite-sign kernel is exactly the arithmetic cancellation
kernel, including on the diagonal. -/
theorem C_eq_cancelKernel (S : Finset ℕ) (a : V → ℕ) (ha : ∀ i, 0 < a i)
    (hprime : ∀ p ∈ S, p.Prime) (D : ℕ)
    (hD : ∀ p ∈ S, ∀ i j, padicValNat p (a i + a j) ≤ D) (i j : V) :
    SignedLaminar.C (fun p : S => block a D p.val) (fun p : S => sgn a p.val)
      (fun p : S => weight a D p.val (hprime p.val p.property)) i j =
      ArithmeticMatching.cancelKernel S a i j := by
  unfold SignedLaminar.C SignedLaminar.U SignedLaminar.K
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  calc
    _ = ∑ p : S, Real.log (p.val : ℝ) * ArithmeticMatching.E p.val a i j := by
      apply Finset.sum_congr rfl
      intro p _
      rw [E_eq_sub_baseline]
      exact cancellation_family_eq a D p.val (hprime p.val p.property) i j
        (ha i).ne' (ha j).ne' (hD p.val p.property i j)
    _ = _ := Finset.sum_coe_sort S
      (fun p => Real.log (p : ℝ) * ArithmeticMatching.E p a i j)

/-- The assembled signed kernel is bounded by the logarithm of distance minus
the logarithm of sum. -/
theorem K_le_log_dist_sub_log_add (S : Finset ℕ) (a : V → ℕ)
    (hinj : Function.Injective a) (ha : ∀ i, 0 < a i)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) (D : ℕ)
    (hD : ∀ p ∈ S, ∀ i j, padicValNat p (a i + a j) ≤ D)
    (i j : V) (hij : i ≠ j) :
    SignedLaminar.K (fun p : S => block a D p.val) (fun p : S => sgn a p.val)
      (fun p : S => weight a D p.val (hprime p.val p.property)) i j ≤
      Real.log (Nat.dist (a i) (a j) : ℝ) - Real.log ((a i + a j : ℕ) : ℝ) := by
  unfold SignedLaminar.K
  calc
    _ ≤ ∑ p : S, Real.log (p.val : ℝ) *
        ((padicValNat p.val (Nat.dist (a i) (a j)) : ℝ) -
          (padicValNat p.val (a i + a j) : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      exact signed_family_le a D p.val (hprime p.val p.property) i j
        (ha i).ne' (ha j).ne' (fun h => hij (hinj h)) (hD p.val p.property i j)
    _ = (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p (Nat.dist (a i) (a j)) : ℝ)) -
        ∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p (a i + a j) : ℝ) := by
      rw [Finset.sum_coe_sort S (fun p => Real.log (p : ℝ) *
        ((padicValNat p (Nat.dist (a i) (a j)) : ℝ) -
          (padicValNat p (a i + a j) : ℝ)))]
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ _ := by
      rw [ArithmeticMatching.sum_log_mul_padicValNat_eq_log S hprime (a i + a j)
        (hsupp i j hij)]
      exact sub_le_sub_right
        (ArithmeticMatching.sum_log_mul_padicValNat_le_log S hprime (Nat.dist (a i) (a j))) _

/-- Distinct positive inputs have distance strictly smaller than their sum,
which makes the signed kernel strictly negative off the diagonal. -/
theorem K_neg (S : Finset ℕ) (a : V → ℕ)
    (hinj : Function.Injective a) (ha : ∀ i, 0 < a i)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) (D : ℕ)
    (hD : ∀ p ∈ S, ∀ i j, padicValNat p (a i + a j) ≤ D)
    (i j : V) (hij : i ≠ j) :
    SignedLaminar.K (fun p : S => block a D p.val) (fun p : S => sgn a p.val)
      (fun p : S => weight a D p.val (hprime p.val p.property)) i j < 0 := by
  have hab : a i ≠ a j := fun h => hij (hinj h)
  have hdpos : (0 : ℝ) < (Nat.dist (a i) (a j) : ℝ) := by
    exact_mod_cast Nat.dist_pos_of_ne hab
  have hdlt : Nat.dist (a i) (a j) < a i + a j := by
    have hi := ha i
    have hj := ha j
    unfold Nat.dist
    omega
  exact (K_le_log_dist_sub_log_add S a hinj ha hprime hsupp D hD i j hij).trans_lt
    (sub_neg.mpr (Real.log_lt_log hdpos (by exact_mod_cast hdlt)))

/-- The permutation comparison is inherited from arithmetic matching. -/
theorem matching (S : Finset ℕ) (a : V → ℕ) (ha : ∀ i, 0 < a i)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) (D : ℕ)
    (hD : ∀ p ∈ S, ∀ i j, padicValNat p (a i + a j) ≤ D) (e : V ≃ V) :
    (Fintype.card V : ℝ) * (∑ i,
      SignedLaminar.C (fun p : S => block a D p.val) (fun p : S => sgn a p.val)
        (fun p : S => weight a D p.val (hprime p.val p.property)) i (e i)) ≤
      2 * ∑ i, ∑ j,
        SignedLaminar.C (fun p : S => block a D p.val) (fun p : S => sgn a p.val)
          (fun p : S => weight a D p.val (hprime p.val p.property)) i j := by
  simp_rw [C_eq_cancelKernel S a ha hprime D hD]
  exact ArithmeticMatching.cancelKernel_permutation_sum_le S a ha hprime hsupp e

end Kernels

/-- **Quadratic prime-support bound.** An injective family of positive natural
numbers whose distinct pair sums are supported on `S` has at most
`3 * S.card ^ 2 + 1` members. -/
theorem card_le_three_mul_sq_add_one {V : Type*} [Fintype V]
    (S : Finset ℕ) (a : V → ℕ) (hinj : Function.Injective a) (ha : ∀ i, 0 < a i)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) :
    Fintype.card V ≤ 3 * S.card ^ 2 + 1 := by
  classical
  let D := cutoff S a
  have hD : ∀ p ∈ S, ∀ i j, padicValNat p (a i + a j) ≤ D :=
    fun _ hp i j => valuation_add_le_cutoff S a hp i j
  simpa only [Fintype.card_coe] using
    SignedLaminar.card_le_three_mul_sq_add_one
      (fun p : S => block a D p.val) (fun p : S => sgn a p.val)
      (fun p : S => weight a D p.val (hprime p.val p.property))
      (fun p => block_laminar a D p.val)
      (fun p => weight_nonneg a D p.val (hprime p.val p.property))
      (fun p => weight_mixed a D p.val (hprime p.val p.property))
      (K_neg S a hinj ha hprime hsupp D hD)
      (matching S a ha hprime hsupp D hD)

/-- With at least two vertices, the final `+ 1` is unnecessary. -/
theorem card_le_three_mul_sq {V : Type*} [Fintype V]
    (S : Finset ℕ) (a : V → ℕ) (hinj : Function.Injective a) (ha : ∀ i, 0 < a i)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S)
    (hn : 2 ≤ Fintype.card V) : Fintype.card V ≤ 3 * S.card ^ 2 := by
  classical
  let D := cutoff S a
  have hD : ∀ p ∈ S, ∀ i j, padicValNat p (a i + a j) ≤ D :=
    fun _ hp i j => valuation_add_le_cutoff S a hp i j
  simpa only [Fintype.card_coe] using
    SignedLaminar.card_le_three_mul_sq
      (fun p : S => block a D p.val) (fun p : S => sgn a p.val)
      (fun p : S => weight a D p.val (hprime p.val p.property))
      (fun p => block_laminar a D p.val)
      (fun p => weight_nonneg a D p.val (hprime p.val p.property))
      (fun p => weight_mixed a D p.val (hprime p.val p.property))
      (K_neg S a hinj ha hprime hsupp D hD)
      (matching S a ha hprime hsupp D hD) hn

end
end PadicClique

namespace PrimeSumBound

/-- **Quadratic bound for a finite set of natural numbers.** Erasing the
possible element `0` reduces to the positive finite-type theorem. -/
theorem card_le_three_mul_primeFactors_card_sq_add_two (A : Finset ℕ) :
    A.card ≤ 3 * ((∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card) ^ 2 + 2 := by
  classical
  let S := (pairSumProduct A).primeFactors
  have hcard : (A.erase 0).card ≤ 3 * S.card ^ 2 + 1 := by
    simpa only [Fintype.card_coe] using
      PadicClique.card_le_three_mul_sq_add_one S (fun a : A.erase 0 => a.val)
        Subtype.val_injective
        (fun a => Nat.pos_of_ne_zero (Finset.mem_erase.mp a.property).1)
        (fun _ hp => Nat.prime_of_mem_primeFactors hp)
        (fun a b hab => primeFactors_add_subset
          (Finset.mem_erase.mp a.property).2 (Finset.mem_erase.mp b.property).2
          (fun h => hab (Subtype.ext h)))
  change A.card ≤ 3 * S.card ^ 2 + 2
  by_cases hzero : 0 ∈ A
  · rw [← Finset.card_erase_add_one hzero]
    omega
  · rw [Finset.erase_eq_of_notMem hzero] at hcard
    omega

end PrimeSumBound

#print axioms PadicClique.C_eq_cancelKernel
#print axioms PadicClique.K_neg
#print axioms PadicClique.card_le_three_mul_sq_add_one
#print axioms PadicClique.card_le_three_mul_sq
#print axioms PrimeSumBound.card_le_three_mul_primeFactors_card_sq_add_two
