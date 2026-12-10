import Submission.Counterexample.Parameters
import Submission.Counterexample.Tree

/-!
# Finite-set realization of the Boolean-tree values

This file only assumes injectivity of `value` when converting the coordinate
weights into a sum-distinct finite set. In particular, it does not depend on the
proof of that injectivity or on the statement of the original conjecture.
-/

namespace Erdos1Counterexample

/-- One coordinate for every Boolean entry of a tree. -/
def Coord : ℕ → Type
  | 0 => Unit
  | k + 1 => Coord k ⊕ Unit ⊕ Coord k

instance coordFintype (k : ℕ) : Fintype (Coord k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
      letI : Fintype (Coord k) := ih
      exact inferInstanceAs (Fintype (Coord k ⊕ Unit ⊕ Coord k))

theorem coord_card (k : ℕ) : Fintype.card (Coord k) = dim k := by
  induction k with
  | zero => change Fintype.card Unit = 1; simp
  | succ k ih =>
      change Fintype.card (Coord k ⊕ Unit ⊕ Coord k) = 2 * dim k + 1
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ih]
      omega

/-- The Boolean assignment represented by a tree. -/
def cubeBits : (k : ℕ) → Cube k → Coord k → Bool
  | 0, b, _ => b
  | k + 1, (l, _, _), Sum.inl i => cubeBits k l i
  | _ + 1, (_, b, _), Sum.inr (Sum.inl _) => b
  | k + 1, (_, _, r), Sum.inr (Sum.inr i) => cubeBits k r i

/-- Assemble a tree from an arbitrary Boolean assignment. -/
def cubeOfBits : (k : ℕ) → (Coord k → Bool) → Cube k
  | 0, f => f ()
  | k + 1, f =>
      (cubeOfBits k (fun i => f (Sum.inl i)), f (Sum.inr (Sum.inl ())),
        cubeOfBits k (fun i => f (Sum.inr (Sum.inr i))))

@[simp] theorem cubeOfBits_cubeBits (k : ℕ) (x : Cube k) :
    cubeOfBits k (cubeBits k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      simp only [cubeOfBits, cubeBits, ih]
      rfl

@[simp] theorem cubeBits_cubeOfBits (k : ℕ) (f : Coord k → Bool) :
    cubeBits k (cubeOfBits k f) = f := by
  induction k with
  | zero => funext i; cases i; rfl
  | succ k ih =>
      funext i
      rcases i with i | (u | i)
      · exact congrFun (ih (fun j => f (Sum.inl j))) i
      · cases u; rfl
      · exact congrFun (ih (fun j => f (Sum.inr (Sum.inr j)))) i

/-- Trees are exactly Boolean assignments on their coordinates. -/
def cubeEquivBits (k : ℕ) : Cube k ≃ (Coord k → Bool) where
  toFun := cubeBits k
  invFun := cubeOfBits k
  left_inv := cubeOfBits_cubeBits k
  right_inv := cubeBits_cubeOfBits k

theorem coord_sum_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : Coord (k + 1) → M) :
    (∑ i, f i) = (∑ i : Coord k, f (Sum.inl i)) + f (Sum.inr (Sum.inl ())) +
      ∑ i : Coord k, f (Sum.inr (Sum.inr i)) := by
  change Coord k ⊕ Unit ⊕ Coord k → M at f
  change (∑ i : Coord k ⊕ Unit ⊕ Coord k, f i) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (fun u : Unit => f (Sum.inr (Sum.inl u)))]
  exact (add_assoc _ _ _).symm

/-- The coordinate row of the canonical evaluation. -/
def rowC : (k : ℕ) → Coord k → ℕ
  | 0, _ => 1
  | k + 1, Sum.inl i => alpha k * rowC k i
  | k + 1, Sum.inr (Sum.inl _) => modulus (k + 1)
  | k + 1, Sum.inr (Sum.inr i) => beta k * rowC k i

/-- The coordinate row of the compact evaluation. -/
def rowD : (k : ℕ) → Coord k → ℤ
  | 0, _ => 0
  | k + 1, Sum.inl i => -(multiplier k : ℤ) * rowC k i
  | _ + 1, Sum.inr (Sum.inl _) => 0
  | k + 1, Sum.inr (Sum.inr i) =>
      (radix k : ℤ) * rowD k i + (multiplier k : ℤ) * rowC k i

theorem count_eq_coord_sum (k : ℕ) (x : Cube k) :
    count k x = ∑ i, (cubeBits k x i).toNat := by
  induction k with
  | zero => change x.toNat = ∑ _ : Unit, x.toNat; simp
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      rw [coord_sum_succ]
      simp only [count, cubeBits, ← ih]

theorem canonical_eq_coord_sum (k : ℕ) (x : Cube k) :
    canonical k x = ∑ i, rowC k i * (cubeBits k x i).toNat := by
  induction k with
  | zero => change x.toNat = ∑ _ : Unit, 1 * x.toNat; simp
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      rw [coord_sum_succ]
      simp only [canonical, rowC, cubeBits, mul_assoc, ← Finset.mul_sum, ← ih]

theorem compact_eq_coord_sum (k : ℕ) (x : Cube k) :
    compact k x = ∑ i, rowD k i * ((cubeBits k x i).toNat : ℤ) := by
  induction k with
  | zero => change (0 : ℤ) = ∑ _ : Unit, 0 * (x.toNat : ℤ); simp
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      have hl : (canonical k l : ℤ) =
          ∑ i, (rowC k i : ℤ) * ((cubeBits k l i).toNat : ℤ) := by
        exact_mod_cast canonical_eq_coord_sum k l
      have hr : (canonical k r : ℤ) =
          ∑ i, (rowC k i : ℤ) * ((cubeBits k r i).toNat : ℤ) := by
        exact_mod_cast canonical_eq_coord_sum k r
      rw [coord_sum_succ]
      simp only [compact, rowD, cubeBits, zero_mul, add_zero, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← ih, ← hl, ← hr]
      ring

theorem value_eq_coord_sum (k : ℕ) (x : Cube k) :
    value k x = ∑ i, ((modulus k : ℤ) + rowD k i) *
      ((cubeBits k x i).toNat : ℤ) := by
  rw [value, count_eq_coord_sum, compact_eq_coord_sum, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Canonical coefficients are positive and at most half the cube size. -/
theorem rowC_bounds (k : ℕ) :
    ∀ i : Coord k, 0 < rowC k i ∧ 2 * rowC k i ≤ cubeSize k := by
  induction k with
  | zero => intro i; norm_num [rowC, cubeSize]
  | succ k ih =>
      intro i
      rcases i with i | (u | i)
      · refine ⟨Nat.mul_pos (alpha_pos k) (ih i).1, ?_⟩
        change 2 * (alpha k * rowC k i) ≤ cubeSize (k + 1)
        calc
          2 * (alpha k * rowC k i) = alpha k * (2 * rowC k i) := by ring
          _ ≤ alpha k * cubeSize k := Nat.mul_le_mul_left _ (ih i).2
          _ ≤ (2 * cubeSize k) * cubeSize k := by
            apply Nat.mul_le_mul_right
            unfold alpha
            exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = cubeSize (k + 1) := by rw [cubeSize_succ]; ring
      · refine ⟨modulus_pos (k + 1), ?_⟩
        change 2 * modulus (k + 1) ≤ cubeSize (k + 1)
        have h := modulus_mul_depth_le (k + 1)
        have h' : modulus (k + 1) * 4 ≤ modulus (k + 1) * (k + 1 + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · refine ⟨Nat.mul_pos (beta_pos k) (ih i).1, ?_⟩
        change 2 * (beta k * rowC k i) ≤ cubeSize (k + 1)
        calc
          2 * (beta k * rowC k i) = beta k * (2 * rowC k i) := by ring
          _ ≤ beta k * cubeSize k := Nat.mul_le_mul_left _ (ih i).2
          _ = cubeSize (k + 1) := by rw [beta, cubeSize_succ]; ring

/-- The exact recurrence needed for the two-sided compact coefficient bound. -/
theorem rowD_bound_step (k : ℕ) :
    (modulus (k + 1) : ℤ) - multiplier (k + 1) =
      (radix k : ℤ) * ((modulus k : ℤ) - multiplier k) +
        (multiplier k : ℤ) * cubeSize k := by
  have hq : (radix k : ℤ) = 2 * (cubeSize k : ℤ) - modulus k := by
    have h : (radix k : ℤ) + modulus k = 2 * (cubeSize k : ℤ) := by
      exact_mod_cast radix_add_modulus k
    omega
  rw [modulus_succ, multiplier_succ]
  push_cast [Nat.cast_sub (modulus_le_cubeSize k)]
  rw [hq]
  ring

/-- A strong two-sided bound, avoiding absolute values and truncated subtraction. -/
theorem rowD_bounds (k : ℕ) : ∀ i : Coord k,
    2 * rowD k i ≤ (modulus k : ℤ) - multiplier k ∧
      -2 * rowD k i ≤ (modulus k : ℤ) - multiplier k := by
  induction k with
  | zero => intro i; norm_num [rowD, modulus, multiplier]
  | succ k ih =>
      have hP : (0 : ℤ) ≤ multiplier k := by positivity
      have hN : (0 : ℤ) ≤ cubeSize k := by positivity
      have hq : (0 : ℤ) ≤ radix k := by positivity
      have hRP : (0 : ℤ) ≤ (modulus k : ℤ) - multiplier k := by
        exact sub_nonneg.mpr (by exact_mod_cast multiplier_le_modulus k)
      have hqRP := mul_nonneg hq hRP
      have hPN := mul_nonneg hP hN
      intro i
      rw [rowD_bound_step]
      rcases i with i | (u | i)
      · have hc : (0 : ℤ) ≤ rowC k i := by positivity
        have hPc := mul_nonneg hP hc
        have hcN : 2 * (rowC k i : ℤ) ≤ cubeSize k := by
          exact_mod_cast (rowC_bounds k i).2
        have hPcN := mul_le_mul_of_nonneg_left hcN hP
        simp only [rowD]
        constructor <;> nlinarith
      · simp only [rowD, mul_zero]
        exact ⟨add_nonneg hqRP hPN, add_nonneg hqRP hPN⟩
      · have hc : (0 : ℤ) ≤ rowC k i := by positivity
        have hPc := mul_nonneg hP hc
        have hcN : 2 * (rowC k i : ℤ) ≤ cubeSize k := by
          exact_mod_cast (rowC_bounds k i).2
        have hPcN := mul_le_mul_of_nonneg_left hcN hP
        have hd := mul_le_mul_of_nonneg_left (ih i).1 hq
        have hd' := mul_le_mul_of_nonneg_left (ih i).2 hq
        simp only [rowD]
        constructor <;> nlinarith

/-- The integer coordinate weights lie in the required positive interval. -/
theorem coord_weight_bounds (k : ℕ) (i : Coord k) :
    0 < (modulus k : ℤ) + rowD k i ∧
      (modulus k : ℤ) + rowD k i ≤ 2 * modulus k := by
  obtain ⟨hu, hl⟩ := rowD_bounds k i
  have hR : (0 : ℤ) < modulus k := by exact_mod_cast modulus_pos k
  have hP : (0 : ℤ) < multiplier k := by exact_mod_cast multiplier_pos k
  constructor <;> omega

/-- Natural coordinate weights, with no loss in the integer-to-natural conversion. -/
def rowA (k : ℕ) (i : Coord k) : ℕ := ((modulus k : ℤ) + rowD k i).toNat

@[simp] theorem rowA_cast (k : ℕ) (i : Coord k) :
    (rowA k i : ℤ) = (modulus k : ℤ) + rowD k i :=
  Int.toNat_of_nonneg (coord_weight_bounds k i).1.le

theorem rowA_mem_Icc (k : ℕ) (i : Coord k) :
    rowA k i ∈ Finset.Icc 1 (2 * modulus k) := by
  have h := coord_weight_bounds k i
  have he := rowA_cast k i
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- Evaluating a Boolean assignment is exactly summing its selected natural weights. -/
theorem value_cubeOfBits_eq_sum (k : ℕ) (f : Coord k → Bool) :
    value k (cubeOfBits k f) = ((∑ i, if f i then rowA k i else 0 : ℕ) : ℤ) := by
  rw [value_eq_coord_sum, cubeBits_cubeOfBits, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases f i <;> simp

/-- Injectivity of the tree evaluation transfers to sums on all Boolean assignments. -/
theorem rowA_sum_injective (k : ℕ) (hinj : Function.Injective (value k)) :
    Function.Injective (fun f : Coord k → Bool => ∑ i, if f i then rowA k i else 0) := by
  intro f g h
  apply (cubeEquivBits k).symm.injective
  apply hinj
  change value k (cubeOfBits k f) = value k (cubeOfBits k g)
  rw [value_cubeOfBits_eq_sum, value_cubeOfBits_eq_sum]
  exact congrArg (fun n : ℕ => (n : ℤ)) h

/-- Equal coordinate weights would give equal sums of two singleton assignments. -/
theorem rowA_injective (k : ℕ) (hinj : Function.Injective (value k)) :
    Function.Injective (rowA k) := by
  classical
  intro i j hij
  have hbits : (fun c : Coord k => decide (c = i)) = (fun c => decide (c = j)) := by
    apply rowA_sum_injective k hinj
    simpa using hij
  simpa using congrFun hbits i

/-- The finite set of natural coordinate weights. -/
def realizedSet (k : ℕ) : Finset ℕ := Finset.univ.image (rowA k)

theorem realizedSet_card (k : ℕ) (hinj : Function.Injective (value k)) :
    (realizedSet k).card = dim k := by
  rw [realizedSet, Finset.card_image_of_injective _ (rowA_injective k hinj),
    Finset.card_univ, coord_card]

theorem realizedSet_subset (k : ℕ) :
    realizedSet k ⊆ Finset.Icc 1 (2 * modulus k) := by
  intro n hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  exact rowA_mem_Icc k i

/-- Pulling a subset back to coordinates preserves its sum. -/
theorem rowA_subset_sum (k : ℕ) (hinj : Function.Injective (value k))
    (S : Finset ℕ) (hS : S ⊆ realizedSet k) :
    (∑ i, if decide (rowA k i ∈ S) then rowA k i else 0) = S.sum id := by
  classical
  let T : Finset (Coord k) := Finset.univ.filter (fun i => rowA k i ∈ S)
  have himage : T.image (rowA k) = S := by
    ext n
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hn
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hS hn)
      exact ⟨i, by simpa [hi] using hn, hi⟩
  calc
    (∑ i, if decide (rowA k i ∈ S) then rowA k i else 0) = ∑ i ∈ T, rowA k i := by
      simp [T, Finset.sum_filter]
    _ = ∑ n ∈ T.image (rowA k), id n := by
      symm
      apply Finset.sum_image
      exact fun _ _ _ _ h => rowA_injective k hinj h
    _ = S.sum id := by rw [himage]

/-- The realized set has distinct sums on its entire powerset, including the empty set. -/
theorem realizedSet_sum_injective (k : ℕ) (hinj : Function.Injective (value k)) :
    Function.Injective
      (fun S : {S : Finset ℕ // S ∈ (realizedSet k).powerset} => S.val.sum id) := by
  classical
  intro S T hsum
  have hS : S.val ⊆ realizedSet k := Finset.mem_powerset.mp S.property
  have hT : T.val ⊆ realizedSet k := Finset.mem_powerset.mp T.property
  have hbits : (fun i : Coord k => decide (rowA k i ∈ S.val)) =
      (fun i => decide (rowA k i ∈ T.val)) := by
    apply rowA_sum_injective k hinj
    dsimp only
    rw [rowA_subset_sum k hinj S.val hS, rowA_subset_sum k hinj T.val hT]
    exact hsum
  have hmem (i : Coord k) : rowA k i ∈ S.val ↔ rowA k i ∈ T.val := by
    exact decide_eq_decide.mp (congrFun hbits i)
  apply Subtype.ext
  apply Finset.ext
  intro n
  constructor
  · intro hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS hn)
    exact (hmem i).mp hn
  · intro hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hT hn)
    exact (hmem i).mpr hn

/-- Conditional finite-set realization, independent of the proof of core injectivity. -/
theorem finite_set_realization (k : ℕ) (hinj : Function.Injective (value k)) :
    ∃ A : Finset ℕ, A.card = dim k ∧ A ⊆ Finset.Icc 1 (2 * modulus k) ∧
      Function.Injective (fun S : {S : Finset ℕ // S ∈ A.powerset} => S.val.sum id) := by
  exact ⟨realizedSet k, realizedSet_card k hinj, realizedSet_subset k,
    realizedSet_sum_injective k hinj⟩

end Erdos1Counterexample
