import Submission.TreeParams

/-!
# Integer labels on the complete binary tree

The integer recursion uses a natural-number quotient only in the correction `C`.
Its auxiliary-label identity gives positive labels bounded by `p k + N k / D k`.
The finite weighted sums recover the recursive auxiliary and spine evaluations.
-/

namespace TreeDSS

/-- Auxiliary positive labels, before the spine correction. -/
def auxLabel : (k : ℕ) → Node k → ℤ
  | 0, _ => 1
  | k + 1, Sum.inl _ => p (k + 1)
  | k + 1, Sum.inr (Sum.inl i) => 2 * (q k : ℤ) * auxLabel k i
  | k + 1, Sum.inr (Sum.inr i) => 2 * (N k : ℤ) * auxLabel k i

/-- Powers of two on the all-left spine, and zero off that spine. -/
def spineLabel : (k : ℕ) → Node k → ℤ
  | 0, _ => 1
  | _ + 1, Sum.inl _ => 1
  | k + 1, Sum.inr (Sum.inl i) => 2 * spineLabel k i
  | _ + 1, Sum.inr (Sum.inr _) => 0

/-- The integral correction coefficient. -/
def C (k : ℕ) : ℕ := N k * p k / D k

/-- The final labels: all arithmetic here is in `ℤ`, without integer division. -/
def label : (k : ℕ) → Node k → ℤ
  | 0, _ => 1
  | k + 1, Sum.inl _ => p (k + 1)
  | k + 1, Sum.inr (Sum.inl i) =>
      (p (k + 1) : ℤ) + (q k : ℤ) * (label k i - (p k : ℤ)) -
        (C k : ℤ) * spineLabel k i
  | k + 1, Sum.inr (Sum.inr i) =>
      (p (k + 1) : ℤ) + (N k : ℤ) * (label k i - (p k : ℤ)) +
        (C k : ℤ) * spineLabel k i

theorem Labels_D_mul_C_nat (k : ℕ) : D k * C k = N k * p k := by
  exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left (D_dvd_N k) (p k))

theorem Labels_D_mul_C (k : ℕ) :
    (D k : ℤ) * (C k : ℤ) = (N k : ℤ) * (p k : ℤ) := by
  exact_mod_cast Labels_D_mul_C_nat k

/-- The division-free recursion is the integral lift of the auxiliary labels. -/
theorem label_identity (k : ℕ) (i : Node k) :
    (D k : ℤ) * label k i =
      (D k : ℤ) * (p k : ℤ) + auxLabel k i - (p k : ℤ) * spineLabel k i := by
  induction k with
  | zero => simp [label, auxLabel, spineLabel]
  | succ k ih =>
      rcases i with u | (i | i)
      · simp [label, auxLabel, spineLabel]
      · have hi := ih i
        have hc := Labels_D_mul_C k
        simp only [label, auxLabel, spineLabel, D_succ, p_succ, N,
          Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hc ⊢
        linear_combination 2 * (q k : ℤ) * hi - 2 * spineLabel k i * hc
      · have hi := ih i
        have hc := Labels_D_mul_C k
        simp only [label, auxLabel, spineLabel, D_succ, p_succ, N,
          Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hc ⊢
        linear_combination
          2 * ((p k : ℤ) + (q k : ℤ)) * hi + 2 * spineLabel k i * hc

theorem auxLabel_pos (k : ℕ) (i : Node k) : 0 < auxLabel k i := by
  induction k with
  | zero => norm_num [auxLabel]
  | succ k ih =>
      rcases i with u | (i | i)
      · change 0 < (p (k + 1) : ℤ)
        exact_mod_cast p_pos (k + 1)
      · change 0 < 2 * (q k : ℤ) * auxLabel k i
        have hq : 0 < (q k : ℤ) := by exact_mod_cast q_pos k
        exact mul_pos (mul_pos (by norm_num) hq) (ih i)
      · change 0 < 2 * (N k : ℤ) * auxLabel k i
        have hN : 0 < (N k : ℤ) := by exact_mod_cast N_pos k
        exact mul_pos (mul_pos (by norm_num) hN) (ih i)

theorem auxLabel_le_N (k : ℕ) (i : Node k) : auxLabel k i ≤ (N k : ℤ) := by
  induction k with
  | zero => norm_num [auxLabel]
  | succ k ih =>
      rcases i with u | (i | i)
      · change (p (k + 1) : ℤ) ≤ (N (k + 1) : ℤ)
        exact_mod_cast p_le_N (k + 1)
      · simp only [auxLabel, N_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        calc
          2 * (q k : ℤ) * auxLabel k i ≤ 2 * (N k : ℤ) * (N k : ℤ) := by
            apply mul_le_mul
            · exact_mod_cast Nat.mul_le_mul_left 2 (q_le_N k)
            · exact ih i
            · exact le_of_lt (auxLabel_pos k i)
            · positivity
          _ = 2 * (N k : ℤ) ^ 2 := by ring
      · simp only [auxLabel, N_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        calc
          2 * (N k : ℤ) * auxLabel k i ≤ 2 * (N k : ℤ) * (N k : ℤ) :=
            mul_le_mul_of_nonneg_left (ih i) (by positivity)
          _ = 2 * (N k : ℤ) ^ 2 := by ring

theorem spineLabel_nonneg (k : ℕ) (i : Node k) : 0 ≤ spineLabel k i := by
  induction k with
  | zero => norm_num [spineLabel]
  | succ k ih =>
      rcases i with u | (i | i)
      · norm_num [spineLabel]
      · exact mul_nonneg (by norm_num) (ih i)
      · exact le_refl 0

theorem spineLabel_lt_D (k : ℕ) (i : Node k) : spineLabel k i < (D k : ℤ) := by
  induction k with
  | zero => norm_num [spineLabel]
  | succ k ih =>
      rcases i with u | (i | i)
      · simp only [spineLabel, D_succ, Nat.cast_mul, Nat.cast_ofNat]
        have hd : 0 < (D k : ℤ) := by exact_mod_cast D_pos k
        omega
      · simp only [spineLabel, D_succ, Nat.cast_mul, Nat.cast_ofNat]
        linarith [ih i]
      · change (0 : ℤ) < (D (k + 1) : ℤ)
        exact_mod_cast D_pos (k + 1)

/-- Every final label is a positive integer. -/
theorem label_pos (k : ℕ) (i : Node k) : 0 < label k i := by
  have hi := label_identity k i
  have hp : 0 < (p k : ℤ) := by exact_mod_cast p_pos k
  have hd : 0 < (D k : ℤ) := by exact_mod_cast D_pos k
  have hprod : 0 < (p k : ℤ) * ((D k : ℤ) - spineLabel k i) :=
    mul_pos hp (sub_pos.mpr (spineLabel_lt_D k i))
  have hmul : 0 < (D k : ℤ) * label k i := by
    nlinarith only [hi, hprod, auxLabel_pos k i]
  by_contra h
  have : (D k : ℤ) * label k i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) (le_of_not_gt h)
  omega

/-- A uniform integral upper bound for every label. -/
theorem label_bound (k : ℕ) (i : Node k) :
    label k i ≤ ((p k + N k / D k : ℕ) : ℤ) := by
  have hd : 0 < (D k : ℤ) := by exact_mod_cast D_pos k
  have hdiv : (D k : ℤ) * ((N k / D k : ℕ) : ℤ) = (N k : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (D_dvd_N k)
  have hsp : 0 ≤ (p k : ℤ) * spineLabel k i :=
    mul_nonneg (Nat.cast_nonneg _) (spineLabel_nonneg k i)
  have hmul : (D k : ℤ) * label k i ≤ (D k : ℤ) * (p k : ℤ) + (N k : ℤ) := by
    linarith only [label_identity k i, auxLabel_le_N k i, hsp]
  apply (Int.mul_le_mul_left hd).mp
  rw [Nat.cast_add]
  nlinarith only [hmul, hdiv]

/-- The complete tree has precisely `size k` coordinates. -/
theorem node_card (k : ℕ) : Fintype.card (Node k) = size k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change Fintype.card (PUnit ⊕ (Node k ⊕ Node k)) = size (k + 1)
      simp only [Fintype.card_sum, Fintype.card_punit, ih, size_succ]
      omega

theorem Labels_bit_injective : Function.Injective bit := by
  intro x y h
  cases x <;> cases y <;> simp_all [bit]

/-- A configuration is determined by its coordinate function. -/
theorem coeff_injective (k : ℕ) : Function.Injective (coeff k) := by
  induction k with
  | zero =>
      intro x y h
      exact Labels_bit_injective (congrFun h PUnit.unit)
  | succ k ih =>
      rintro ⟨xl, xb, xr⟩ ⟨yl, yb, yr⟩ h
      have hb : xb = yb := Labels_bit_injective (congrFun h (Sum.inl PUnit.unit))
      have hl : xl = yl := ih (funext fun i => congrFun h (Sum.inr (Sum.inl i)))
      have hr : xr = yr := ih (funext fun i => congrFun h (Sum.inr (Sum.inr i)))
      exact Prod.ext hl (Prod.ext hb hr)

/-- Every coordinate of a configuration is zero or one. -/
theorem coeff_bool (k : ℕ) (x : Config k) (i : Node k) :
    coeff k x i = 0 ∨ coeff k x i = 1 := by
  induction k with
  | zero => cases x <;> simp [coeff]
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      rcases i with u | (i | i)
      · cases b <;> simp [coeff]
      · exact ih l i
      · exact ih r i

/-- Assemble a configuration from an arbitrary assignment of Boolean node values. -/
def Labels_configOfBits : (k : ℕ) → (Node k → Bool) → Config k
  | 0, f => f PUnit.unit
  | k + 1, f =>
      (Labels_configOfBits k (fun i => f (Sum.inr (Sum.inl i))),
        f (Sum.inl PUnit.unit),
        Labels_configOfBits k (fun i => f (Sum.inr (Sum.inr i))))

theorem Labels_coeff_configOfBits (k : ℕ) (f : Node k → Bool) (i : Node k) :
    coeff k (Labels_configOfBits k f) i = bit (f i) := by
  induction k with
  | zero => cases i; rfl
  | succ k ih =>
      rcases i with u | (i | i)
      · cases u; rfl
      · exact ih _ i
      · exact ih _ i

/-- In particular, every subset of the nodes is represented by a configuration. -/
theorem exists_config_of_finset (k : ℕ) (s : Finset (Node k)) :
    ∃ x : Config k, ∀ i : Node k, coeff k x i = if i ∈ s then 1 else 0 := by
  refine ⟨Labels_configOfBits k (fun i => decide (i ∈ s)), ?_⟩
  intro i
  rw [Labels_coeff_configOfBits]
  simp [bit]

/-- Decompose a finite node sum into its root, left subtree, and right subtree. -/
theorem Labels_sum_nodes_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : Node (k + 1) → M) :
    (∑ i : Node (k + 1), f i) = f (Sum.inl PUnit.unit) +
      (∑ i : Node k, f (Sum.inr (Sum.inl i))) +
      (∑ i : Node k, f (Sum.inr (Sum.inr i))) := by
  change (PUnit ⊕ (Node k ⊕ Node k) → M) at f
  change (∑ i : PUnit ⊕ (Node k ⊕ Node k), f i) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  exact (add_assoc _ _ _).symm

/-- The recursive count is the finite sum of the coordinates. -/
theorem coeff_sum (k : ℕ) (x : Config k) :
    (∑ i : Node k, coeff k x i) = count k x := by
  induction k with
  | zero =>
      change (∑ _ : PUnit, bit x) = bit x
      simp
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      rw [Labels_sum_nodes_succ]
      simp only [coeff, ih, count]
      omega

theorem Labels_coeff_sum_int (k : ℕ) (x : Config k) :
    (∑ i : Node k, (coeff k x i : ℤ)) = (count k x : ℤ) := by
  exact_mod_cast coeff_sum k x

theorem Labels_sum_scale {ι : Type*} [Fintype ι] (f g : ι → ℤ) (a : ℤ) :
    (∑ i, f i * (a * g i)) = a * (∑ i, f i * g i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The recursive auxiliary evaluation is its finite weighted-node sum. -/
theorem auxLabel_sum (k : ℕ) (x : Config k) :
    (∑ i : Node k, (coeff k x i : ℤ) * auxLabel k i) = auxSum k x := by
  induction k with
  | zero =>
      change (∑ _ : PUnit, (bit x : ℤ) * 1) = (bit x : ℤ)
      simp
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      rw [Labels_sum_nodes_succ]
      simp only [coeff, auxLabel, auxSum]
      rw [Labels_sum_scale, Labels_sum_scale, ih l, ih r]
      ring

/-- The recursive spine evaluation is its finite weighted-node sum. -/
theorem spineLabel_sum (k : ℕ) (x : Config k) :
    (∑ i : Node k, (coeff k x i : ℤ) * spineLabel k i) = spineSum k x := by
  induction k with
  | zero =>
      change (∑ _ : PUnit, (bit x : ℤ) * 1) = (bit x : ℤ)
      simp
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      rw [Labels_sum_nodes_succ]
      simp only [coeff, spineLabel, spineSum, mul_one, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [Labels_sum_scale, ih l]
      ring

/-- The finite weighted sum of the final integer labels. -/
def labelSum (k : ℕ) (x : Config k) : ℤ :=
  ∑ i : Node k, (coeff k x i : ℤ) * label k i

/-- Summing the node identity gives the integral-lift identity for configurations. -/
theorem labelSum_identity (k : ℕ) (x : Config k) :
    (D k : ℤ) * labelSum k x =
      (D k : ℤ) * (p k : ℤ) * (count k x : ℤ) + auxSum k x -
        (p k : ℤ) * spineSum k x := by
  calc
    (D k : ℤ) * labelSum k x =
        ∑ i : Node k, ((D k : ℤ) * (p k : ℤ) * (coeff k x i : ℤ) +
          (coeff k x i : ℤ) * auxLabel k i -
          (p k : ℤ) * ((coeff k x i : ℤ) * spineLabel k i)) := by
      rw [labelSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      calc
        (D k : ℤ) * ((coeff k x i : ℤ) * label k i) =
            (coeff k x i : ℤ) * ((D k : ℤ) * label k i) := by ring
        _ = _ := by rw [label_identity]; ring
    _ = (D k : ℤ) * (p k : ℤ) * (count k x : ℤ) + auxSum k x -
        (p k : ℤ) * spineSum k x := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum,
        Labels_coeff_sum_int, auxLabel_sum, spineLabel_sum]

end TreeDSS
