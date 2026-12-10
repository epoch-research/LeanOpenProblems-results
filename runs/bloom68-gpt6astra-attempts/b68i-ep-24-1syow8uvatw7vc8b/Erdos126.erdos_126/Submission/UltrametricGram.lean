import Submission.CancellationCore

/-!
# The row-maximum completion of a finite ultrametric similarity

For a symmetric natural-valued similarity `d` with zero diagonal, replace the
zero diagonal by its row maxima. The resulting matrix is positive semidefinite.

The certificate is indexed by **both** a positive threshold and a finite class.
At threshold `ℓ`, the relation `i = j ∨ ℓ ≤ d i j` is an equivalence relation.
Only classes with at least two elements contribute an indicator vector. Thus an
off-diagonal entry is counted exactly `d i j` times, and the diagonal at `i` is
counted exactly `rowMax d i` times, not the global maximum number of levels.
-/

open scoped BigOperators

namespace E126Ultrametric

open E126Independent (q)

variable {ι : Type*}

section RowMax

variable [Fintype ι]

/-- The largest entry of a row; the empty supremum is zero. -/
def rowMax (d : ι → ι → ℕ) (i : ι) : ℕ := Finset.univ.sup (d i)

lemma le_rowMax (d : ι → ι → ℕ) (i j : ι) : d i j ≤ rowMax d i :=
  Finset.le_sup (Finset.mem_univ j)

lemma le_rowMax_real (d : ι → ι → ℕ) (i j : ι) :
    (d i j : ℝ) ≤ (rowMax d i : ℝ) := by
  exact_mod_cast le_rowMax d i j

lemma rowMax_nonneg (d : ι → ι → ℕ) (i : ι) : 0 ≤ (rowMax d i : ℝ) :=
  Nat.cast_nonneg _

lemma rowMax_le_nat (d : ι → ι → ℕ) (i : ι) {R : ℕ}
    (h : ∀ j, d i j ≤ R) : rowMax d i ≤ R :=
  Finset.sup_le (fun j _ => h j)

lemma rowMax_le (d : ι → ι → ℕ) (i : ι) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ j, (d i j : ℝ) ≤ R) : (rowMax d i : ℝ) ≤ R := by
  unfold rowMax
  apply Finset.sup_induction (p := fun n : ℕ => (n : ℝ) ≤ R)
  · simpa using hR
  · intro a ha b hb
    change ((max a b : ℕ) : ℝ) ≤ R
    simpa only [Nat.cast_max] using max_le ha hb
  · intro j _
    exact h j

end RowMax

section Completion

variable [Fintype ι] [DecidableEq ι]

/-- Replace the diagonal by the row maxima, leaving all other entries alone. -/
def completion (d : ι → ι → ℕ) (i j : ι) : ℕ :=
  if i = j then rowMax d i else d i j

/-- A second name for the completed natural-valued kernel. -/
abbrev completionK (d : ι → ι → ℕ) : ι → ι → ℕ := completion d

@[simp] lemma completion_diag (d : ι → ι → ℕ) (i : ι) :
    completion d i i = rowMax d i := if_pos rfl

lemma completion_offdiag (d : ι → ι → ℕ) (i j : ι) (hij : i ≠ j) :
    completion d i j = d i j := if_neg hij

lemma completion_nonneg (d : ι → ι → ℕ) (i j : ι) :
    0 ≤ (completion d i j : ℝ) := Nat.cast_nonneg _

lemma completion_symm (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (i j : ι) : completion d i j = completion d j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [completion, if_neg hij, if_neg (Ne.symm hij), hsym i j]

lemma completion_le_rowMax (d : ι → ι → ℕ) (i j : ι) :
    completion d i j ≤ rowMax d i := by
  by_cases hij : i = j
  · subst j
    simp
  · rw [completion_offdiag d i j hij]
    exact le_rowMax d i j

lemma completion_le (d : ι → ι → ℕ) (i j : ι) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ k, (d i k : ℝ) ≤ R) : (completion d i j : ℝ) ≤ R :=
  (Nat.cast_le.mpr (completion_le_rowMax d i j)).trans (rowMax_le d i hR h)

lemma completion_diag_le (d : ι → ι → ℕ) (i : ι) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ j, (d i j : ℝ) ≤ R) : (completion d i i : ℝ) ≤ R := by
  rw [completion_diag]
  exact rowMax_le d i hR h

/-- The number of thresholds needed by the finite Gram certificate. -/
def maxDepth (d : ι → ι → ℕ) : ℕ := Finset.univ.sup (rowMax d)

omit [DecidableEq ι] in
lemma rowMax_le_maxDepth (d : ι → ι → ℕ) (i : ι) : rowMax d i ≤ maxDepth d :=
  Finset.le_sup (Finset.mem_univ i)

lemma completion_le_maxDepth (d : ι → ι → ℕ) (i j : ι) :
    completion d i j ≤ maxDepth d :=
  (completion_le_rowMax d i j).trans (rowMax_le_maxDepth d i)

end Completion

/-- The reflexive threshold relation, including its necessary equality case. -/
def thresholdRel (d : ι → ι → ℕ) (ℓ : ℕ) (i j : ι) : Prop :=
  i = j ∨ ℓ ≤ d i j

lemma thresholdRel_refl (d : ι → ι → ℕ) (ℓ : ℕ) (i : ι) :
    thresholdRel d ℓ i i := Or.inl rfl

lemma thresholdRel_symm (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (ℓ : ℕ) {i j : ι} (h : thresholdRel d ℓ i j) : thresholdRel d ℓ j i := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rwa [hsym j i])

lemma thresholdRel_trans (d : ι → ι → ℕ)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (ℓ : ℕ) {i j k : ι} (hij : thresholdRel d ℓ i j)
    (hjk : thresholdRel d ℓ j k) : thresholdRel d ℓ i k := by
  by_cases h₁ : i = j
  · subst j
    exact hjk
  by_cases h₂ : j = k
  · subst k
    exact hij
  by_cases h₃ : i = k
  · exact Or.inl h₃
  exact Or.inr ((le_min (hij.resolve_left h₁) (hjk.resolve_left h₂)).trans
    (hultra i k j h₃ h₁ h₂))

lemma thresholdRel_equivalence (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (ℓ : ℕ) : Equivalence (thresholdRel d ℓ) :=
  ⟨thresholdRel_refl d ℓ, thresholdRel_symm d hsym ℓ, thresholdRel_trans d hultra ℓ⟩

variable [Fintype ι] [DecidableEq ι]

/-- A threshold class as a finite set; its representative is always a member. -/
def thresholdClass (d : ι → ι → ℕ) (ℓ : ℕ) (i : ι) : Finset ι :=
  Finset.univ.filter (fun j => i = j ∨ ℓ ≤ d i j)

@[simp] lemma mem_thresholdClass (d : ι → ι → ℕ) (ℓ : ℕ) (i j : ι) :
    j ∈ thresholdClass d ℓ i ↔ thresholdRel d ℓ i j := by
  simp [thresholdClass, thresholdRel]

lemma mem_thresholdClass_self (d : ι → ι → ℕ) (ℓ : ℕ) (i : ι) :
    i ∈ thresholdClass d ℓ i := (mem_thresholdClass d ℓ i i).mpr (Or.inl rfl)

lemma thresholdClass_eq_iff (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (ℓ : ℕ) (i j : ι) :
    thresholdClass d ℓ i = thresholdClass d ℓ j ↔ thresholdRel d ℓ i j := by
  constructor
  · intro h
    apply (mem_thresholdClass d ℓ i j).mp
    rw [h]
    exact mem_thresholdClass_self d ℓ j
  · intro h
    ext k
    simp only [mem_thresholdClass]
    exact ⟨fun hik => thresholdRel_trans d hultra ℓ (thresholdRel_symm d hsym ℓ h) hik,
      fun hjk => thresholdRel_trans d hultra ℓ h hjk⟩

/-- Singleton classes are discarded precisely above the maximum of that row. -/
lemma thresholdClass_nontrivial_iff (d : ι → ι → ℕ) (hdiag : ∀ i, d i i = 0)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (i : ι) :
    1 < (thresholdClass d ℓ i).card ↔ ℓ ≤ rowMax d i := by
  constructor
  · intro hc
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hc i
    exact ((mem_thresholdClass d ℓ i j).mp hj |>.resolve_left (Ne.symm hji)).trans
      (le_rowMax d i j)
  · intro hi
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨i, Finset.mem_univ i⟩ (d i)
    have hd : ℓ ≤ d i j := by
      change ℓ ≤ Finset.univ.sup (d i) at hi
      rwa [hj] at hi
    have hij : i ≠ j := by
      intro hij
      subst j
      rw [hdiag i] at hd
      omega
    exact Finset.one_lt_card.mpr ⟨i, mem_thresholdClass_self d ℓ i,
      j, (mem_thresholdClass d ℓ i j).mpr (Or.inr hd), hij⟩

/-- The indicator of a nonsingleton threshold class. All other finite sets give
zero vectors, so no choice of representatives is required. -/
def classVector (d : ι → ι → ℕ) (ℓ : ℕ) (C : Finset ι) (i : ι) : ℝ :=
  if C = thresholdClass d ℓ i ∧ 1 < C.card then 1 else 0

lemma classVector_gram (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (hdiag : ∀ i, d i i = 0)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (i j : ι) :
    (∑ C : Finset ι, classVector d ℓ C i * classVector d ℓ C j) =
      if ℓ ≤ completion d i j then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single (thresholdClass d ℓ i)]
  · by_cases hij : i = j
    · subst j
      by_cases hc : 1 < (thresholdClass d ℓ i).card
      · have hi := (thresholdClass_nontrivial_iff d hdiag ℓ hℓ i).mp hc
        simp [classVector, hc, hi]
      · have hi := mt (thresholdClass_nontrivial_iff d hdiag ℓ hℓ i).mpr hc
        simp [classVector, hc, hi]
    · by_cases h : ℓ ≤ d i j
      · have hC := (thresholdClass_eq_iff d hsym hultra ℓ i j).mpr (Or.inr h)
        have hc := (thresholdClass_nontrivial_iff d hdiag ℓ hℓ i).mpr
          (h.trans (le_rowMax d i j))
        have hvi : classVector d ℓ (thresholdClass d ℓ i) i = 1 := if_pos ⟨rfl, hc⟩
        have hvj : classVector d ℓ (thresholdClass d ℓ i) j = 1 := if_pos ⟨hC, hc⟩
        rw [hvi, hvj]
        simp [completion, hij, h]
      · have hC : thresholdClass d ℓ i ≠ thresholdClass d ℓ j := by
          intro hC
          exact h (((thresholdClass_eq_iff d hsym hultra ℓ i j).mp hC).resolve_left hij)
        have hvj : classVector d ℓ (thresholdClass d ℓ i) j = 0 :=
          if_neg (fun hc => hC hc.1)
        rw [hvj, mul_zero]
        simp [completion, hij, h]
  · intro C _ hC
    have hvi : classVector d ℓ C i = 0 := if_neg (fun hc => hC hc.1)
    rw [hvi, zero_mul]
  · simp

/-- A separate coordinate for each threshold and each nonsingleton class.
The product index preserves the multiplicity of a class repeated at many levels. -/
def gramVector (d : ι → ι → ℕ) (b : Fin (maxDepth d) × Finset ι) (i : ι) : ℝ :=
  classVector d (b.1.val + 1) b.2 i

lemma sum_thresholds {N n : ℕ} (hn : n ≤ N) :
    (∑ t : Fin N, if t.val + 1 ≤ n then (1 : ℝ) else 0) = (n : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => if t + 1 ≤ n then (1 : ℝ) else 0)]
  have hf : (Finset.range N).filter (fun t => t + 1 ≤ n) = Finset.range n := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_boole, hf, Finset.card_range]

/-- The explicit Gram identity, including the exact, nonuniform diagonal. -/
theorem completion_eq_gram (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (hdiag : ∀ i, d i i = 0)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (i j : ι) :
    (completion d i j : ℝ) =
      ∑ b : Fin (maxDepth d) × Finset ι, gramVector d b i * gramVector d b j := by
  symm
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ t : Fin (maxDepth d), if t.val + 1 ≤ completion d i j then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      exact classVector_gram d hsym hdiag hultra (t.val + 1) (Nat.succ_pos _) i j
    _ = (completion d i j : ℝ) := sum_thresholds (completion_le_maxDepth d i j)

/-- A finite sum-of-squares certificate for the completed kernel. -/
theorem completion_q_eq_sum_sq (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (hdiag : ∀ i, d i i = 0)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (x : ι → ℝ) :
    q (fun i j => (completion d i j : ℝ)) x =
      ∑ b : Fin (maxDepth d) × Finset ι, (∑ i, gramVector d b i * x i) ^ 2 := by
  simp_rw [completion_eq_gram d hsym hdiag hultra]
  exact E126Independent.q_gram_eq (gramVector d) x

/-- The row-maximum completion of an ultrametric similarity is PSD. -/
theorem completion_psd (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (hdiag : ∀ i, d i i = 0)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (x : ι → ℝ) : 0 ≤ q (fun i j => (completion d i j : ℝ)) x := by
  simpa only [← completion_eq_gram d hsym hdiag hultra] using
    E126Independent.q_gram_nonneg (gramVector d) x

/-- Congruence by a diagonal sign matrix; PSD in fact holds for arbitrary real
multipliers, without requiring them to be signs. -/
def signedCompletion (d : ι → ι → ℕ) (ε : ι → ℝ) (i j : ι) : ℝ :=
  ε i * ε j * (completion d i j : ℝ)

lemma signedCompletion_q (d : ι → ι → ℕ) (ε x : ι → ℝ) :
    q (signedCompletion d ε) x =
      q (fun i j => (completion d i j : ℝ)) (fun i => ε i * x i) := by
  unfold q
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [signedCompletion]
  ring

theorem signedCompletion_psd (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (hdiag : ∀ i, d i i = 0)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (ε x : ι → ℝ) : 0 ≤ q (signedCompletion d ε) x := by
  rw [signedCompletion_q]
  exact completion_psd d hsym hdiag hultra _

@[simp] lemma signedCompletion_diag (d : ι → ι → ℕ) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (i : ι) :
    signedCompletion d ε i i = (rowMax d i : ℝ) := by
  simp only [signedCompletion, completion_diag, ← pow_two, hε, one_mul]

lemma signedCompletion_offdiag (d : ι → ι → ℕ) (ε : ι → ℝ)
    (i j : ι) (hij : i ≠ j) :
    signedCompletion d ε i j = ε i * ε j * (d i j : ℝ) := by
  rw [signedCompletion, completion_offdiag d i j hij]

lemma signedCompletion_symm (d : ι → ι → ℕ) (hsym : ∀ i j, d i j = d j i)
    (ε : ι → ℝ) (i j : ι) : signedCompletion d ε i j = signedCompletion d ε j i := by
  unfold signedCompletion
  rw [completion_symm d hsym i j]
  ring

lemma signedCompletion_diag_nonneg (d : ι → ι → ℕ) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (i : ι) : 0 ≤ signedCompletion d ε i i := by
  rw [signedCompletion_diag d ε hε]
  exact rowMax_nonneg d i

lemma signedCompletion_diag_le (d : ι → ι → ℕ) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (i : ι) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ j, (d i j : ℝ) ≤ R) : signedCompletion d ε i i ≤ R := by
  rw [signedCompletion_diag d ε hε]
  exact rowMax_le d i hR h

/-- Unit signs preserve the magnitude of every completed entry. -/
lemma abs_signedCompletion (d : ι → ι → ℕ) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (i j : ι) :
    |signedCompletion d ε i j| = (completion d i j : ℝ) := by
  have habs (k : ι) : |ε k| = 1 := by
    rcases sq_eq_one_iff.mp (hε k) with h | h <;> simp [h]
  simp only [signedCompletion, abs_mul, habs, one_mul,
    abs_of_nonneg (completion_nonneg d i j)]

/-- The sign identity in the form expected by `signed_family_q_bound`. -/
lemma signedCompletion_sign_identity (d : ι → ι → ℕ) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (i j : ι) :
    |signedCompletion d ε i j| = ε i * ε j * signedCompletion d ε i j := by
  rw [abs_signedCompletion d ε hε]
  calc
    (completion d i j : ℝ) = ε i ^ 2 * ε j ^ 2 * (completion d i j : ℝ) := by
      rw [hε, hε, one_mul, one_mul]
    _ = ε i * ε j * signedCompletion d ε i j := by
      unfold signedCompletion
      ring

/-- A nonnegative scalar weight can be included without changing the PSD proof. -/
theorem weighted_signedCompletion_psd (d : ι → ι → ℕ)
    (hsym : ∀ i j, d i j = d j i) (hdiag : ∀ i, d i i = 0)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j)
    (ε : ι → ℝ) (w : ℝ) (hw : 0 ≤ w) (x : ι → ℝ) :
    0 ≤ q (fun i j => w * signedCompletion d ε i j) x := by
  have heq : q (fun i j => w * signedCompletion d ε i j) x =
      w * q (signedCompletion d ε) x := by
    simp only [q, Finset.mul_sum, mul_assoc]
  rw [heq]
  exact mul_nonneg hw (signedCompletion_psd d hsym hdiag hultra ε x)

end E126Ultrametric
