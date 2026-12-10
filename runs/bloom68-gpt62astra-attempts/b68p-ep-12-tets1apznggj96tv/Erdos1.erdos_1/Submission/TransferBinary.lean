import Submission.TransferDigits

/-!
# Binary expansion of a digit row

Expand each absolute coefficient of a `2^k`-digit row into `k` binary
weights. Subsets are decoded coordinate by coordinate. Injectivity on
indexed subsets implies that all singleton weights are distinct and
positive, so the output is a genuine Finset of the stated cardinality.
-/

namespace Erdos1.TreeTransfer

open Finset Matrix

/-- Local copy of the powerset predicate. It is definitionally equal to
`Erdos1.IsSumDistinctSet`, so the transfer does not import the spec or
refer to either of its conjecture declarations. -/
abbrev CertifiedSet (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

variable {ι : Type*} [Fintype ι] {k q : ℕ}

/-- Changing coordinate signs preserves the no-short-relation criterion. -/
lemma NoShort.natAbs {a : ι → ℤ} (h : NoShort a q) :
    NoShort (fun i => ((a i).natAbs : ℤ)) q := by
  intro x hx hsmall
  let y (i : ι) := if a i < 0 then -x i else x i
  have he : y ⬝ᵥ a = x ⬝ᵥ (fun i => ((a i).natAbs : ℤ)) := by
    apply sum_congr rfl
    intro i _
    by_cases hn : a i < 0
    · simp [y, hn, abs_of_neg hn]
    · simp [y, hn, abs_of_nonneg (le_of_not_gt hn)]
  have hy := h y (he.trans hx) fun i => by by_cases hn : a i < 0 <;> simpa [y, hn] using hsmall i
  funext i
  have hi := congrFun hy i
  by_cases hn : a i < 0 <;> simpa [y, hn] using hi

private def bitValue (s : Finset (Fin k)) : ℕ := ∑ j ∈ s, 2 ^ (j : ℕ)

private lemma bitValue_image (s : Finset (Fin k)) :
    (∑ j ∈ s.image Fin.val, 2^j) = bitValue s := sum_image Fin.val_injective.injOn

private lemma bitValue_lt (s : Finset (Fin k)) : bitValue s < 2^k := by
  rw [← bitValue_image]
  apply Nat.geomSum_lt (by decide)
  rintro j hj
  obtain ⟨u, -, rfl⟩ := mem_image.mp hj
  exact u.isLt

private lemma bitValue_inj : Function.Injective (bitValue (k := k)) := by
  intro s t h
  apply image_injective Fin.val_injective
  exact geomSum_injective (n := 2) le_rfl ((bitValue_image s).trans (h.trans (bitValue_image t).symm))

private def bits [DecidableEq ι] (s : Finset (ι × Fin k)) (i : ι) :=
  univ.filter (fun j : Fin k => (i,j) ∈ s)

private def digit [DecidableEq ι] (s : Finset (ι × Fin k)) (i : ι) := bitValue (bits s i)

omit [Fintype ι] in
private lemma digit_inj [DecidableEq ι] : Function.Injective (digit (ι := ι) (k := k)) := by
  intro s t h
  ext ⟨i,j⟩
  have he : bits s i = bits t i := bitValue_inj (congrFun h i)
  simpa [bits] using (show j ∈ bits s i ↔ j ∈ bits t i by rw [he])

private lemma digit_sum [DecidableEq ι] (b : ι → ℕ) (s : Finset (ι × Fin k)) :
    (∑ i, b i * digit s i) = ∑ p ∈ s, b p.1 * 2 ^ (p.2 : ℕ) := by
  calc
    _ = ∑ i, ∑ j : Fin k, if (i,j) ∈ s then b i * 2^(j : ℕ) else 0 := by
      simp [digit, bitValue, bits, sum_filter, mul_sum, mul_ite]
    _ = ∑ p : ι × Fin k, if p ∈ s then b p.1 * 2 ^ (p.2 : ℕ) else 0 :=
      (Fintype.sum_prod_type (fun p : ι × Fin k => if p ∈ s then b p.1 * 2 ^ (p.2 : ℕ) else 0)).symm
    _ = _ := by simp [sum_ite_mem]

/-- All indexed subsets of the expanded row have different sums. -/
theorem NoShort.binary_injective {a : ι → ℤ} (h : NoShort a (2^k)) :
    Function.Injective (fun s : Finset (ι × Fin k) => ∑ p ∈ s, (a p.1).natAbs * 2^(p.2 : ℕ)) := by
  classical
  let b (i : ι) := (a i).natAbs
  intro s t heq
  have hd : ∑ i, b i * digit s i = ∑ i, b i * digit t i := by simpa only [digit_sum] using heq
  let x (i : ι) : ℤ := (digit s i : ℤ) - digit t i
  have hx : x ⬝ᵥ (fun i => (b i : ℤ)) = 0 := by
    have hh : (∑ i, (b i : ℤ) * digit s i) = ∑ i, (b i : ℤ) * digit t i := by exact_mod_cast hd
    simpa [dotProduct, x, sub_mul, mul_sub, sum_sub_distrib, mul_comm] using sub_eq_zero.mpr hh
  have hsmall (i : ι) : |x i| < ((2^k : ℕ) : ℤ) := by
    have h1 := bitValue_lt (bits s i)
    have h2 := bitValue_lt (bits t i)
    change digit s i < 2^k at h1; change digit t i < 2^k at h2
    have h1' : (digit s i : ℤ) < (2 : ℤ)^k := by exact_mod_cast h1
    have h2' : (digit t i : ℤ) < (2 : ℤ)^k := by exact_mod_cast h2
    rw [abs_lt, Nat.cast_pow]; change -(2 : ℤ)^k < (digit s i : ℤ) - digit t i ∧ _
    dsimp only [x]; omega
  have hzero := h.natAbs x hx hsmall
  apply digit_inj
  funext i
  have hi : (digit s i : ℤ) - digit t i = 0 := congrFun hzero i
  omega

/-- Pass from indexed weights to the Spec's powerset formulation. -/
private lemma indexed_to_finset {I : Type*} [Fintype I] (w : I → ℕ)
    (hw : Function.Injective (fun s : Finset I => s.sum w)) (N : ℕ) (hN : ∀ i, w i ≤ N) :
    CertifiedSet (univ.image w) N ∧ (univ.image w).card = Fintype.card I := by
  classical
  have hwi : Function.Injective w := by
    intro i j he
    exact singleton_inj.mp (hw (a₁ := {i}) (a₂ := {j}) (by simpa using he))
  have hpos (i : I) : 0 < w i := by
    by_contra! he
    have hbad := hw (a₁ := {i}) (a₂ := ∅) (by simp [Nat.eq_zero_of_le_zero he])
    simp at hbad
  refine ⟨⟨?_, ?_⟩, by simp [card_image_of_injective _ hwi]⟩
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr ⟨hpos i, hN i⟩
  · intro S T he
    have hs := mem_powerset.mp S.prop
    have ht := mem_powerset.mp T.prop
    obtain ⟨s, -, es⟩ := subset_image_iff.mp hs
    obtain ⟨t, -, et⟩ := subset_image_iff.mp ht
    change S.val.sum id = T.val.sum id at he
    rw [← es, ← et, sum_image hwi.injOn, sum_image hwi.injOn] at he
    exact Subtype.ext (es.symm.trans ((congrArg (image w) (hw he)).trans et))

/-- A `2^(k+1)`-digit row of length `d+1` gives ` (d+1)*(k+1)` positive
binary weights. The maximum is exactly `2^k` times the largest absolute coefficient. -/
theorem binary_expansion {d : ℕ} (a : Fin (d+1) → ℤ) (k : ℕ) (h : NoShort a (2^(k+1))) :
    ∃ (A : Finset ℕ) (j : Fin (d+1)),
      CertifiedSet A ((a j).natAbs * 2^k) ∧ (a j).natAbs * 2^k ∈ A ∧
      A.card = (d+1)*(k+1) ∧ ∀ i, (a i).natAbs ≤ (a j).natAbs := by
  classical
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => (a i).natAbs) univ_nonempty
  let w (p : Fin (d+1) × Fin (k+1)) := (a p.1).natAbs * 2^(p.2 : ℕ)
  have hle (p : Fin (d+1) × Fin (k+1)) : w p ≤ (a j).natAbs * 2^k :=
    Nat.mul_le_mul (hj _ (mem_univ _)) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.2.isLt))
  obtain ⟨hs, hc⟩ := indexed_to_finset w h.binary_injective _ hle
  refine ⟨univ.image w, j, hs, mem_image_of_mem w (mem_univ (j, Fin.last k)), ?_, fun i => hj i (mem_univ i)⟩
  simpa using hc

end Erdos1.TreeTransfer
