import Submission.Erdos30Upper
import Submission.Erdos30Lower

/-!
# Exact threshold identities for Erdős problem 30

This file does not import the conjecture module.  `h` is definitionally the
same maximum-Sidon-cardinality function, and `threshold k` is the least
interval length containing `k` Sidon marks.  The results are exact and do
not prove either side of the conjectured asymptotic error.
-/

namespace Erdos30Threshold

open Filter

/-- Maximum Sidon cardinality in an interval of `N` positions. -/
noncomputable abbrev h (N : ℕ) : ℕ := Erdos30Partial.htest N

/-- Generic finite greedy extension establishes unboundedness without a
finite-field or other near-optimal construction. -/
private theorem exists_sidon_size (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ IsSidon (A : Set ℕ) ∧ ∀ x ∈ A, 1 ≤ x := by
  classical
  induction k with
  | zero =>
      refine ⟨∅, by simp, ?_, ?_⟩
      · simp [IsSidon]
      · simp
  | succ k ih =>
      obtain ⟨A, hcard, hsid, hpos⟩ := ih
      let x := Finset.greedySidon.go A hsid 1
      have hxpos : 1 ≤ x.val := x.property.1
      have hxnot : x.val ∉ A := x.property.2.1
      have hnew : IsSidon (↑(A ∪ {x.val}) : Set ℕ) := x.property.2.2
      refine ⟨A ∪ {x.val}, ?_, hnew, ?_⟩
      · have hu : A ∪ {x.val} = insert x.val A := by ext y; simp [or_comm]
        rw [hu, Finset.card_insert_of_notMem hxnot, hcard]
      · intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact hpos y hy
        · have hy' : y = x.val := Finset.mem_singleton.mp hy
          omega

private theorem h_unbounded (k : ℕ) : ∃ N : ℕ, k ≤ h N := by
  obtain ⟨A, hcard, hsid, hpos⟩ := exists_sidon_size k
  let N := A.sup id
  have hsub : A ⊆ Finset.Icc 1 N := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_sup (f := id) hx⟩
  have hmax := Erdos30Partial.sidon_card_le_max hsub hsid
  refine ⟨N, ?_⟩
  rw [hcard] at hmax
  exact hmax

/-- The least interval length for which `h` reaches `k`. -/
noncomputable def threshold (k : ℕ) : ℕ := Nat.find (h_unbounded k)

/-- At the threshold the desired cardinality is attained. -/
theorem le_h_threshold (k : ℕ) : k ≤ h (threshold k) :=
  Nat.find_spec (h_unbounded k)

/-- The threshold is at most every length at which cardinality `k` occurs. -/
theorem threshold_le {k N : ℕ} (hN : k ≤ h N) : threshold k ≤ N :=
  Nat.find_min' (h_unbounded k) hN

/-- Exact inverse relation between the maximum and its threshold. -/
theorem threshold_le_iff (k N : ℕ) : threshold k ≤ N ↔ k ≤ h N := by
  constructor
  · intro hN
    exact (le_h_threshold k).trans (Erdos30Partial.htest_monotone hN)
  · exact threshold_le

/-- No Sidon marks fit in an empty interval. -/
theorem h_zero : h 0 = 0 := by
  simp [h, Erdos30Partial.htest, Finset.maxSidonSubsetCard]

/-- The threshold for zero marks is zero. -/
theorem threshold_zero : threshold 0 = 0 := by
  have h := threshold_le (k := 0) (N := 0) (Nat.zero_le _)
  omega

/-- Every positive cardinality has a positive threshold. -/
theorem threshold_pos {k : ℕ} (hk : 0 < k) : 0 < threshold k := by
  by_contra hn
  have hz : threshold k = 0 := by omega
  have hs := le_h_threshold k
  rw [hz, h_zero] at hs
  omega

/-- At the first threshold for `k`, the maximum is exactly `k`, not larger. -/
theorem h_threshold (k : ℕ) : h (threshold k) = k := by
  by_cases hk : k = 0
  · simp [hk, threshold_zero, h_zero]
  · have hkpos : 0 < k := by omega
    have hpos := threshold_pos hkpos
    have hn : threshold k - 1 < threshold k := by omega
    have hprev : h (threshold k - 1) < k := by
      by_contra hcontra
      have hle : k ≤ h (threshold k - 1) := by omega
      have := threshold_le hle
      omega
    have hstep := Erdos30Partial.htest_succ_le (threshold k - 1)
    change h (threshold k - 1 + 1) ≤ h (threshold k - 1) + 1 at hstep
    have heq : threshold k - 1 + 1 = threshold k := by omega
    rw [heq] at hstep
    have hhit := le_h_threshold k
    omega

/-- The maximum immediately before a positive threshold is `k-1`. -/
theorem h_before_threshold {k : ℕ} (hk : 0 < k) :
    h (threshold k - 1) = k - 1 := by
  have hpos := threshold_pos hk
  have hprev : h (threshold k - 1) < k := by
    by_contra hcontra
    have hle : k ≤ h (threshold k - 1) := by omega
    have := threshold_le hle
    omega
  have hstep := Erdos30Partial.htest_succ_le (threshold k - 1)
  change h (threshold k - 1 + 1) ≤ h (threshold k - 1) + 1 at hstep
  have heq : threshold k - 1 + 1 = threshold k := by omega
  rw [heq, h_threshold] at hstep
  omega

/-- Successive cardinality thresholds are strictly increasing. -/
theorem threshold_lt_succ (k : ℕ) : threshold k < threshold (k+1) := by
  by_contra hn
  have hle : threshold (k+1) ≤ threshold k := by omega
  have hm := Erdos30Partial.htest_monotone hle
  change h (threshold (k+1)) ≤ h (threshold k) at hm
  rw [h_threshold, h_threshold] at hm
  omega

/-- A threshold cannot be smaller than the number of marks. -/
theorem card_le_threshold (k : ℕ) : k ≤ threshold k := by
  induction k with
  | zero => omega
  | succ k ih =>
      have ht := threshold_lt_succ k
      omega

/-- Translating a Sidon finset down by `c` preserves its Sidon property,
provided every mark is at least `c`. -/
private lemma sidon_image_sub {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    (c : ℕ) (hc : ∀ x ∈ A, c ≤ x) :
    IsSidon ((A.image (fun x : ℕ => x - c)) : Set ℕ) := by
  intro x hx y hy z hz w hw heq
  change x ∈ A.image (fun x : ℕ => x - c) at hx
  change y ∈ A.image (fun x : ℕ => x - c) at hy
  change z ∈ A.image (fun x : ℕ => x - c) at hz
  change w ∈ A.image (fun x : ℕ => x - c) at hw
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
  have hsum : x' + z' = y' + w' := by
    have hx := hc x' hx'
    have hy := hc y' hy'
    have hz := hc z' hz'
    have hw := hc w' hw'
    omega
  rcases hA x' hx' y' hy' z' hz' w' hw' hsum with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- The downward translation is injective on the finset. -/
private lemma card_image_sub {A : Finset ℕ} (c : ℕ)
    (hc : ∀ x ∈ A, c ≤ x) :
    (A.image (fun x : ℕ => x - c)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  change x - c = y - c at hxy
  have hx' := hc x hx
  have hy' := hc y hy
  omega

/-- Maximum Sidon cardinality is subadditive in the interval length. -/
theorem h_subadd (M N : ℕ) : h (M+N) ≤ h M + h N := by
  obtain ⟨A, hsub, hsidon, hcard⟩ :=
    Erdos30Upper.exists_max_sidon_subset (Finset.Icc 1 (M+N))
  change A.card = h (M+N) at hcard
  let B := A.filter (fun x => x ≤ M)
  let C := A.filter (fun x => M < x)
  have hpartition : B.card + C.card = A.card := by
    have hs := Finset.card_filter_add_card_filter_not (s := A) (fun x : ℕ => x ≤ M)
    simpa only [B, C, not_le] using hs
  have hBsub : B ⊆ Finset.Icc 1 M := by
    intro x hx
    have ⟨hxA, hxM⟩ := Finset.mem_filter.mp hx
    have hlo := (Finset.mem_Icc.mp (hsub hxA)).1
    exact Finset.mem_Icc.mpr ⟨hlo, hxM⟩
  have hBsidon : IsSidon (B : Set ℕ) :=
    Set.IsSidon.subset hsidon (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hB : B.card ≤ h M := Erdos30Partial.sidon_card_le_max hBsub hBsidon
  have hCbound : ∀ x ∈ C, M ≤ x := by
    intro x hx
    have hxM := (Finset.mem_filter.mp hx).2
    omega
  have hCsidon : IsSidon (C : Set ℕ) :=
    Set.IsSidon.subset hsidon (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  let D := C.image (fun x : ℕ => x - M)
  have hDsidon : IsSidon (D : Set ℕ) := sidon_image_sub hCsidon M hCbound
  have hDsub : D ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have ⟨hyA, hyM⟩ := Finset.mem_filter.mp hy
    have hhigh := (Finset.mem_Icc.mp (hsub hyA)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hDcard : D.card = C.card := card_image_sub M hCbound
  have hD : D.card ≤ h N := Erdos30Partial.sidon_card_le_max hDsub hDsidon
  omega

/-- Shifted superadditivity of the ruler thresholds. -/
theorem threshold_shift_superadd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    threshold a + threshold b - 1 ≤ threshold (a+b-1) := by
  have hA := threshold_pos ha
  have hB := threshold_pos hb
  have hs := h_subadd (threshold a - 1) (threshold b - 1)
  rw [h_before_threshold ha, h_before_threshold hb] at hs
  have hlt : h ((threshold a - 1)+(threshold b - 1)) < a+b-1 := by omega
  have ht : (threshold a - 1)+(threshold b - 1) < threshold (a+b-1) := by
    by_contra hn
    have hn' : threshold (a+b-1) ≤ (threshold a - 1)+(threshold b - 1) := by omega
    have hh := (threshold_le_iff (a+b-1) _).mp hn'
    omega
  omega

/-- Ordinary superadditivity of the thresholds, including the zero case. -/
theorem threshold_superadd (a b : ℕ) :
    threshold a + threshold b ≤ threshold (a+b) := by
  by_cases hb : b = 0
  · subst b
    simp [threshold_zero]
  · have hbpos : 0 < b := by omega
    have hs := threshold_shift_superadd (a := a+1) (b := b) (by omega) hbpos
    have hi : a + 1 + b - 1 = a+b := by omega
    rw [hi] at hs
    have hstep := threshold_lt_succ a
    omega

/-- For three or more marks, successive thresholds are separated by at
least two positions.  The proof uses both ends of an optimal ruler. -/
theorem threshold_gap_two {k : ℕ} (hk : 3 ≤ k) :
    threshold (k-1) + 2 ≤ threshold k := by
  have hp : 0 < k-1 := by omega
  have hstrict := threshold_lt_succ (k-1)
  have hkpred : k-1+1 = k := by omega
  rw [hkpred] at hstrict
  by_contra hbad
  have hnear : threshold k = threshold (k-1)+1 := by omega
  let N := threshold k
  have hN : 3 ≤ N := by
    have hc := card_le_threshold k
    dsimp [N]
    omega
  have hN1 : h (N-1) = k-1 := by
    dsimp [N]
    exact h_before_threshold (by omega)
  have hN2 : h (N-2) = k-2 := by
    have hi : N-2 = threshold (k-1)-1 := by dsimp [N]; omega
    rw [hi, h_before_threshold hp]
    omega
  obtain ⟨A, hsub, hsidon, hcard⟩ :=
    Erdos30Upper.exists_max_sidon_subset (Finset.Icc 1 N)
  change A.card = h N at hcard
  have hcardk : A.card = k := by
    change A.card = h (threshold k) at hcard
    rw [h_threshold] at hcard
    exact hcard
  have hlast : N ∈ A := by
    by_contra hn
    have hsmall : A ⊆ Finset.Icc 1 (N-1) := by
      intro x hx
      have hxN : x ≠ N := by
        intro he
        subst x
        exact hn hx
      have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub hx)
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
    have hmax := Erdos30Partial.sidon_card_le_max hsmall hsidon
    change A.card ≤ h (N-1) at hmax
    rw [hcardk, hN1] at hmax
    omega
  have hnext : N-1 ∈ A := by
    by_contra hn
    let S := A.erase N
    have hSsidon : IsSidon (S : Set ℕ) :=
      Set.IsSidon.subset hsidon (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    have hScard : S.card + 1 = k := by
      have hc := Finset.card_erase_add_one hlast
      dsimp [S]
      omega
    have hsmall : S ⊆ Finset.Icc 1 (N-2) := by
      intro x hx
      have ⟨hxN, hxA⟩ := Finset.mem_erase.mp hx
      have hxN1 : x ≠ N-1 := by
        intro he
        subst x
        exact hn hxA
      have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub hxA)
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
    have hmax := Erdos30Partial.sidon_card_le_max hsmall hSsidon
    change S.card ≤ h (N-2) at hmax
    rw [hN2] at hmax
    omega
  have hfirst : 1 ∈ A := by
    by_contra hn
    have hlow : ∀ x ∈ A, 1 ≤ x := by
      intro x hx
      exact (Finset.mem_Icc.mp (hsub hx)).1
    let S := A.image (fun x : ℕ => x-1)
    have hSsidon : IsSidon (S : Set ℕ) := sidon_image_sub hsidon 1 hlow
    have hScard : S.card = A.card := card_image_sub 1 hlow
    have hsmall : S ⊆ Finset.Icc 1 (N-1) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy1 : y ≠ 1 := by
        intro he
        subst y
        exact hn hy
      have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub hy)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmax := Erdos30Partial.sidon_card_le_max hsmall hSsidon
    change S.card ≤ h (N-1) at hmax
    rw [hScard, hcardk, hN1] at hmax
    omega
  have htwo : 2 ∉ A := by
    intro htwo
    have hsum : 1+N = 2+(N-1) := by omega
    have hh := hsidon 1 hfirst 2 htwo N hlast (N-1) hnext hsum
    rcases hh with hh | hh <;> omega
  let S := A.erase 1
  have hSsidon : IsSidon (S : Set ℕ) :=
    Set.IsSidon.subset hsidon (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  have hScard : S.card + 1 = k := by
    have hc := Finset.card_erase_add_one hfirst
    dsimp [S]
    omega
  have hlow : ∀ x ∈ S, 2 ≤ x := by
    intro x hx
    have ⟨hx1, hxA⟩ := Finset.mem_erase.mp hx
    have hx2 : x ≠ 2 := by
      intro he
      subst x
      exact htwo hxA
    have hlo := (Finset.mem_Icc.mp (hsub hxA)).1
    omega
  let D := S.image (fun x : ℕ => x-2)
  have hDsidon : IsSidon (D : Set ℕ) := sidon_image_sub hSsidon 2 hlow
  have hDcard : D.card = S.card := card_image_sub 2 hlow
  have hsmall : D ⊆ Finset.Icc 1 (N-2) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have ⟨hy1, hyA⟩ := Finset.mem_erase.mp hy
    have hy2 : y ≠ 2 := by
      intro he
      subst y
      exact htwo hyA
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub hyA)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmax := Erdos30Partial.sidon_card_le_max hsmall hDsidon
  change D.card ≤ h (N-2) at hmax
  rw [hDcard, hN2] at hmax
  omega




#print axioms threshold_le_iff
#print axioms h_threshold
#print axioms h_before_threshold
#print axioms threshold_lt_succ
#print axioms h_subadd
#print axioms threshold_shift_superadd
#print axioms threshold_superadd
#print axioms threshold_gap_two

end Erdos30Threshold
