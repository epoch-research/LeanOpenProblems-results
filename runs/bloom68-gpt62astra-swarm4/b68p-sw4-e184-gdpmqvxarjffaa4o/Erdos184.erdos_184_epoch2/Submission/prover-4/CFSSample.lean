import Submission.CFSTypes

/-! # A small sample meeting every large set many times

We double count incidences to choose a point hitting at least a `1/q` fraction of
any nonempty remaining family. A block of `q` choices reduces a family of size
less than `2 * T` to one of size less than `T`. We repeat this small hitting-set
construction on the parts of the sets outside the sample already chosen.
-/

namespace EG.CFS

variable {V ι : Type*} [DecidableEq V]

/-- Some point meets at least a `1/q` fraction of the sets. -/
private theorem greedy_point (X : Finset V) (A : Finset ι) (W : ι → Finset V)
    {d q : ℕ} (hd : 0 < d) (hX : X.card ≤ q * d) (hA : A.Nonempty)
    (hW : ∀ i ∈ A, W i ⊆ X ∧ d ≤ (W i).card) :
    ∃ x ∈ X, A.card ≤ q * (A.filter (fun i ↦ x ∈ W i)).card := by
  classical
  obtain ⟨i, hi⟩ := hA
  have hne : X.Nonempty := (Finset.card_pos.mp (hd.trans_le (hW i hi).2)).mono (hW i hi).1
  let hits := fun x : V ↦ (A.filter (fun j ↦ x ∈ W j)).card
  obtain ⟨x, hx, hxmax⟩ := X.exists_max_image hits hne
  have hdouble : A.card * d ≤ X.card * hits x := by
    apply Finset.card_mul_le_card_mul (fun j y ↦ y ∈ W j) _ hxmax
    intro j hj
    apply (hW j hj).2.trans (Finset.card_le_card ?_)
    intro y hy
    exact (Finset.mem_bipartiteAbove _).mpr ⟨(hW j hj).1 hy, hy⟩
  refine ⟨x, hx, Nat.le_of_mul_le_mul_right (c := d) ?_ hd⟩
  calc
    A.card * d ≤ X.card * hits x := hdouble
    _ ≤ (q * d) * hits x := Nat.mul_le_mul_right _ hX
    _ = (q * hits x) * d := by ac_rfl

/-- If at least `T` indices remain, each chosen point pays for `T` units of the
scaled cardinality `q * A.card`. Thus the displayed budget suffices to get below `T`. -/
private theorem greedy_block (X : Finset V) (W : ι → Finset V) {d q T : ℕ}
    (hd : 0 < d) (hX : X.card ≤ q * d) (hT : 0 < T) (b : ℕ) (A : Finset ι)
    (hW : ∀ i ∈ A, W i ⊆ X ∧ d ≤ (W i).card) (hb : q * A.card < (q + b) * T) :
    ∃ C ⊆ X, C.card ≤ b ∧ (A.filter (fun i ↦ Disjoint (W i) C)).card < T := by
  classical
  induction b generalizing A with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    simpa using Nat.lt_of_mul_lt_mul_left (by simpa using hb : q * A.card < q * T)
  | succ b ih =>
    by_cases hsmall : A.card < T
    · exact ⟨∅, Finset.empty_subset _, by simp, by simpa using hsmall⟩
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hhit⟩ := greedy_point X A W hd hX hA hW
    let R := A.filter (fun i ↦ x ∉ W i)
    have hsplit : (A.filter (fun i ↦ x ∈ W i)).card + R.card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have hb' : q * R.card < (q + b) * T := by
      have h : q * R.card + T < (q + b.succ) * T := calc
        q * R.card + T ≤ q * R.card + q * (A.filter (fun i ↦ x ∈ W i)).card :=
          Nat.add_le_add_left ((le_of_not_gt hsmall).trans hhit) _
        _ = q * A.card := by rw [← Nat.mul_add, Nat.add_comm R.card, hsplit]
        _ < _ := hb
      rw [Nat.add_succ, Nat.succ_mul] at h
      omega
    obtain ⟨C, hC, hc, hrem⟩ := ih R (fun i hi ↦ hW i (Finset.mem_filter.mp hi).1) hb'
    refine ⟨insert x C, Finset.insert_subset hx hC,
      (Finset.card_insert_le x C).trans (Nat.succ_le_succ hc), ?_⟩
    simpa only [R, Finset.filter_filter, Finset.disjoint_insert_right] using hrem

/-- A family of size strictly less than `2^k` has a hitting set of size at most `k*q`. -/
private theorem greedy_hit (X : Finset V) (W : ι → Finset V) {d q : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hX : X.card ≤ q * d) (k : ℕ) (A : Finset ι)
    (hA : A.card < 2 ^ k) (hW : ∀ i ∈ A, W i ⊆ X ∧ d ≤ (W i).card) :
    ∃ C ⊆ X, C.card ≤ k * q ∧ ∀ i ∈ A, ¬ Disjoint (W i) C := by
  classical
  induction k generalizing A with
  | zero =>
    have hempty : A = ∅ := Finset.card_eq_zero.mp (by simpa using hA)
    subst A
    exact ⟨∅, by simp⟩
  | succ k ih =>
    have hb : q * A.card < (q + q) * 2 ^ k := calc
      q * A.card < q * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hA hq
      _ = _ := by rw [pow_succ]; ring
    obtain ⟨B, hB, hsize, hrem⟩ := greedy_block X W hd hX (Nat.two_pow_pos k) q A hW hb
    obtain ⟨C, hC, hc, hhit⟩ := ih _ hrem (fun i hi ↦ hW i (Finset.mem_filter.mp hi).1)
    refine ⟨B ∪ C, Finset.union_subset hB hC, ?_, ?_⟩
    · have := Finset.card_union_le B C
      rw [Nat.succ_mul]
      omega
    · intro i hi hdis
      have hbdis := hdis.mono_right (show B ⊆ B ∪ C from Finset.subset_union_left)
      exact hhit i (Finset.mem_filter.mpr ⟨hi, hbdis⟩) (hdis.mono_right Finset.subset_union_right)

set_option exponentiation.threshold 400 in
/-- At the indicated scales we can afford a fresh hitting set in each of `r^81` rounds. -/
theorem sampler_eventually : ∃ r₀ : ℕ, ∀ r ≥ r₀, Sampler V r := by
  classical
  refine ⟨301, ?_⟩
  intro r hr X A hX hA hU
  have hrpos : 0 < r := by omega
  have hlog : A.card < 2 ^ (r ^ 2) := calc
    A.card ≤ r ^ 301 := hA
    _ < (2 ^ r) ^ 301 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    _ = 2 ^ (r * 301) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by simpa [pow_two] using Nat.mul_le_mul_left r hr)
  have hdensity : X.card ≤ r ^ 8 * r ^ 92 := by rwa [← pow_add]
  have hroom : r ^ 92 + r ^ 92 ≤ r ^ 93 := calc
    r ^ 92 + r ^ 92 = r ^ 92 * 2 := (Nat.mul_two _).symm
    _ ≤ r ^ 92 * r := Nat.mul_le_mul_left _ (by omega)
    _ = r ^ 93 := (pow_succ r 92).symm
  have build (n : ℕ) (hn : n ≤ r ^ 81) :
      ∃ B ⊆ X, B.card ≤ n * r ^ 10 ∧ ∀ U ∈ A, n ≤ (U ∩ B).card := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨B, hBX, hB, hprev⟩ := ih (by omega)
      have hsmall : B.card ≤ r ^ 92 := calc
        B.card ≤ n * r ^ 10 := hB
        _ ≤ r ^ 81 * r ^ 10 := Nat.mul_le_mul_right _ (by omega)
        _ = r ^ 91 := (pow_add r 81 10).symm
        _ ≤ r ^ 92 := Nat.pow_le_pow_right hrpos (by decide)
      have hdiff (U : Finset V) (hu : U ∈ A) : U \ B ⊆ X ∧ r ^ 92 ≤ (U \ B).card := by
        refine ⟨Finset.sdiff_subset.trans (hU U hu).1, ?_⟩
        have hcard : U.card ≤ (U \ B).card + B.card := Finset.card_le_card_sdiff_add_card
        have := (hU U hu).2
        omega
      obtain ⟨C, hCX, hc, hhit⟩ := greedy_hit X (fun U : Finset V ↦ U \ B)
        (Nat.pow_pos hrpos) (Nat.pow_pos hrpos) hdensity (r ^ 2) A hlog hdiff
      have hC : C.card ≤ r ^ 10 := hc.trans_eq (pow_add r 2 8).symm
      refine ⟨B ∪ C, Finset.union_subset hBX hCX, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (Finset.card_union_le B C).trans (Nat.add_le_add hB hC)
      · intro U hu
        obtain ⟨x, hxdiff, hxC⟩ := Finset.not_disjoint_iff.mp (hhit U hu)
        obtain ⟨hxU, hxB⟩ := Finset.mem_sdiff.mp hxdiff
        have hnot : x ∉ U ∩ B := fun hx ↦ hxB (Finset.mem_inter.mp hx).2
        have hins : insert x (U ∩ B) ⊆ U ∩ (B ∪ C) :=
          Finset.insert_subset (Finset.mem_inter.mpr ⟨hxU, Finset.mem_union_right B hxC⟩)
            (Finset.inter_subset_inter (Finset.Subset.refl U) Finset.subset_union_left)
        have hle := Finset.card_le_card hins
        rw [Finset.card_insert_of_notMem hnot] at hle
        exact (Nat.succ_le_succ (hprev U hu)).trans hle
  obtain ⟨B, hBX, hB, hhit⟩ := build (r ^ 81) le_rfl
  refine ⟨B, hBX, hB.trans ?_, hhit⟩
  calc r ^ 81 * r ^ 10 = r ^ 91 := (pow_add r 81 10).symm
       _ ≤ r ^ 95 := Nat.pow_le_pow_right hrpos (by decide)

end EG.CFS
