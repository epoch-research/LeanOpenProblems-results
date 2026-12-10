import FormalConjecturesUtil

/-! # Bounded-support finite constraint kernels

A failed finite-support constraint can be repaired by extending a candidate set
only if some new element of the support is added. Branching on such elements
produces a bounded finite obstruction to solutions of bounded cardinality.
-/

namespace ConstraintKernel

universe u v
variable {E : Type u} {I : Type v}

/-- The number of constraint nodes in a depth-`d`, branching-at-most-`L` tree. -/
def bound (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 1 + L * bound L d

@[simp] theorem bound_zero (L : ℕ) : bound L 0 = 0 := rfl
@[simp] theorem bound_succ (L d : ℕ) : bound L (d + 1) = 1 + L * bound L d := rfl

theorem bound_eq_sum (L d : ℕ) : bound L d = ∑ i ∈ Finset.range d, L ^ i := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [bound_succ, ih, Finset.sum_range_succ']
      simp only [pow_succ', pow_zero, ← Finset.mul_sum, Nat.add_comm]

theorem mul_bound_eq_sum (L d : ℕ) :
    L * bound L d = ∑ i ∈ Finset.range d, L ^ (i + 1) := by
  rw [bound_eq_sum, Finset.mul_sum]
  simp only [pow_succ']

/-- Abstract bounded-support constraint kernel. The locality hypothesis says
that repairing a violated constraint by enlarging a candidate requires adding
an element of that constraint's support. -/
theorem exists_kernel (support : I → Finset E) (bad : Finset E → I → Prop)
    {L d : ℕ} (h_rank : ∀ i, (support i).card ≤ L)
    (h_local : ∀ (S T : Finset E) (i : I), S ⊆ T → bad S i → ¬ bad T i →
      ∃ x ∈ support i, x ∈ T ∧ x ∉ S)
    (h_no : ∀ S : Finset E, S.card < d → ∃ i, bad S i) :
    ∃ C : Finset I, C.card ≤ bound L d ∧
      ∀ T : Finset E, T.card < d → ∃ i ∈ C, bad T i := by
  classical
  have aux : ∀ k (S : Finset E), S.card + k ≤ d →
      ∃ C : Finset I, C.card ≤ bound L k ∧
        ∀ T : Finset E, S ⊆ T → T.card < S.card + k → ∃ i ∈ C, bad T i := by
    intro k
    induction k with
    | zero =>
        intro S hSd
        refine ⟨∅, by simp, ?_⟩
        intro T hST hT
        have := Finset.card_le_card hST
        omega
    | succ k ih =>
        intro S hSd
        obtain ⟨i, hi⟩ := h_no S (by omega)
        let A := support i \ S
        have hAcard : A.card ≤ L := (Finset.card_le_card Finset.sdiff_subset).trans (h_rank i)
        have children (x : E) : ∃ C : Finset I, C.card ≤ bound L k ∧
            ∀ T : Finset E, insert x S ⊆ T → T.card < S.card + (k + 1) →
              x ∈ A → ∃ j ∈ C, bad T j := by
          by_cases hx : x ∈ A
          · have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
            have hScard : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
            obtain ⟨C, hC, hCT⟩ := ih (insert x S) (by omega)
            refine ⟨C, hC, ?_⟩
            intro T hST hT _
            exact hCT T hST (by omega)
          · exact ⟨∅, by simp, fun _ _ _ hx' => (hx hx').elim⟩
        choose C hC hCT using children
        refine ⟨insert i (A.biUnion C), ?_, ?_⟩
        · have hs : (∑ x ∈ A, (C x).card) ≤ A.card * bound L k := by
            calc
              _ ≤ ∑ _x ∈ A, bound L k := Finset.sum_le_sum (fun x _ => hC x)
              _ = _ := by simp
          calc
            (insert i (A.biUnion C)).card ≤ (A.biUnion C).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ (∑ x ∈ A, (C x).card) + 1 :=
              Nat.add_le_add_right Finset.card_biUnion_le 1
            _ ≤ A.card * bound L k + 1 := Nat.add_le_add_right hs 1
            _ ≤ L * bound L k + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hAcard) 1
            _ = bound L (k + 1) := by simp [Nat.add_comm]
        · intro T hST hT
          by_cases hTi : bad T i
          · exact ⟨i, Finset.mem_insert_self _ _, hTi⟩
          · obtain ⟨x, hxi, hxT, hxS⟩ := h_local S T i hST hi hTi
            have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨hxi, hxS⟩
            obtain ⟨j, hjC, hj⟩ := hCT x T
              (Finset.insert_subset_iff.mpr ⟨hxT, hST⟩) hT hxA
            exact ⟨j, Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨x, hxA, hjC⟩), hj⟩
  obtain ⟨C, hC, hCT⟩ := aux d ∅ (by simp)
  refine ⟨C, hC, ?_⟩
  intro T hT
  exact hCT T (Finset.empty_subset _) (by simpa using hT)

/-- Ground-set form of the bounded-support constraint kernel. -/
theorem exists_ground (support : I → Finset E) (bad : Finset E → I → Prop)
    {L d : ℕ} (h_rank : ∀ i, (support i).card ≤ L)
    (h_local : ∀ (S T : Finset E) (i : I), S ⊆ T → bad S i → ¬ bad T i →
      ∃ x ∈ support i, x ∈ T ∧ x ∉ S)
    (h_no : ∀ S : Finset E, S.card < d → ∃ i, bad S i) :
    ∃ X : Finset E, X.card ≤ ∑ i ∈ Finset.range d, L ^ (i + 1) ∧
      ∀ T : Finset E, T.card < d → ∃ i, support i ⊆ X ∧ bad T i := by
  classical
  obtain ⟨C, hC, hCT⟩ := exists_kernel support bad h_rank h_local h_no
  refine ⟨C.biUnion support, ?_, ?_⟩
  · calc
      (C.biUnion support).card ≤ ∑ i ∈ C, (support i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ C, L := Finset.sum_le_sum (fun i _ => h_rank i)
      _ = L * C.card := by simp [Nat.mul_comm]
      _ ≤ L * bound L d := Nat.mul_le_mul_left L hC
      _ = _ := mul_bound_eq_sum L d
  · intro T hT
    obtain ⟨i, hiC, hi⟩ := hCT T hT
    exact ⟨i, Finset.subset_biUnion_of_mem support hiC, hi⟩

end ConstraintKernel

namespace ConstraintKernel

universe u v
variable {E : Type u} {I : Type v}

open Classical in
/-- The parity with which a candidate subset meets a constraint support. -/
noncomputable def parity (S A : Finset E) : ZMod 2 :=
  ∑ x ∈ A, if x ∈ S then 1 else 0

/-- Agreement on a constraint support preserves its parity. -/
theorem parity_congr {S T A : Finset E}
    (h : ∀ x ∈ A, x ∈ S ↔ x ∈ T) : parity S A = parity T A := by
  classical
  unfold parity
  apply Finset.sum_congr rfl
  intro x hx
  simp only [h x hx]

/-- A repaired parity violation under set extension requires a new support element. -/
theorem parity_violation_local {S T A : Finset E} {r : ZMod 2}
    (hST : S ⊆ T) (hS : parity S A ≠ r) (hT : parity T A = r) :
    ∃ x ∈ A, x ∈ T ∧ x ∉ S := by
  classical
  by_contra hn
  push Not at hn
  have h : parity S A = parity T A := parity_congr (fun x hx =>
    ⟨fun hxS => hST hxS, fun hxT => hn x hx hxT⟩)
  exact hS (h.trans hT)

/-- A parity-equation system with supports of size at most `L` and no solution
of size less than `d` has a bounded finite ground obstruction. -/
theorem exists_parity_ground (support : I → Finset E) (rhs : I → ZMod 2)
    {L d : ℕ} (h_rank : ∀ i, (support i).card ≤ L)
    (h_no : ∀ S : Finset E, S.card < d → ∃ i, parity S (support i) ≠ rhs i) :
    ∃ X : Finset E, X.card ≤ ∑ i ∈ Finset.range d, L ^ (i + 1) ∧
      ∀ T : Finset E, T.card < d →
        ∃ i, support i ⊆ X ∧ parity T (support i) ≠ rhs i := by
  classical
  apply exists_ground support (fun S i => parity S (support i) ≠ rhs i) h_rank
  · intro S T i hST hS hT
    exact parity_violation_local hST hS (not_not.mp hT)
  · exact h_no

end ConstraintKernel

