import FormalConjecturesUtil

/-!
# Small hitting sets

For a family of sets of size at least `r` in an `N`-element universe, a block of
`⌈N/r⌉` greedy choices hits at least half the constraints. Iterating gives a
hitting set with a logarithmic dependence on the number of constraints.
-/

namespace Erdos184.Core

variable {V I : Type*} [Fintype V] [DecidableEq V]

/-- The constraints still unhit by `H`. -/
private def missed (M : Finset I) (f : I → Finset V) (H : Finset V) : Finset I :=
  M.filter fun i => Disjoint H (f i)

/-- A vertex of maximum incidence hits at least a `1/R` fraction of `M`. -/
private theorem exists_greedy_vertex (M : Finset I) (f : I → Finset V) {r R : ℕ}
    (hV : 0 < Fintype.card V) (hr : 0 < r) (hR : Fintype.card V ≤ r * R)
    (hf : ∀ i ∈ M, r ≤ (f i).card) :
    ∃ v : V, M.card ≤ R * (M.filter fun i => v ∈ f i).card := by
  let degree (v : V) := (M.filter fun i => v ∈ f i).card
  have hu : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by simpa using hV)
  obtain ⟨v, _, hv⟩ := Finset.univ.exists_max_image degree hu
  refine ⟨v, Nat.le_of_mul_le_mul_left (c := r) ?_ hr⟩
  calc
    r * M.card = M.card * r := Nat.mul_comm _ _
    _ ≤ Finset.univ.card * degree v :=
      Finset.card_mul_le_card_mul (t := (Finset.univ : Finset V)) (fun i w => w ∈ f i)
        (fun i hi => by simpa [Finset.bipartiteAbove, Finset.filter_mem_eq_inter] using hf i hi)
        (fun w hw => hv w hw)
    _ ≤ (r * R) * degree v := Nat.mul_le_mul_right _ hR
    _ = r * (R * degree v) := Nat.mul_assoc _ _ _

/-- After `k` greedy choices, at most the fraction `R / (R + k)` remains unhit.
The invariant is written without division. -/
private theorem greedy_block (f : I → Finset V) {r R : ℕ}
    (hV : 0 < Fintype.card V) (hr : 0 < r) (hR : Fintype.card V ≤ r * R)
    (k : ℕ) (M : Finset I) (hf : ∀ i ∈ M, r ≤ (f i).card) :
    ∃ H : Finset V, H.card ≤ k ∧ (R + k) * (missed M f H).card ≤ R * M.card := by
  induction k generalizing M with
  | zero => exact ⟨∅, by simp, by simp [missed]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := exists_greedy_vertex M f hV hr hR hf
    let T := M.filter fun i => v ∉ f i
    obtain ⟨H, hH, hbalance⟩ := ih T fun i hi => hf i (Finset.mem_filter.mp hi).1
    have hmiss : missed M f (insert v H) = missed T f H := by
      ext i
      simp [missed, T, Finset.disjoint_insert_left, and_assoc]
    have hsub : (missed T f H).card ≤ M.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
    have hsplit : (M.filter fun i => v ∈ f i).card + T.card = M.card :=
      Finset.card_filter_add_card_filter_not (fun i => v ∈ f i)
    refine ⟨insert v H, (Finset.card_insert_le v H).trans (Nat.succ_le_succ hH), ?_⟩
    rw [hmiss]
    calc
      (R + (k + 1)) * (missed T f H).card =
          (R + k) * (missed T f H).card + (missed T f H).card := by ring
      _ ≤ R * T.card + R * (M.filter fun i => v ∈ f i).card :=
        Nat.add_le_add hbalance (hsub.trans hv)
      _ = R * M.card := by rw [← Nat.mul_add, Nat.add_comm T.card, hsplit]

/-- `k` blocks suffice when there are fewer than `2 ^ k` constraints. -/
private theorem cover_of_card_lt_pow (f : I → Finset V) {r R : ℕ}
    (hV : 0 < Fintype.card V) (hr : 0 < r) (hR : Fintype.card V ≤ r * R)
    (k : ℕ) (M : Finset I) (hf : ∀ i ∈ M, r ≤ (f i).card) (hM : M.card < 2 ^ k) :
    ∃ H : Finset V, H.card ≤ R * k ∧ ∀ i ∈ M, ¬ Disjoint H (f i) := by
  induction k generalizing M with
  | zero =>
    have h0 : M = ∅ := by simpa using hM
    subst M
    exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨A, hA, hbalance⟩ := greedy_block f hV hr hR R M hf
    let T := missed M f A
    have hhalf : 2 * T.card ≤ M.card := by
      refine Nat.le_of_mul_le_mul_left (c := R) ?_ (Nat.pos_of_mul_pos_left (hV.trans_le hR))
      simpa only [two_mul, Nat.mul_add, Nat.add_mul] using hbalance
    have hT : T.card < 2 ^ k := by
      rw [pow_succ] at hM
      omega
    obtain ⟨B, hB, hit⟩ := ih T (fun i hi => hf i (Finset.mem_filter.mp hi).1) hT
    refine ⟨B ∪ A, ?_, ?_⟩
    · calc
        (B ∪ A).card ≤ B.card + A.card := Finset.card_union_le _ _
        _ ≤ R * k + R := Nat.add_le_add hB hA
        _ = R * (k + 1) := (Nat.mul_succ _ _).symm
    · intro i hi hd
      obtain ⟨hdB, hdA⟩ := Finset.disjoint_union_left.mp hd
      exact hit i (Finset.mem_filter.mpr ⟨hi, hdA⟩) hdB

/-- If `r * R` bounds the universe size, there is a hitting set supported on the
union of the constraints, using at most `R` vertices per binary-logarithmic round. -/
theorem exists_small_hitting_set_of_card_le_mul (M : Finset I) (f : I → Finset V) {r R : ℕ}
    (hV : 0 < Fintype.card V) (hr : 0 < r) (hR : Fintype.card V ≤ r * R)
    (hf : ∀ i ∈ M, r ≤ (f i).card) :
    ∃ H : Finset V, H ⊆ M.biUnion f ∧ (∀ i ∈ M, (H ∩ f i).Nonempty) ∧
      H.card ≤ R * (Nat.log2 (M.card + 1) + 1) := by
  have hpow : M.card < 2 ^ (Nat.log2 (M.card + 1) + 1) :=
    (Nat.lt_succ_self M.card).trans Nat.lt_log2_self
  obtain ⟨H, hcard, hhit⟩ := cover_of_card_lt_pow f hV hr hR _ M hf hpow
  refine ⟨H ∩ M.biUnion f, Finset.inter_subset_right, ?_,
    (Finset.card_le_card Finset.inter_subset_left).trans hcard⟩
  intro i hi
  obtain ⟨v, hvH, hv⟩ := Finset.not_disjoint_iff.mp (hhit i hi)
  have hvU : v ∈ M.biUnion f := Finset.mem_biUnion.mpr ⟨i, hi, hv⟩
  exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvH, hvU⟩, hv⟩⟩

/-- A finite family of sets of size at least `r` has a hitting set of size at most
`⌈N/r⌉ * (log₂ (M.card + 1) + 1)`, where `N` is the universe size. Both the ceiling
division and the logarithm in the bound are operations on natural numbers. -/
theorem exists_small_hitting_set (M : Finset I) (f : I → Finset V) {r : ℕ}
    (hV : 0 < Fintype.card V) (hr : 0 < r) (hf : ∀ i ∈ M, r ≤ (f i).card) :
    ∃ H : Finset V, H ⊆ M.biUnion f ∧ (∀ i ∈ M, (H ∩ f i).Nonempty) ∧
      H.card ≤ (Fintype.card V ⌈/⌉ r) * (Nat.log2 (M.card + 1) + 1) :=
  exists_small_hitting_set_of_card_le_mul M f hV hr ((ceilDiv_le_iff_le_mul hr).mp le_rfl) hf

end Erdos184.Core
