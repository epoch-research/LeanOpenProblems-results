import FormalConjecturesUtil

/-!
# Finite packing with bounded conflicts

A maximum-cardinality compatible subset covers the original finite set by its
conflict neighborhoods. Bounding those neighborhoods gives the finite greedy
packing inequality.

Families of finite interiors are indexed by their members, not by the interiors
as sets. Thus different members with equal interiors are still counted separately.
Empty interiors are allowed: their only conflict is equality of indices, which
explains the factor `max 1 (a * D)` in the fully general statement. The factor
`a * D` suffices when it is positive, when all interiors are nonempty, or (for the
threshold conclusion) when the requested size is also at most the family size.
-/

namespace Erdos571Proof

/-- A finite preimage of a set has size at most the number of target values times
an upper bound on the size of each fiber. This counts indices, not distinct images. -/
theorem card_filter_mem_le_of_fiber_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (u : Finset β) (f : α → β) (D : ℕ)
    (hfiber : ∀ y ∈ u, (s.filter (fun x => f x = y)).card ≤ D) :
    (s.filter (fun x => f x ∈ u)).card ≤ u.card * D := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter s u f]
  calc
    (∑ y ∈ u, (s.filter (fun x => f x = y)).card) ≤ ∑ _y ∈ u, D :=
      Finset.sum_le_sum hfiber
    _ = u.card * D := by simp

/-- Choose a largest compatible subset. By maximality, its conflict neighborhoods
cover `s`; summing their cardinality bounds proves the packing inequality.
Reflexivity and symmetry are required only on `s`. -/
theorem finite_greedy_packing {α : Type*} [DecidableEq α]
    (s : Finset α) (C : α → α → Prop) [DecidableRel C] (B : ℕ)
    (hrefl : ∀ x ∈ s, C x x)
    (hsymm : ∀ x ∈ s, ∀ y ∈ s, C x y → C y x)
    (hbound : ∀ x ∈ s, (s.filter (C x)).card ≤ B) :
    ∃ t : Finset α, t ⊆ s ∧
      (t : Set α).Pairwise (fun x y => ¬ C x y) ∧ s.card ≤ B * t.card := by
  classical
  let candidates : Finset (Finset α) := s.powerset.filter
    (fun (t : Finset α) => (t : Set α).Pairwise (fun x y => ¬ C x y))
  have hempty : (∅ : Finset α) ∈ candidates := by simp [candidates]
  obtain ⟨t, ht, hmax⟩ :=
    Finset.exists_max_image candidates Finset.card ⟨∅, hempty⟩
  have hts : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hpair : (t : Set α).Pairwise (fun x y => ¬ C x y) :=
    (Finset.mem_filter.mp ht).2
  have hcover : ∀ x ∈ s, ∃ y ∈ t, C y x := by
    intro x hx
    by_contra hnone
    have hnot : ∀ y ∈ t, ¬ C y x := by
      intro y hy hyx
      exact hnone ⟨y, hy, hyx⟩
    have hxnot : x ∉ t := fun hxt => hnot x hxt (hrefl x hx)
    have hinsert : insert x t ∈ candidates := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_powerset.mpr (Finset.insert_subset hx hts)
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hpair, ?_⟩
        intro y hy _
        exact ⟨fun hxy => hnot y hy (hsymm x hx y (hts hy) hxy), hnot y hy⟩
    have hle := hmax (insert x t) hinsert
    rw [Finset.card_insert_of_notMem hxnot] at hle
    omega
  refine ⟨t, hts, hpair, ?_⟩
  have hsub : s ⊆ t.biUnion (fun x => s.filter (C x)) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hx, hyx⟩⟩
  calc
    s.card ≤ (t.biUnion (fun x => s.filter (C x))).card := Finset.card_le_card hsub
    _ ≤ t.card * B := Finset.card_biUnion_le_card_mul t _ B
      (fun x hx => hbound x (hts hx))
    _ = B * t.card := Nat.mul_comm _ _

private theorem le_of_le_mul_of_pred_mul_lt {N B t k : ℕ}
    (hbound : N ≤ B * k) (hlarge : (t - 1) * B < N) : t ≤ k := by
  by_contra h
  have hk : k ≤ t - 1 := by omega
  have hupper : N ≤ (t - 1) * B := calc
    N ≤ B * k := hbound
    _ ≤ B * (t - 1) := Nat.mul_le_mul_left B hk
    _ = (t - 1) * B := Nat.mul_comm _ _
  exact (not_lt_of_ge hupper) hlarge

/-- The threshold form of `finite_greedy_packing`, including `t = 0` and `B = 0`. -/
theorem finite_greedy_packing_of_card_gt {α : Type*} [DecidableEq α]
    (s : Finset α) (C : α → α → Prop) [DecidableRel C] (B t : ℕ)
    (hrefl : ∀ x ∈ s, C x x)
    (hsymm : ∀ x ∈ s, ∀ y ∈ s, C x y → C y x)
    (hbound : ∀ x ∈ s, (s.filter (C x)).card ≤ B)
    (hlarge : (t - 1) * B < s.card) :
    ∃ u : Finset α, u ⊆ s ∧
      (u : Set α).Pairwise (fun x y => ¬ C x y) ∧ t ≤ u.card := by
  obtain ⟨u, hus, hpair, hcard⟩ := finite_greedy_packing s C B hrefl hsymm hbound
  exact ⟨u, hus, hpair, le_of_le_mul_of_pred_mul_lt hcard hlarge⟩

/-- At most `U.card * D` indexed interiors meet `U`, if every vertex of `U`
belongs to at most `D` members. -/
theorem card_filter_not_disjoint_le {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (A : Finset ι) (S : ι → Finset V) (U : Finset V) (D : ℕ)
    (hdegree : ∀ v ∈ U, (A.filter (fun x => v ∈ S x)).card ≤ D) :
    (A.filter (fun x => ¬ Disjoint U (S x))).card ≤ U.card * D := by
  classical
  have hsub : A.filter (fun x => ¬ Disjoint U (S x)) ⊆
      U.biUnion (fun v => A.filter (fun x => v ∈ S x)) := by
    intro x hx
    obtain ⟨hxA, hxmeet⟩ := Finset.mem_filter.mp hx
    obtain ⟨v, hvU, hvS⟩ := Finset.not_disjoint_iff.mp hxmeet
    exact Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨hxA, hvS⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul U _ D hdegree)

/-- Packing indexed finite interiors, with no nonemptiness or positivity assumptions.
Equality of indices is included in the conflict relation to handle empty interiors. -/
theorem finite_disjoint_packing {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (A : Finset ι) (S : ι → Finset V) (a D : ℕ)
    (hsize : ∀ x ∈ A, (S x).card ≤ a)
    (hdegree : ∀ v, (A.filter (fun x => v ∈ S x)).card ≤ D) :
    ∃ T : Finset ι, T ⊆ A ∧ (T : Set ι).PairwiseDisjoint S ∧
      A.card ≤ max 1 (a * D) * T.card := by
  classical
  let C : ι → ι → Prop := fun x y => x = y ∨ ¬ Disjoint (S x) (S y)
  have hrefl : ∀ x ∈ A, C x x := fun _ _ => Or.inl rfl
  have hsymm : ∀ x ∈ A, ∀ y ∈ A, C x y → C y x := by
    intro x _ y _ h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (fun hd => h hd.symm)
  have hbound : ∀ x ∈ A, (A.filter (C x)).card ≤ max 1 (a * D) := by
    intro x hx
    by_cases hempty : S x = ∅
    · have heq : A.filter (C x) = {x} := by
        simp [C, hempty, Finset.filter_eq, hx]
      rw [heq, Finset.card_singleton]
      exact le_max_left _ _
    · have hself : ¬ Disjoint (S x) (S x) := by
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        exact Finset.not_disjoint_iff.mpr ⟨v, hv, hv⟩
      have heq : A.filter (C x) = A.filter (fun y => ¬ Disjoint (S x) (S y)) := by
        apply Finset.filter_congr
        intro y _
        constructor
        · rintro (h | h)
          · subst y
            exact hself
          · exact h
        · exact Or.inr
      rw [heq]
      calc
        (A.filter (fun y => ¬ Disjoint (S x) (S y))).card ≤ (S x).card * D :=
          card_filter_not_disjoint_le A S (S x) D (fun v _ => hdegree v)
        _ ≤ a * D := Nat.mul_le_mul_right D (hsize x hx)
        _ ≤ max 1 (a * D) := le_max_right _ _
  obtain ⟨T, hTA, hpair, hcard⟩ :=
    finite_greedy_packing A C (max 1 (a * D)) hrefl hsymm hbound
  refine ⟨T, hTA, ?_, hcard⟩
  intro x hx y hy hxy
  exact not_not.mp (fun h => hpair hx hy hxy (Or.inr h))

/-- For nonempty interiors the intersection conflict relation is already reflexive,
so there is no need to replace `a * D` by `max 1 (a * D)`. -/
theorem finite_disjoint_packing_of_nonempty {ι V : Type*}
    [DecidableEq ι] [DecidableEq V]
    (A : Finset ι) (S : ι → Finset V) (a D : ℕ)
    (hne : ∀ x ∈ A, (S x).Nonempty)
    (hsize : ∀ x ∈ A, (S x).card ≤ a)
    (hdegree : ∀ v, (A.filter (fun x => v ∈ S x)).card ≤ D) :
    ∃ T : Finset ι, T ⊆ A ∧ (T : Set ι).PairwiseDisjoint S ∧
      A.card ≤ a * D * T.card := by
  classical
  obtain ⟨T, hTA, hpair, hcard⟩ :=
    finite_greedy_packing A (fun x y => ¬ Disjoint (S x) (S y)) (a * D)
      (fun x hx => by
        obtain ⟨v, hv⟩ := hne x hx
        exact Finset.not_disjoint_iff.mpr ⟨v, hv, hv⟩)
      (fun _ _ _ _ h hd => h hd.symm)
      (fun x hx => (card_filter_not_disjoint_le A S (S x) D
        (fun v _ => hdegree v)).trans (Nat.mul_le_mul_right D (hsize x hx)))
  refine ⟨T, hTA, ?_, hcard⟩
  intro x hx y hy hxy
  exact not_not.mp (hpair hx hy hxy)

/-- The fully general threshold for a disjoint subfamily, allowing empty interiors
and zero values of either bound. -/
theorem exists_disjoint_subfamily_of_card_gt_max {ι V : Type*}
    [DecidableEq ι] [DecidableEq V]
    (A : Finset ι) (S : ι → Finset V) (a D t : ℕ)
    (hsize : ∀ x ∈ A, (S x).card ≤ a)
    (hdegree : ∀ v, (A.filter (fun x => v ∈ S x)).card ≤ D)
    (hlarge : (t - 1) * max 1 (a * D) < A.card) :
    ∃ T : Finset ι, T ⊆ A ∧ (T : Set ι).PairwiseDisjoint S ∧ t ≤ T.card := by
  obtain ⟨T, hTA, hpair, hcard⟩ := finite_disjoint_packing A S a D hsize hdegree
  exact ⟨T, hTA, hpair, le_of_le_mul_of_pred_mul_lt hcard hlarge⟩

/-- The usual `(t - 1) * a * D` threshold. Empty interiors are permitted;
positivity of the product ensures that they each cost at most the same bound. -/
theorem exists_disjoint_subfamily_of_card_gt {ι V : Type*}
    [DecidableEq ι] [DecidableEq V]
    (A : Finset ι) (S : ι → Finset V) (a D t : ℕ)
    (hpos : 0 < a * D)
    (hsize : ∀ x ∈ A, (S x).card ≤ a)
    (hdegree : ∀ v, (A.filter (fun x => v ∈ S x)).card ≤ D)
    (hlarge : (t - 1) * a * D < A.card) :
    ∃ T : Finset ι, T ⊆ A ∧ (T : Set ι).PairwiseDisjoint S ∧ t ≤ T.card := by
  apply exists_disjoint_subfamily_of_card_gt_max A S a D t hsize hdegree
  simpa only [max_eq_right (Nat.succ_le_of_lt hpos), Nat.mul_assoc] using hlarge

/-- If the family has at least `t` indices, the usual threshold also works when
`a * D = 0`. In that case every interior is empty and the whole family is compatible. -/
theorem exists_disjoint_subfamily_of_card_gt_of_le_card {ι V : Type*}
    [DecidableEq ι] [DecidableEq V]
    (A : Finset ι) (S : ι → Finset V) (a D t : ℕ)
    (ht : t ≤ A.card)
    (hsize : ∀ x ∈ A, (S x).card ≤ a)
    (hdegree : ∀ v, (A.filter (fun x => v ∈ S x)).card ≤ D)
    (hlarge : (t - 1) * a * D < A.card) :
    ∃ T : Finset ι, T ⊆ A ∧ (T : Set ι).PairwiseDisjoint S ∧ t ≤ T.card := by
  by_cases hpos : 0 < a * D
  · exact exists_disjoint_subfamily_of_card_gt A S a D t hpos hsize hdegree hlarge
  · obtain ⟨T, hTA, hpair, hcard⟩ := finite_disjoint_packing A S a D hsize hdegree
    have hzero : a * D = 0 := by omega
    have hAT : A.card ≤ T.card := by simpa [hzero] using hcard
    exact ⟨T, hTA, hpair, ht.trans hAT⟩

/-- The usual threshold without positivity assumptions when every interior is nonempty. -/
theorem exists_disjoint_subfamily_of_card_gt_of_nonempty {ι V : Type*}
    [DecidableEq ι] [DecidableEq V]
    (A : Finset ι) (S : ι → Finset V) (a D t : ℕ)
    (hne : ∀ x ∈ A, (S x).Nonempty)
    (hsize : ∀ x ∈ A, (S x).card ≤ a)
    (hdegree : ∀ v, (A.filter (fun x => v ∈ S x)).card ≤ D)
    (hlarge : (t - 1) * a * D < A.card) :
    ∃ T : Finset ι, T ⊆ A ∧ (T : Set ι).PairwiseDisjoint S ∧ t ≤ T.card := by
  obtain ⟨T, hTA, hpair, hcard⟩ :=
    finite_disjoint_packing_of_nonempty A S a D hne hsize hdegree
  exact ⟨T, hTA, hpair, le_of_le_mul_of_pred_mul_lt hcard
    (by simpa only [Nat.mul_assoc] using hlarge)⟩

/-- One can trim the disjoint subfamily to exactly `t` distinct indices. -/
theorem exists_disjoint_subfamily_card_eq_of_card_gt {ι V : Type*}
    [DecidableEq ι] [DecidableEq V]
    (A : Finset ι) (S : ι → Finset V) (a D t : ℕ)
    (hpos : 0 < a * D)
    (hsize : ∀ x ∈ A, (S x).card ≤ a)
    (hdegree : ∀ v, (A.filter (fun x => v ∈ S x)).card ≤ D)
    (hlarge : (t - 1) * a * D < A.card) :
    ∃ T : Finset ι, T ⊆ A ∧ (T : Set ι).PairwiseDisjoint S ∧ T.card = t := by
  obtain ⟨T, hTA, hpair, hcard⟩ :=
    exists_disjoint_subfamily_of_card_gt A S a D t hpos hsize hdegree hlarge
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨U, hUT.trans hTA, ?_, hUcard⟩
  intro x hx y hy hxy
  exact hpair (hUT hx) (hUT hy) hxy

end Erdos571Proof
