import Submission.E104Partition

/-! E104Ham. -/

noncomputable section

open scoped BigOperators
attribute [local instance low] Classical.propDecidable

namespace E104Ham

variable {J : Type*}

def positiveMajority (s : Finset J) (z : J → ℝ) : ℝ :=
  ∑ t ∈ s.powerset.filter (fun t => s.card < 2 * t.card), ∏ j ∈ t, max 0 (z j)

theorem positiveMajority_nonneg (s : Finset J) (z : J → ℝ) : 0 ≤ positiveMajority s z :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => le_max_left _ _

theorem positiveMajority_pos_iff (s : Finset J) (z : J → ℝ) :
    0 < positiveMajority s z ↔ s.card < 2 * (s.filter (fun j => 0 < z j)).card := by
  unfold positiveMajority
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => le_max_left _ _)]
  constructor
  · rintro ⟨t, ht, hprod⟩
    obtain ⟨hts, hcard⟩ := Finset.mem_filter.mp ht
    have hsub : t ⊆ s.filter (fun j => 0 < z j) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hts hj, ?_⟩
      exact lt_of_not_ge fun h => Finset.prod_ne_zero_iff.mp hprod.ne' j hj (max_eq_left h)
    exact hcard.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  · intro h
    refine ⟨s.filter (fun j => 0 < z j), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), h⟩, ?_⟩
    exact Finset.prod_pos fun j hj => (Finset.mem_filter.mp hj).2.trans_le (le_max_right _ _)

theorem continuous_positiveMajority (s : Finset J) : Continuous (positiveMajority s) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun j _ =>
    continuous_const.max (continuous_apply j)

def balance (s : Finset J) (z : J → ℝ) : ℝ := positiveMajority s z - positiveMajority s (-z)

theorem continuous_balance (s : Finset J) : Continuous (balance s) :=
  (continuous_positiveMajority s).sub ((continuous_positiveMajority s).comp continuous_neg)

@[simp] theorem balance_neg (s : Finset J) (z : J → ℝ) : balance s (-z) = -balance s z := by
  simp [balance]

private theorem card_pos_add_card_neg_le (s : Finset J) (z : J → ℝ) :
    (s.filter (fun j => 0 < z j)).card + (s.filter (fun j => z j < 0)).card ≤ s.card := by
  calc
    _ ≤ (s.filter (fun j => 0 < z j)).card + (s.filter (fun j => ¬ 0 < z j)).card := by
      apply Nat.add_le_add_left
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hjs, hjn⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjs, hjn.not_gt⟩
    _ = _ := Finset.card_filter_add_card_filter_not ..

theorem balance_eq_zero_iff (s : Finset J) (z : J → ℝ) :
    balance s z = 0 ↔ E104Partition.Bisects s z := by
  have hp := positiveMajority_pos_iff s z
  have hn : 0 < positiveMajority s (-z) ↔ s.card < 2 * (s.filter (fun j => z j < 0)).card := by
    simpa using positiveMajority_pos_iff s (-z)
  rw [balance, sub_eq_zero, E104Partition.Bisects]
  constructor
  · intro h
    have hiff : s.card < 2 * (s.filter (fun j => 0 < z j)).card ↔
        s.card < 2 * (s.filter (fun j => z j < 0)).card := by rw [← hp, ← hn, h]
    have hsum := card_pos_add_card_neg_le s z
    omega
  · rintro ⟨A, B⟩
    exact (le_antisymm (le_of_not_gt (mt hp.mp A.not_gt)) (positiveMajority_nonneg s z)).trans
      (le_antisymm (positiveMajority_nonneg s (-z)) (le_of_not_gt (mt hn.mp B.not_gt)))

theorem bisector_of_borsuk
    (borsuk : ∀ (m : ℕ) (f : (Fin (m + 1) → ℝ) → (Fin m → ℝ)),
      Continuous f → (∀ x, f (-x) = -f x) → ∃ x, x ≠ 0 ∧ f x = 0) :
    E104Partition.Bisector := by
  intro I V J _ _ _ hd s v
  let m := Fintype.card I
  have hdim : Fintype.card (Fin (m + 1)) ≤ Fintype.card V := by
    simpa only [Fintype.card_fin, m] using Nat.succ_le_of_lt hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hdim
  let a (x : Fin (m + 1) → ℝ) : V → ℝ := Function.extend e x 0
  have ac (k : V) : Continuous (fun x => a x k) := by
    by_cases h : ∃ i, e i = k
    · simp only [a, Function.extend_def, dif_pos h]
      exact continuous_apply _
    · simp only [a, Function.extend_def, dif_neg h]
      exact continuous_const
  have an (x : Fin (m + 1) → ℝ) (k : V) : a (-x) k = -a x k := by
    by_cases h : ∃ i, e i = k <;> simp [a, Function.extend_def, h]
  let vals (x : Fin (m + 1) → ℝ) (j : J) := ∑ k, a x k * v j k
  have hc : Continuous vals := continuous_pi fun j =>
    continuous_finsetSum _ fun k _ => (ac k).mul continuous_const
  have hneg (x : Fin (m + 1) → ℝ) : vals (-x) = -vals x := by
    funext j
    simp [vals, an, Finset.sum_neg_distrib]
  let eI := Fintype.equivFin I
  let f (x : Fin (m + 1) → ℝ) (i : Fin m) := balance (s (eI.symm i)) (vals x)
  have hf : Continuous f := continuous_pi fun i => (continuous_balance (s (eI.symm i))).comp hc
  have ho (x : Fin (m + 1) → ℝ) : f (-x) = -f x := by
    funext i
    simp [f, hneg]
  obtain ⟨x, hx, hzero⟩ := borsuk m f hf ho
  refine ⟨a x, fun h => hx ?_, fun i => (balance_eq_zero_iff (s i) (vals x)).mp ?_⟩
  · funext k
    simpa only [a, e.injective.extend_apply, Pi.zero_apply] using congrFun h (e k)
  · simpa only [f, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hzero (eI i)

end E104Ham
