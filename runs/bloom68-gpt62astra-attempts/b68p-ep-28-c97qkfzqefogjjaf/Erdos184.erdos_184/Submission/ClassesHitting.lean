import Submission.ClassesPeel

/-! # Deterministic hitting and repeated hitting

The greedy step groups all as-yet-uncovered regions containing a popular
vertex. For multiple hits, only *unsatisfied* regions need to be considered:
when such a region has fewer than `m` hits already, deleting the previously
chosen vertices costs that region fewer than `m` points, regardless of the
total size of the reserve so far.
-/

namespace EG.Classes

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- Hit each sufficiently large region with one of at most `k` points. -/
theorem exists_hitting_set (U : Finset V) (T : Finset I) (N : I → Finset V) (hU : U.Nonempty)
    {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) (hN : ∀ i ∈ T, N i ⊆ U)
    (hd : ∀ i ∈ T, U.card * f ≤ (N i).card) (k : ℕ) (hk : (T.card : ℝ)*(1-f)^k < 1) :
    ∃ H ⊆ U, H.card ≤ k ∧ ∀ i ∈ T, ∃ v ∈ H, v ∈ N i := by
  classical
  let Q := fun (C : Finset I) => ∃ v ∈ U, ∀ i ∈ C, v ∈ N i
  have step (S : Finset I) (hS : S ⊆ T) (hne : S.Nonempty) :
      ∃ C ⊆ S, C.Nonempty ∧ Q C ∧ (S.card : ℝ)*f ≤ C.card := by
    let r := fun (i : I) (v : V) => v ∈ N i
    have htot : ∑ _v ∈ U, (S.card : ℝ)*f ≤ ∑ v ∈ U, ((Finset.bipartiteBelow r S v).card : ℝ) := calc
      _ = S.card • ((U.card : ℝ)*f) := by rw [Finset.sum_const]; simp only [nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ S, ((Finset.bipartiteAbove r U i).card : ℝ) := by
        apply Finset.card_nsmul_le_sum
        intro i hi
        have eqs : Finset.bipartiteAbove r U i = N i := by
          ext v
          exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hv => hN i (hS hi) hv))
        rw [eqs]; exact hd i (hS hi)
      _ = _ := by exact_mod_cast Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    obtain ⟨v, hv, hfreq⟩ := Finset.exists_le_of_sum_le hU htot
    have hpos : 0 < (Finset.bipartiteBelow r S v).card := by
      have hspos : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      exact_mod_cast (mul_pos hspos hf0).trans_le hfreq
    exact ⟨_, Finset.filter_subset .., Finset.card_pos.mp hpos,
      ⟨v, hv, fun _ hi => (Finset.mem_filter.mp hi).2⟩, hfreq⟩
  obtain ⟨P, hP, hPQ, hlen⟩ := partition_by_extraction T Q hf1 step k hk
  choose v hvU hvN using fun c : P => hPQ c.1 c.2
  refine ⟨P.attach.image v, Finset.image_subset_iff.mpr (fun c _ => hvU c), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hlen : P.attach.card ≤ k)
  · intro i hi
    obtain ⟨C, hC, hiC⟩ := Finset.mem_biUnion.mp (hP.cover ▸ hi)
    exact ⟨v ⟨C,hC⟩, Finset.mem_image.mpr ⟨_, P.mem_attach _, rfl⟩, hvN ⟨C,hC⟩ i hiC⟩

/-- Build `m` distinct hits per region using at most `m*k` points in all.
The `+ m` buffer in `hd` pays for points of each *unsatisfied* region. -/
theorem exists_multihit_set (U : Finset V) (T : Finset I) (N : I → Finset V) (hU : U.Nonempty)
    {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) (hN : ∀ i ∈ T, N i ⊆ U) (m k : ℕ)
    (hd : ∀ i ∈ T, U.card * f + m ≤ ((N i).card : ℝ)) (hk : (T.card : ℝ)*(1-f)^k < 1) :
    ∃ R ⊆ U, R.card ≤ m*k ∧ ∀ i ∈ T, m ≤ (N i ∩ R).card := by
  classical
  suffices aux : ∀ j ≤ m, ∃ R ⊆ U, R.card ≤ j*k ∧ ∀ i ∈ T, j ≤ (N i ∩ R).card from aux m le_rfl
  intro j
  induction j with
  | zero => exact fun _ => ⟨∅, by simp, by simp, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨R, hRU, hsize, hhit⟩ := ih (by omega)
    let A := T.filter (fun i => (N i ∩ R).card < j+1)
    have hAT : A ⊆ T := Finset.filter_subset ..
    have hres (i : I) (hi : i ∈ A) : U.card * f ≤ ((N i \ R).card : ℝ) := by
      have hcard : ((N i \ R).card : ℝ) + (N i ∩ R).card = (N i).card := by
        exact_mod_cast Finset.card_sdiff_add_card_inter (N i) R
      have hm : ((N i ∩ R).card : ℝ) ≤ m := by
        have := (Finset.mem_filter.mp hi).2; exact_mod_cast (by omega : (N i ∩ R).card ≤ m)
      linarith only [hcard, hm, hd i (hAT hi)]
    have hbudget : (A.card : ℝ)*(1-f)^k < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hAT)
        (pow_nonneg (sub_nonneg.mpr hf1) k)) hk
    obtain ⟨H, hHU, hlen, hH⟩ := exists_hitting_set U A (fun i => N i \ R) hU hf0 hf1
      (fun i hi => Finset.sdiff_subset.trans (hN i (hAT hi))) hres k hbudget
    refine ⟨R ∪ H, Finset.union_subset hRU hHU, ?_, ?_⟩
    · rw [Nat.succ_mul]; exact (Finset.card_union_le ..).trans (Nat.add_le_add hsize hlen)
    · intro i hi
      have hsub : N i ∩ R ⊆ N i ∩ (R ∪ H) := Finset.inter_subset_inter_left Finset.subset_union_left
      by_cases hsat : j+1 ≤ (N i ∩ R).card
      · exact hsat.trans (Finset.card_le_card hsub)
      obtain ⟨v, hvH, hv⟩ := hH i (Finset.mem_filter.mpr ⟨hi, Nat.lt_of_not_ge hsat⟩)
      have hv' := Finset.mem_sdiff.mp hv
      have hvm : v ∈ N i ∩ (R ∪ H) := Finset.mem_inter.mpr ⟨hv'.1, Finset.mem_union_right _ hvH⟩
      have hinc := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hvm, hsub⟩)
      rw [Finset.card_insert_of_notMem (fun h => hv'.2 (Finset.mem_inter.mp h).2)] at hinc
      exact (Nat.succ_le_succ (hhit i hi)).trans hinc

end EG.Classes
