import Submission.DRC.Bounds

/-! Balanced bin labels and the degree sum in a bin. All incidences are
ordered: the high set need not be disjoint from any bin. -/

noncomputable section
open Finset
namespace EG.DRC
variable {V : Type*} [Fintype V]

def fiber (bin : V → ℕ) (j : ℕ) : Finset V := univ.filter fun z ↦ bin z = j

/-- Label an equipartition of the specified size, including a bound valid
for labels outside the range (those fibers are empty). -/
lemma balanced_bins (m : ℕ) (hm : 2 ≤ m) (hlo : m^1000000 ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ m^1000001) : ∃ bin : V → ℕ,
    (∀ z, bin z < m^30000) ∧ (∀ j < m^30000, m^969999 ≤ (fiber bin j).card) ∧
      ∀ j, (fiber bin j).card ≤ m^970002 := by
  classical
  let q := m^30000
  have hm0 : 0 < m := (by decide : 0 < 2).trans_le hm
  have hq : 0 < q := pow_pos_nat hm0 _
  have hqn : q ≤ (univ : Finset V).card := by
    rw [card_univ]; exact (pow_mono_exp hm0 (by decide : 30000 ≤ 1000000)).trans hlo
  obtain ⟨P,heq,hP⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset V) hq.ne' hqn
  let e : P.parts ≃ Fin q := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hP)
  let part (x : V) : P.parts := ⟨P.part x, P.part_mem.mpr (mem_univ x)⟩
  let bin (x : V) := (e (part x)).val
  have hb (x : V) : bin x < q := (e (part x)).isLt
  have hf (j : Fin q) : fiber bin j.val = (e.symm j).val := by
    ext x
    simp only [fiber, mem_filter, mem_univ, true_and]
    change (e (part x)).val = j.val ↔ _
    constructor
    · intro h
      have hp : part x = e.symm j := e.injective ((Fin.ext h).trans (e.apply_symm_apply j).symm)
      rw [← hp]; exact P.mem_part (mem_univ x)
    · intro hx
      have hp : part x = e.symm j := Subtype.ext (P.part_eq_of_mem (e.symm j).property hx)
      rw [hp, e.apply_symm_apply]
  have havlo : m^970000 ≤ Fintype.card V / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc m^970000 * q = m^1000000 := by
           dsimp only [q]; rw [← pow_add, show 970000+30000 = 1000000 by decide]
         _ ≤ _ := hlo
  have havhi : Fintype.card V / q ≤ m^970001 := by
    apply Nat.div_le_of_le_mul
    calc Fintype.card V ≤ m^1000001 := hhi
         _ = q * m^970001 := by
           dsimp only [q]; rw [← pow_add, show 30000+970001 = 1000001 by decide]
  refine ⟨bin,hb,?_,?_⟩
  · intro j hj
    rw [hf ⟨j,hj⟩]
    have h := heq.average_le_card_part (e.symm ⟨j,hj⟩).property
    rw [hP, card_univ] at h
    exact (pow_mono_exp hm0 (by decide : 969999 ≤ 970000)).trans (havlo.trans h)
  · intro j
    by_cases hj : j < q
    · rw [hf ⟨j,hj⟩]
      have h := heq.card_part_le_average_add_one (e.symm ⟨j,hj⟩).property
      rw [hP, card_univ] at h
      have hp : m^970001 < m^970002 := pow_lt_pow_right₀ (show 1 < m from hm) (by decide)
      exact h.trans ((Nat.succ_le_succ havhi).trans hp)
    · have hempty : fiber bin j = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hj ((mem_filter.mp hx).2 ▸ hb x)
      rw [hempty, card_empty]; exact Nat.zero_le _

open scoped Classical in
/-- If all vertices in `T` have high global degree, a single bin retains the
same lower bound on incidence density. -/
lemma dense_bin (G : SimpleGraph V) (T : Finset V) (bin : V → ℕ) {q P : ℕ}
    (hq : 0 < q) (hb : ∀ x, bin x < q) (hd : ∀ x ∈ T, Fintype.card V ≤ P * G.degree x) :
    ∃ j < q, T.card*(fiber bin j).card ≤ P * ∑ x ∈ T, ((fiber bin j).filter (G.Adj x)).card := by
  classical
  have splitCard (S : Finset V) : S.card = ∑ j ∈ range q, (S.filter fun z ↦ bin z = j).card :=
    card_eq_sum_card_fiberwise (f := bin) fun z _ ↦ mem_range.mpr (hb z)
  have splitDegree (x : V) : (∑ j ∈ range q, ((fiber bin j).filter (G.Adj x)).card) = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree, splitCard, G.neighborFinset_eq_filter]
    exact sum_congr rfl fun j _ ↦ congrArg Finset.card (filter_comm _ _ _)
  have splitUniv : (∑ j ∈ range q, (fiber bin j).card) = Fintype.card V :=
    (splitCard univ).symm.trans card_univ
  have total : (∑ j ∈ range q, T.card*(fiber bin j).card) ≤
      ∑ j ∈ range q, P * ∑ x ∈ T, ((fiber bin j).filter (G.Adj x)).card := by
    rw [← mul_sum, ← mul_sum, splitUniv, sum_comm (s := range q) (t := T)]
    simp only [splitDegree, mul_sum]
    calc
      T.card * Fintype.card V = ∑ _x ∈ T, Fintype.card V := by simp
      _ ≤ _ := sum_le_sum hd
  obtain ⟨j,hj,h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hq.ne') total
  exact ⟨j,mem_range.mp hj,h⟩

end EG.DRC
