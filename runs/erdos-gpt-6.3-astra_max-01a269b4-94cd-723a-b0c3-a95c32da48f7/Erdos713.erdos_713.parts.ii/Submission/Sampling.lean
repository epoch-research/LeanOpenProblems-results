import Mathlib

/-! ## Sampling edges and deleting one edge of each surviving copy -/

open Finset SimpleGraph

namespace Erdos713
noncomputable section

section Weights
variable {A : Type*} [DecidableEq A] (E : Finset A) (p : ℝ)

def wt (F : Finset A) : ℝ := p ^ F.card * (1-p) ^ (E \ F).card

lemma wt_sum (S : Finset A) (hS : S ⊆ E) :
    ∑ F ∈ E.powerset, (if S ⊆ F then wt E p F else 0) = p ^ S.card := by
  let g (a : A) : ℝ := if a ∈ S then 0 else 1-p
  calc
    _ = ∑ F ∈ E.powerset, (∏ _a ∈ F, p) * ∏ a ∈ E \ F, g a := by
      refine sum_congr rfl fun F _ => ?_
      rw [prod_const]
      by_cases h : S ⊆ F
      · rw [if_pos h, wt, ← prod_const (s := E \ F)]
        refine congrArg (_ * ·) (prod_congr rfl fun a ha => ?_)
        have hn : a ∉ S := fun haS => (mem_sdiff.mp ha).2 (h haS)
        simp [g, hn]
      · obtain ⟨a, ha, ha'⟩ := not_subset.mp h
        have hz : ∏ x ∈ E \ F, g x = 0 := prod_eq_zero
          (mem_sdiff.mpr ⟨hS ha, ha'⟩) (by simp [g, ha])
        simp [h, hz]
    _ = ∏ a ∈ E, (p + g a) := (prod_add _ _ _).symm
    _ = ∏ a ∈ E, if a ∈ S then p else 1 := by
      refine prod_congr rfl fun a _ => ?_
      by_cases h : a ∈ S <;> simp [g, h]
    _ = p ^ S.card := by
      have h : E.filter (· ∈ S) = S := by
        ext a; exact mem_filter.trans ⟨And.right, fun ha => ⟨hS ha, ha⟩⟩
      rw [← prod_filter, h, prod_const]

lemma wt_total : ∑ F ∈ E.powerset, wt E p F = 1 := by
  simpa using wt_sum E p ∅ (empty_subset _)

lemma wt_card : ∑ F ∈ E.powerset, wt E p F * F.card = E.card * p := by
  calc
    _ = ∑ F ∈ E.powerset, ∑ a ∈ E, (if ({a} : Finset A) ⊆ F then wt E p F else 0) := by
      refine sum_congr rfl fun F hF => ?_
      have h : E.filter (· ∈ F) = F := by
        ext a
        exact mem_filter.trans ⟨And.right, fun ha => ⟨mem_powerset.mp hF ha, ha⟩⟩
      simp only [singleton_subset_iff, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_comm]
    _ = E.card * p := by
      rw [sum_comm]
      have hk (a : A) (ha : a ∈ E) :
          ∑ F ∈ E.powerset, (if ({a} : Finset A) ⊆ F then wt E p F else 0) = p := by
        simpa using wt_sum E p {a} (singleton_subset_iff.mpr ha)
      rw [sum_congr rfl hk, sum_const, nsmul_eq_mul]

lemma sampling_bound {I : Type*} [Fintype I] (B : I → Finset A) (e : ℕ)
    (hB : ∀ i, B i ⊆ E) (he : ∀ i, (B i).card = e)
    (m : ℕ) (h : ∀ F ⊆ E, F.card ≤ m + (univ.filter fun i => B i ⊆ F).card)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    E.card * p ≤ m + (Fintype.card I : ℝ) * p ^ e := by
  rw [← wt_card]
  calc
    _ ≤ ∑ F ∈ E.powerset, (wt E p F * m +
        ∑ i, if B i ⊆ F then wt E p F else 0) := by
      refine sum_le_sum fun F hF => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (wt E p F), ← mul_add]
      have hn : 0 ≤ 1 - p := sub_nonneg.mpr hp'
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h F (mem_powerset.mp hF))
        (by unfold wt; positivity)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, wt_total, one_mul, sum_comm]
      simp_rw [wt_sum E p _ (hB _), he, sum_const, card_univ, nsmul_eq_mul]

end Weights

variable {n q : ℕ} {H : SimpleGraph (Fin q)}

lemma deletion_bound (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (hH : H ≠ ⊥) :
    G.edgeFinset.card ≤ extremalNumber n H + G.labelledCopyCount H := by
  classical
  apply (le_card_edgeFinset_killCopies_add_copyCount (H := H)).trans
  apply Nat.add_le_add _ copyCount_le_labelledCopyCount
  have h := card_edgeFinset_le_extremalNumber (free_killCopies (G := G) hH)
  rw [Fintype.card_fin] at h
  convert! h using 3

lemma count_le (G : SimpleGraph (Fin n)) (I : Finset (Fin q ↪ Fin n))
    (hi : ∀ i : H.Copy G, i.toEmbedding ∈ I) : G.labelledCopyCount H ≤ I.card := by
  classical
  let f : H.Copy G → I := fun i => ⟨_, hi i⟩
  unfold labelledCopyCount
  rw [← Fintype.card_coe]
  refine @Fintype.card_le_of_injective _ _ ?_ ?_ f ?_
  intro i j heq
  apply Copy.ext; intro x
  exact congrArg (fun z : I => z.val x) heq

lemma sample_top (n : ℕ) [DecidableRel H.Adj] (hH : H ≠ ⊥) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    n * ((n : ℝ) - 1) / 2 * p ≤ extremalNumber n H + (n : ℝ) ^ q * p ^ H.edgeFinset.card := by
  classical
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let B (i : Fin q ↪ Fin n) := (H.map i).edgeFinset
  have hB (i : Fin q ↪ Fin n) : B i ⊆ E := edgeFinset_subset_edgeFinset.mpr le_top
  have he (i : Fin q ↪ Fin n) : (B i).card = H.edgeFinset.card := by
    unfold B
    convert! card_edgeFinset_map i H using 2
    ext e; simp only [mem_edgeFinset]
  have h (F : Finset (Sym2 (Fin n))) (hF : F ⊆ E) :
      F.card ≤ extremalNumber n H + (univ.filter fun i => B i ⊆ F).card := by
    let G : SimpleGraph (Fin n) := fromEdgeSet F
    have h' : G.edgeFinset = F := by
      ext e
      have aux (he : e ∈ F) : e ∉ Sym2.diagSet := by
        have ht : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := mem_edgeFinset.mp (hF he)
        rwa [edgeSet_top] at ht
      rw [mem_edgeFinset, show G = fromEdgeSet F from rfl, edgeSet_fromEdgeSet]
      exact ⟨fun h => h.1, fun h => ⟨h, aux h⟩⟩
    calc
      _ = G.edgeFinset.card := by rw [h']
      _ ≤ extremalNumber n H + G.labelledCopyCount H := deletion_bound G hH
      _ ≤ _ := by
        refine Nat.add_le_add_left ?_ _
        apply count_le
        intro i
        rw [mem_filter_univ, ← h']
        exact edgeFinset_subset_edgeFinset.mpr <|
          (map_le_iff_le_comap i.toEmbedding H G).mpr i.toHom.le_comap
  have hh := sampling_bound E p B _ hB he _ h hp hp'
  have hE : E.card = n.choose 2 := by
    unfold E
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rw [hE, Nat.cast_choose_two, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin] at hh
  refine hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) _)
  exact_mod_cast Nat.descFactorial_le_pow n q

end
end Erdos713
