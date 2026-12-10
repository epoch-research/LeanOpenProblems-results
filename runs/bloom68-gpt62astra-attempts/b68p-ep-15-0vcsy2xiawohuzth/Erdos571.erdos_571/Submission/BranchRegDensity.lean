import Submission.BranchInterfaces

/-! # Density maximization for degree regularization

We count ordered edges, so the mass of a vertex set is the sum of its internal
vertex degrees. Maximizing mass divided by the `(1+y)`-power of order gives
an upper bound on the mass of *every* small set, not just the maximizing set.
-/

noncomputable section
namespace Erdos571.Branch.Regularization
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V)

open scoped Classical in
/-- Ordered edges with both ends in `S`. -/
abbrev mass (S : Finset V) : ℕ := (G.interedges S S).card

open scoped Classical in
/-- Neighbors of a vertex in `S`, counted before or after restricting the host. -/
def degIn (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

open scoped Classical in
lemma interedges_sum (S T : Finset V) :
    (G.interedges S T).card = ∑ v ∈ S, degIn G T v := by
  simp only [interedges_def, degIn, card_eq_sum_ones, sum_filter, sum_product]

open scoped Classical in
lemma mass_univ [Fintype V] : mass G univ = 2 * G.edgeFinset.card := by
  have h (v : V) : (univ.filter (G.Adj v)) = G.neighborFinset v := by ext; simp
  simpa only [mass, interedges_sum, degIn, h, G.card_neighborFinset_eq_degree] using
    (show ∑ v, G.degree v = 2 * G.edgeFinset.card from G.sum_degrees_eq_twice_card_edges)

open scoped Classical in
/-- A deleted ordered edge is charged to a deleted first or last endpoint. -/
lemma discard_cost (S H : Finset V) :
    mass G S ≤ mass G (S \ H) + 2 * (G.interedges H S).card := by
  have cover : G.interedges S S ⊆
      G.interedges (S \ H) (S \ H) ∪ G.interedges H S ∪ G.interedges S H := by
    intro e he
    simp only [mem_union, G.mem_interedges_iff, mem_sdiff] at *
    tauto
  have swap : (G.interedges S H).card = (G.interedges H S).card := by
    have := G.symm
    exact Rel.card_interedges_comm (r := G.Adj) S H
  have h := (card_le_card cover).trans (card_union_le ..)
  have h' := card_union_le (G.interedges (S \ H) (S \ H)) (G.interedges H S)
  dsimp only [mass]
  omega

open scoped Classical in
/-- Select a set realizing the greatest normalized mass. -/
lemma maximize [Fintype V] {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (he : C * (Fintype.card V : ℝ) ^ p < G.edgeFinset.card) :
    ∃ (S : Finset V) (ρ : ℝ), C < ρ ∧ 0 < S.card ∧
      (mass G S : ℝ) = ρ * (S.card : ℝ)^p ∧
      ∀ T : Finset V, (mass G T : ℝ) ≤ ρ * (T.card : ℝ)^p := by
  let score (T : Finset V) := (mass G T : ℝ) / (T.card : ℝ)^p
  obtain ⟨S, _, hmax⟩ := univ.exists_max_image score univ_nonempty
  have hm (T : Finset V) := hmax T (mem_univ T)
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have hU : (univ : Finset V) = ∅ := card_eq_zero.mp (by simpa using h)
    have epos : 0 < (G.edgeFinset.card : ℝ) :=
      (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt he
    have en : 0 < G.edgeFinset.card := by exact_mod_cast epos
    have masspos : 0 < mass G univ := by rw [mass_univ]; omega
    simp [hU, mass] at masspos
  have hscore : C < score univ := by
    dsimp only [score]
    rw [card_univ, lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn) _), mass_univ]
    push_cast
    linarith
  have hρ' : C < score S := hscore.trans_le (hm univ)
  have hS : 0 < S.card := by
    by_contra! h
    have h0 : S = ∅ := card_eq_zero.mp (by omega)
    simp [h0, score, mass] at hρ'
    linarith
  refine ⟨S, score S, hρ', hS, ?_, ?_⟩
  · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hS) p).ne').symm
  · intro T
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [mass, Real.zero_rpow hp.ne']
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hT.card_pos) _)).mp (hm T)

open scoped Classical in
/-- Counting against an equipartition: a small exceptional set together with
any one part has at most `3m/k` vertices. All edges out of the exceptional
set occur among these `k` small induced graphs. -/
private lemma boundary_bound {y ρ : ℝ} (hy : 0 < y) (hρ : 0 ≤ ρ)
    {k : ℕ} (hk : 0 < k) (hbudget : (k : ℝ) * (3 / (k : ℝ))^(1+y) ≤ 1/4)
    (S H : Finset V) (hkS : k ≤ S.card) (hH : (k : ℝ) * H.card ≤ S.card)
    (hM : (mass G S : ℝ) = ρ * (S.card : ℝ)^(1+y))
    (hdom : ∀ T : Finset V, (mass G T : ℝ) ≤ ρ * (T.card : ℝ)^(1+y)) :
    ((G.interedges H S).card : ℝ) ≤ (mass G S : ℝ) / 4 := by
  obtain ⟨P, hP, hnum⟩ := Finpartition.exists_equipartition_card_eq S hk.ne' hkS
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have size (t : Finset V) (ht : t ∈ P.parts) :
      ((H ∪ t).card : ℝ) ≤ (3 / (k : ℝ)) * S.card := by
    have h := hP.card_part_le_average_add_one ht
    rw [hnum] at h
    have h' := Nat.mul_le_mul_left k h
    rw [Nat.mul_add, Nat.mul_one] at h'
    have ht' : k * t.card ≤ 2 * S.card := by have := Nat.mul_div_le S.card k; omega
    have htR : (k : ℝ) * t.card ≤ 2 * S.card := by exact_mod_cast ht'
    have hU : ((H ∪ t).card : ℝ) ≤ H.card + (t.card : ℝ) := by exact_mod_cast card_union_le H t
    rw [div_mul_eq_mul_div, le_div_iff₀ hk']
    nlinarith only [hH, htR, mul_le_mul_of_nonneg_left hU hk'.le]
  have part (t : Finset V) (ht : t ∈ P.parts) :
      ((G.interedges H t).card : ℝ) ≤ (3 / (k : ℝ))^(1+y) * mass G S := calc
    _ ≤ (mass G (H ∪ t) : ℝ) := by
      exact_mod_cast card_le_card (G.interedges_mono (subset_union_left (s₂ := t))
        (subset_union_right (s₁ := H)))
    _ ≤ _ := hdom _
    _ ≤ ρ * ((3 / (k : ℝ)) * S.card)^(1+y) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (size t ht) (by linarith)) hρ
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), hM]; ring
  calc
    ((G.interedges H S).card : ℝ) = ∑ t ∈ P.parts, ((G.interedges H t).card : ℝ) := by
      exact_mod_cast Rel.card_interedges_finpartition_right G.Adj H P
    _ ≤ ∑ _t ∈ P.parts, (3 / (k : ℝ))^(1+y) * mass G S := sum_le_sum part
    _ = (k : ℝ) * ((3 / (k : ℝ))^(1+y) * mass G S) := by simp [hnum]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (mass G S))]

/-- Remove the vertices whose degree exceeds `k` times the average.
Their number is small by the degree sum, hence they cost at most half the mass. -/
lemma trim {y ρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ)
    {k : ℕ} (hk : 0 < k) (hbudget : (k : ℝ) * (3 / (k : ℝ))^(1+y) ≤ 1/4)
    (S : Finset V) (hkS : k ≤ S.card)
    (hM : (mass G S : ℝ) = ρ * (S.card : ℝ)^(1+y))
    (hdom : ∀ T : Finset V, (mass G T : ℝ) ≤ ρ * (T.card : ℝ)^(1+y)) :
    ∃ B ⊆ S, (mass G S : ℝ)/2 ≤ mass G B ∧
      ∀ v ∈ B, (degIn G S v : ℝ) ≤ k * (ρ * (S.card : ℝ)^y) := by
  classical
  let d := ρ * (S.card : ℝ)^y
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast hk.trans_le hkS
  have hd : 0 < d := mul_pos hρ (Real.rpow_pos_of_pos hm _)
  have avg : (mass G S : ℝ) = S.card * d := by
    rw [hM, Real.rpow_add hm, Real.rpow_one]; dsimp [d]; ring
  let H := S.filter (fun v => (k : ℝ) * d < degIn G S v)
  have hH : (k : ℝ) * H.card ≤ S.card := by
    apply le_of_mul_le_mul_right (a := d) _ hd
    calc
      ((k : ℝ) * H.card) * d = ∑ _v ∈ H, (k : ℝ) * d := by simp; ring
      _ ≤ ∑ v ∈ H, (degIn G S v : ℝ) := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
      _ ≤ ∑ v ∈ S, (degIn G S v : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun _ _ _ => Nat.cast_nonneg _)
      _ = (mass G S : ℝ) := by exact_mod_cast (interedges_sum G S S).symm
      _ = _ := avg
  have hbad := boundary_bound G hy hρ.le hk hbudget S H hkS hH hM hdom
  have hcost : (mass G S : ℝ) ≤ mass G (S \ H) + 2 * ((G.interedges H S).card : ℝ) := by
    exact_mod_cast discard_cost G S H
  refine ⟨S \ H, sdiff_subset, by linarith only [hcost, hbad], ?_⟩
  intro v hv
  obtain ⟨hvS, hvH⟩ := mem_sdiff.mp hv
  exact le_of_not_gt (fun h => hvH (mem_filter.mpr ⟨hvS, h⟩))

end Erdos571.Branch.Regularization
