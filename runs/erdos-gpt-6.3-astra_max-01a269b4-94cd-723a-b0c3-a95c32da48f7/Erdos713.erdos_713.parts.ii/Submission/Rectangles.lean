import Submission.Power

/-!
## Uniform control on small sets of vertices

The balanced power bound implies a bound for incidence counts between sets
of unequal sizes, even with overlap. In particular a sublinear set of vertices
cannot support a positive fraction of the edges at a superlinear exponent.
-/

open Finset SimpleGraph Filter Asymptotics Topology

namespace Erdos713

variable {V : Type*} [DecidableEq V]

lemma densest_subset (f : V → ℕ) (T : Finset V) (s : ℕ) (hs : s ≤ T.card) :
    ∃ U ⊆ T, U.card = s ∧ s * ∑ v ∈ T, f v ≤ T.card * ∑ v ∈ U, f v := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases hs.eq_or_lt with he|hlt
    · exact ⟨T, Subset.rfl, he.symm, by rw [he]⟩
    have ht : 0 < T.card := by omega
    obtain ⟨v, hv, hv'⟩ := T.exists_min_image f (card_pos.mp ht)
    have her : (T.erase v).card + 1 = T.card := card_erase_add_one hv
    obtain ⟨U, hu, hc, hu'⟩ := ih _ (erase_ssubset hv) (by omega)
    refine ⟨U, hu.trans (erase_subset ..), hc, ?_⟩
    have hm : s * f v ≤ ∑ w ∈ U, f w := by
      rw [← hc, ← smul_eq_mul, ← Finset.sum_const]
      exact sum_le_sum fun w hw => hv' w (mem_of_mem_erase (hu hw))
    rw [← add_sum_erase T f hv, mul_add, ← her, add_mul, one_mul, add_comm (s * _)]
    exact Nat.add_le_add hu' hm

variable {q : ℕ} {H : SimpleGraph (Fin q)}

/-- Count oriented edges from `S` into `T`. -/
def crossings (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma crossings_comm (S T : Finset V) : crossings G S T = crossings G T S := by
  unfold crossings
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => 
    ite_congr (propext (G.adj_comm _ _)) (fun _ => rfl) (fun _ => rfl)

omit [DecidableEq V] in
lemma crossings_degree [Fintype V] (S : Finset V) :
    crossings G S univ = ∑ v ∈ S, G.degree v := by
  unfold crossings
  apply sum_congr rfl
  intro v hv
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

lemma crossings_le_inside (hG : H.Free G) (S T : Finset V) :
    crossings G S T ≤ 2 * extremalNumber (S ∪ T).card H := by
  let U := S ∪ T
  let J := G.induce (U : Set V)
  have hj : H.Free J := fun h => hG (h.trans ⟨Copy.induce G _⟩)
  have hb := card_edgeFinset_le_extremalNumber hj
  have hu : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
  rw [hu] at hb
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hb)
  rw [← J.sum_degrees_eq_twice_card_edges]
  change _ ≤ ∑ v : U, J.degree v
  unfold crossings
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := T))
    (fun _ _ _ => Nat.zero_le _)) ?_
  rw [← sum_coe_sort U]
  apply sum_le_sum
  intro v _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_neighborFinset_eq_degree,
    ← card_map (f := Function.Embedding.subtype (· ∈ (U : Set V)))]
  apply card_le_card
  intro y hy
  have h := mem_filter.mp hy
  have hU : y ∈ U := mem_union_right S h.1
  refine mem_map.mpr ⟨⟨y,hU⟩, ?_, rfl⟩
  exact (J.mem_neighborFinset _ _).mpr h.2

lemma crossings_bound (hG : H.Free G) (S T : Finset V) (h : S.card ≤ T.card) :
    ∃ u : ℕ, S.card ≤ u ∧ u ≤ 2 * S.card ∧
      S.card * crossings G S T ≤ T.card * (2 * extremalNumber u H) := by
  obtain ⟨U,hU,hc,h'⟩ := densest_subset (fun x => ∑ y ∈ S, if G.Adj x y then 1 else 0)
    T S.card h
  refine ⟨(U ∪ S).card, card_le_card subset_union_right, ?_, ?_⟩
  · have := card_union_le U S
    omega
  rw [crossings_comm]
  exact h'.trans (Nat.mul_le_mul_left _ (crossings_le_inside G hG U S))

variable {α c : ℝ}

lemma uniform_upper (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ α := by
  obtain ⟨B, hb⟩ := (tendsto_normalize hc hf).bddAbove_range
  refine ⟨max B 1, by positivity, fun n hn => ?_⟩
  exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ α)).mp
    ((hb ⟨n, rfl⟩).trans (le_max_left ..))

lemma rectangular_bound {C : ℝ} (hC : 0 ≤ C) (ha : 1 < α)
    (h : ∀ n : ℕ, 0 < n → (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ α)
    (hG : H.Free G) (S T : Finset V) (hst : S.card ≤ T.card) :
    (crossings G S T : ℝ) ≤ 2 * C * (2:ℝ) ^ α * T.card * (S.card : ℝ) ^ (α-1) := by
  by_cases hs : S.card = 0
  · simp [crossings, card_eq_zero.mp hs, Real.zero_rpow (sub_pos.mpr ha).ne']
  have hs0 : 0 < (S.card : ℝ) := by positivity
  obtain ⟨u, hu, hu', hst'⟩ := crossings_bound G hG S T hst
  apply le_of_mul_le_mul_left _ hs0
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (u:ℝ))
    (show (u:ℝ) ≤ 2 * S.card by exact_mod_cast hu') (by linarith : 0 ≤ α)
  calc
    _ ≤ (T.card : ℝ) * (2 * extremalNumber u H) := by exact_mod_cast hst'
    _ ≤ (T.card : ℝ) * (2 * (C * (2 * (S.card : ℝ)) ^ α)) := by
      gcongr
      exact (h u (by omega)).trans (mul_le_mul_of_nonneg_left hpow hC)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs0.le,
        Real.rpow_sub_one hs0.ne']
      field_simp

lemma sum_degrees_bound [Fintype V] {C : ℝ} (hC : 0 ≤ C) (ha : 1 < α)
    (h : ∀ n : ℕ, 0 < n → (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ α)
    (hG : H.Free G) (S : Finset V) :
    (∑ v ∈ S, (G.degree v : ℝ)) ≤
      2 * C * (2:ℝ) ^ α * Fintype.card V * (S.card : ℝ) ^ (α-1) := by
  have hb := rectangular_bound G hC ha h hG S univ (card_le_card <| subset_univ _)
  rw [crossings_degree, Nat.cast_sum, card_univ] at hb
  exact hb

end Erdos713
