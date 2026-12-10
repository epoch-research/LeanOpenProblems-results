import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise

/-!
# The Erdős–Simonovits near-regular reduction

To upper-bound `extremalNumber n H` by a multiple of `n ^ (1 + ε)`, for fixed `ε > 0`,
it is enough to upper-bound the edge count for `H`-free graphs whose degrees are all at
most a fixed multiple of the number of edges divided by `n`. No lower degree bound is needed.
-/

open Finset Filter SimpleGraph

namespace Erdos571

/-- Remove the edges incident with `T`, keeping the original vertex type. -/
private def trim {V : Type*} (G : SimpleGraph V) (T : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ T ∧ b ∉ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private instance decidableTrimAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) : DecidableRel (trim G T).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a b ∧ a ∉ T ∧ b ∉ T))

private lemma trim_le {V : Type*} (G : SimpleGraph V) (T : Finset V) : trim G T ≤ G :=
  fun _ _ h => h.1

/-- Markov's inequality for degrees, together with the degree bound after trimming. -/
private lemma exists_trim {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (he : 0 < G.edgeFinset.card) :
    ∃ T : Finset (Fin n), T.card * q ≤ n ∧
      ∀ v, (trim G T).degree v * n ≤ 2 * q * G.edgeFinset.card := by
  let T := univ.filter fun v => 2 * q * G.edgeFinset.card < G.degree v * n
  have hT (v : Fin n) : v ∈ T ↔ 2 * q * G.edgeFinset.card < G.degree v * n := by simp [T]
  refine ⟨T, ?_, ?_⟩
  · have hs : ∑ _v ∈ T, 2 * q * G.edgeFinset.card ≤ ∑ v ∈ T, G.degree v * n :=
      sum_le_sum fun v hv => ((hT v).mp hv).le
    simp only [sum_const, smul_eq_mul, ← sum_mul] at hs
    have hd : ∑ v ∈ T, G.degree v ≤ 2 * G.edgeFinset.card :=
      (sum_le_sum_of_subset (subset_univ T)).trans_eq G.sum_degrees_eq_twice_card_edges
    apply Nat.le_of_mul_le_mul_left (c := 2 * G.edgeFinset.card) _ (by omega)
    calc
      2 * G.edgeFinset.card * (T.card * q) = T.card * (2 * q * G.edgeFinset.card) := by ring
      _ ≤ _ := hs.trans (Nat.mul_le_mul_right _ hd)
  · intro v
    by_cases hv : v ∈ T
    · have hz : (trim G T).degree v = 0 :=
        (SimpleGraph.degree_eq_zero _ _).2 fun _ h => h.2.1 hv
      simp [hz]
    · exact (Nat.mul_le_mul_right n (SimpleGraph.degree_le_of_le (v := v) (trim_le G T))).trans
        (le_of_not_gt fun h => hv ((hT v).mpr h))

/-- Each discarded edge is covered by `T ∪ U` for some part `U`: take the part of its
other endpoint. Edges with both endpoints in `T` need not be counted disjointly. -/
private lemma edge_count_trim_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (P : Finpartition (univ : Finset V)) :
    G.edgeFinset.card ≤ (trim G T).edgeFinset.card +
      ∑ U ∈ P.parts, (G.induce (↑(T ∪ U) : Set V)).edgeFinset.card := by
  let E (U : Finset V) := {e ∈ G.edgeFinset | e.toFinset ⊆ T ∪ U}
  have hcov : G.edgeFinset ⊆ (trim G T).edgeFinset ∪ P.parts.biUnion E := by
    rintro ⟨⟨a, b⟩⟩ he
    apply mem_union.mpr
    by_cases ha : a ∈ T
    · obtain ⟨U, hU, hbU⟩ := P.exists_mem (mem_univ b)
      exact Or.inr (mem_biUnion.mpr ⟨U, hU, by
        simp [E, he, Sym2.toFinset_mk_eq, insert_subset_iff, ha, hbU]⟩)
    by_cases hb : b ∈ T
    · obtain ⟨U, hU, haU⟩ := P.exists_mem (mem_univ a)
      exact Or.inr (mem_biUnion.mpr ⟨U, hU, by
        simp [E, he, Sym2.toFinset_mk_eq, insert_subset_iff, hb, haU]⟩)
    exact Or.inl (mem_edgeFinset.mpr ⟨mem_edgeFinset.mp he, ha, hb⟩)
  calc
    _ ≤ _ := card_le_card hcov
    _ ≤ (trim G T).edgeFinset.card + (P.parts.biUnion E).card := card_union_le _ _
    _ ≤ (trim G T).edgeFinset.card + ∑ U ∈ P.parts, (E U).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ = _ := by simp only [E, card_filter_edgeFinset_toFinset_subset]

/-- Adding the exceptional vertices to one part of an equipartition costs at most
`3n/q` vertices, including the rounding error in the part size. -/
private lemma part_union_bound {n q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (T : Finset (Fin n)) (hT : T.card * q ≤ n)
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition) (hcard : P.parts.card = q)
    (U : Finset (Fin n)) (hU : U ∈ P.parts) :
    ((T ∪ U).card : ℝ) ≤ (n : ℝ) * (3 / (q : ℝ)) := by
  have hU' : U.card ≤ n / q + 1 := by
    simpa only [card_univ, Fintype.card_fin, hcard] using hP.card_part_le_average_add_one hU
  have hb : (T ∪ U).card * q ≤ 3 * n := calc
    _ ≤ (T.card + U.card) * q := Nat.mul_le_mul_right q (card_union_le T U)
    _ ≤ (T.card + (n / q + 1)) * q := Nat.mul_le_mul_right q (Nat.add_le_add_left hU' _)
    _ = T.card * q + (n / q) * q + q := by ring
    _ ≤ 3 * n := by have := Nat.div_mul_le_self n q; omega
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)]
  simpa only [mul_comm (n : ℝ) 3] using (by exact_mod_cast hb : ((T ∪ U).card : ℝ) * q ≤ 3 * n)

/-- Quantitative near-regular reduction. It suffices to treat graphs with degrees at most
`4*q` times their edge count divided by `n`. If `q*(3/q)^p ≤ 1/2`, the resulting uniform
bound loses only a factor of two. -/
theorem extremalNumber_le_of_nearRegular {W : Type*} (H : SimpleGraph W)
    {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) {q : ℕ} (hq : 3 < q)
    (hscale : (q : ℝ) * (3 / (q : ℝ)) ^ p ≤ 1 / 2)
    (hnear : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], H.Free G →
      (∀ v, (G.degree v : ℝ) ≤ 4 * (q : ℝ) * (G.edgeFinset.card : ℝ) / (n : ℝ)) →
      (G.edgeFinset.card : ℝ) ≤ c * (n : ℝ) ^ p)
    (n : ℕ) : (extremalNumber n H : ℝ) ≤ 2 * c * (n : ℝ) ^ p := by
  let C := 2 * c
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change _ ≤ C * _
  induction n using Nat.strong_induction_on with | _ n ih =>
  have hpn := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) p
  have hext := extremalNumber_le_iff_of_nonneg (V := Fin n) H (mul_nonneg hC hpn)
  rw [Fintype.card_fin] at hext
  apply hext.mpr
  intro G _ hfree
  by_cases hnq : n < q
  · -- Small hosts are already near-regular: every degree is at most the number of edges.
    have hsmall (v : Fin n) : (G.degree v : ℝ) ≤ 4 * (q : ℝ) * G.edgeFinset.card / n := by
      apply (le_div_iff₀ (by exact_mod_cast v.pos : (0 : ℝ) < n)).2
      have hd : (G.degree v : ℝ) ≤ G.edgeFinset.card := by
        exact_mod_cast G.degree_le_card_edgeFinset v
      have hn : (n : ℝ) ≤ 4 * q := by exact_mod_cast (by omega : n ≤ 4 * q)
      calc
        _ ≤ (G.edgeFinset.card : ℝ) * (4 * (q : ℝ)) :=
          mul_le_mul hd hn (by positivity) (by positivity)
        _ = _ := mul_comm ..
    exact (hnear n G hfree hsmall).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hpn)
  -- In a putative counterexample, not too many edges can touch the high-degree set `T`:
  -- apply the induction hypothesis on each of `q` enlarged partition classes.
  by_contra! hdense
  have he : 0 < G.edgeFinset.card := by exact_mod_cast (mul_nonneg hC hpn).trans_lt hdense
  have hqn : q ≤ n := le_of_not_gt hnq
  have hq0 : 0 < q := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast hq0.trans_le hqn
  obtain ⟨T, hT, hdeg⟩ := exists_trim G q he
  obtain ⟨P, hP, hcard⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset (Fin n))
    hq0.ne' (by simpa only [card_univ, Fintype.card_fin] using hqn)
  let r : ℝ := 3 / q
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one (by exact_mod_cast hq0 : (0 : ℝ) < q)).2 (by exact_mod_cast hq)
  have hpart (U : Finset (Fin n)) (hU : U ∈ P.parts) :
      ((G.induce (↑(T ∪ U) : Set (Fin n))).edgeFinset.card : ℝ) ≤ C * ((n : ℝ) * r) ^ p := by
    have hsize := part_union_bound hq0 hqn T hT P hP hcard U hU
    have hlt : (T ∪ U).card < n := by
      exact_mod_cast hsize.trans_lt (mul_lt_of_lt_one_right hn hr1)
    have hfree' : H.Free (G.induce (↑(T ∪ U) : Set (Fin n))) :=
      fun h => hfree (h.trans ⟨Copy.induce G _⟩)
    have hedge : (G.induce (↑(T ∪ U) : Set (Fin n))).edgeFinset.card ≤
        extremalNumber (T ∪ U).card H := by
      rw [← Fintype.card_coe (T ∪ U)]
      exact card_edgeFinset_le_extremalNumber hfree'
    calc
      _ ≤ (extremalNumber (T ∪ U).card H : ℝ) := by exact_mod_cast hedge
      _ ≤ _ := ih _ hlt
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize hp) hC
  have hsum : (∑ U ∈ P.parts, ((G.induce (↑(T ∪ U) : Set (Fin n))).edgeFinset.card : ℝ)) ≤
      C * (n : ℝ) ^ p / 2 := calc
    _ ≤ ∑ _U ∈ P.parts, C * ((n : ℝ) * r) ^ p := sum_le_sum hpart
    _ = (C * (n : ℝ) ^ p) * ((q : ℝ) * r ^ p) := by
      simp only [sum_const, nsmul_eq_mul, hcard, Real.mul_rpow (Nat.cast_nonneg n) hr]
      ring
    _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hscale (mul_nonneg hC hpn)
  have hcut : (G.edgeFinset.card : ℝ) ≤ ((trim G T).edgeFinset.card : ℝ) +
      ∑ U ∈ P.parts, ((G.induce (↑(T ∪ U) : Set (Fin n))).edgeFinset.card : ℝ) := by
    exact_mod_cast edge_count_trim_cover G T P
  have hhalf : (G.edgeFinset.card : ℝ) ≤ 2 * ((trim G T).edgeFinset.card : ℝ) := by
    linarith only [hdense, hsum, hcut]
  -- The remaining spanning subgraph has at least half the edges and bounded degrees.
  have hreg (v : Fin n) : ((trim G T).degree v : ℝ) ≤
      4 * (q : ℝ) * ((trim G T).edgeFinset.card : ℝ) / n := by
    apply (le_div_iff₀ hn).2
    calc
      _ ≤ 2 * (q : ℝ) * (G.edgeFinset.card : ℝ) := by exact_mod_cast hdeg v
      _ ≤ 2 * (q : ℝ) * (2 * ((trim G T).edgeFinset.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = _ := by ring
  have hgood := hnear n (trim G T) (fun h => hfree (h.mono_right (trim_le G T))) hreg
  dsimp only [C] at hdense
  linarith only [hdense, hhalf, hgood]

private lemma exists_regularization_parameter {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 3 < q ∧ (q : ℝ) * (3 / (q : ℝ)) ^ (1 + ε) ≤ 1 / 2 := by
  have hlim : Tendsto (fun q : ℕ => (q : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨q, hq, hpow⟩ := ((eventually_ge_atTop (4 : ℕ)).and
    (hlim.eventually_ge_atTop (2 * 3 ^ (1 + ε)))).exists
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨q, by omega, ?_⟩
  rw [Real.div_rpow (by norm_num) hq'.le, Real.rpow_add hq', Real.rpow_one,
    mul_div_assoc', mul_div_mul_left _ _ hq'.ne']
  exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hq' _) (by norm_num)).2 (by linarith)

/-- Erdős–Simonovits reduction for extremal upper bounds: it suffices to establish the
edge bound on near-regular `H`-free hosts. The constant `c` may depend on `K` (and on
`H` and `ε`), but not on the host size `n`. There is no minimum-degree hypothesis. -/
theorem extremalNumber_isBigO_of_nearRegular {W : Type*} (H : SimpleGraph W)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : ∀ K : ℝ, 1 ≤ K → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], H.Free G →
        (∀ v, (G.degree v : ℝ) ≤ K * (G.edgeFinset.card : ℝ) / (n : ℝ)) →
        (G.edgeFinset.card : ℝ) ≤ c * (n : ℝ) ^ (1 + ε)) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  obtain ⟨q, hq, hs⟩ := exists_regularization_parameter hε
  obtain ⟨c, hc, h⟩ := hnear (4 * (q : ℝ)) (by exact_mod_cast (by omega : 1 ≤ 4 * q))
  refine Asymptotics.IsBigO.of_bound (2 * c) (Eventually.of_forall fun n => ?_)
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact extremalNumber_le_of_nearRegular H (by linarith) hc.le hq hs h n

end Erdos571
