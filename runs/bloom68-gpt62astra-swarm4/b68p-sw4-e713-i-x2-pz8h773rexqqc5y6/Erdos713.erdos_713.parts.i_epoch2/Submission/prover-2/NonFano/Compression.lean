import Submission.NonFano.Favorite
import Submission.NonFano.TwinQuotient

/-!
# Finite compression to a nine-fold clone

`exists_fin` selects coherent favorite nine-sets and extracts their complete-block
quotient on `Fin s`. It bounds the ambient order and edge count on both sides,
and transfers the ordered codegree excess. The loss estimates use the ambient
order `Fintype.card V`; no positivity of the number of surviving classes is needed.
-/

namespace NonFano.Compression

open SimpleGraph Finset

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Over each base neighbor there are exactly `k` clone neighbors. -/
theorem degree_clone (Q : SimpleGraph V) [DecidableRel Q.Adj] (k : ℕ) (v : V × Fin k) :
    (clone Q k).degree v = k * Q.degree v.1 := by
  let e : (clone Q k).neighborSet v ≃ (Q.neighborSet v.1 × Fin k) :=
    { toFun := fun w => (⟨w.val.1, w.property⟩, w.val.2)
      invFun := fun w => ⟨(w.1.val, w.2), w.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_prod, Fintype.card_fin, card_neighborSet_eq_degree,
    Nat.mul_comm k] using Fintype.card_congr e

open scoped Classical in
/-- Exact edge count of a balanced clone, including the case `k = 0`. -/
theorem card_edgeFinset_clone (Q : SimpleGraph V) [DecidableRel Q.Adj] (k : ℕ) :
    (clone Q k).edgeFinset.card = k^2 * Q.edgeFinset.card := by
  apply Nat.mul_left_cancel (n := 2) (by decide)
  calc
    _ = ∑ v, (clone Q k).degree v := (clone Q k).sum_degrees_eq_twice_card_edges.symm
    _ = k * (k * ∑ v, Q.degree v) := by
      simp_rw [Fintype.sum_prod_type, degree_clone]
      change (∑ v : V, ∑ _ : Fin k, k * Q.degree v) = _
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
    _ = _ := by rw [Q.sum_degrees_eq_twice_card_edges]; ring

open scoped Classical in
/-- Containment need not be induced: the edge map of the clone copy is injective. -/
theorem edge_le_of_clone_contained {W : Type*} [Fintype W]
    {Q : SimpleGraph V} [DecidableRel Q.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
    {k : ℕ} (h : clone Q k ⊑ G) : k^2 * Q.edgeFinset.card ≤ G.edgeFinset.card := by
  obtain ⟨f⟩ := h
  rw [← card_edgeFinset_clone]
  simpa only [SimpleGraph.edgeFinset_card] using Fintype.card_le_of_embedding f.mapEdgeSet

variable [DecidableEq V]

open scoped Classical in
/-- Extract a nine-clone with explicit order, edge, and excess bounds. The edge
loss coefficient before rounding up to `10000` is `2 * 219 + 729 * 4 = 3354`. -/
theorem exists_fin (G : SimpleGraph V) [DecidableRel G.Adj] (d u : ℝ)
    (hd : 0 < d) (hu : 0 < u) (hu16 : u ≤ 1 / 16)
    (hmax : ∀ w, (G.degree w : ℝ) ≤ 2 * d)
    (hv : Favorite.degreeVariance G d ≤ u^3 * (Fintype.card V : ℝ) * d^2)
    (hm : Favorite.failureMass G ≤ u^2 * (Fintype.card V : ℝ) * d^2) :
    ∃ (s : ℕ) (Q : SimpleGraph (Fin s)),
      clone Q 9 ⊑ G ∧
      9 * s ≤ Fintype.card V ∧
      (Fintype.card V : ℝ) ≤ 9 * (s : ℝ) + 219 * u * (Fintype.card V : ℝ) ∧
      81 * Q.edgeFinset.card ≤ G.edgeFinset.card ∧
      (G.edgeFinset.card : ℝ) ≤ 81 * (Q.edgeFinset.card : ℝ) +
        10000 * u * (Fintype.card V : ℝ) * d + 9 * (Fintype.card V : ℝ) ∧
      729 * TwinQuotient.excess Q 1 ≤ TwinQuotient.excess G 9 := by
  obtain ⟨X, S, hX, hbad⟩ := Favorite.extract_small G d u hd hu (by linarith only [hu16]) hv hm
  let T := TwinPick.survivors X S
  have hT : TwinPick.IsTwinSelection G d u X S T := TwinPick.select G d u X S hd hu16 hmax
    (fun w hw => (hX.degree_lo w hw).le)
    (fun w hw => ⟨hX.card_eq w hw, hX.self_mem w hw, hX.bad_le w hw⟩)
  have hloss : ((univ \ T).card : ℝ) ≤ 219 * u * (Fintype.card V : ℝ) := calc
    _ ≤ 73 * ((univ \ X).card : ℝ) := by exact_mod_cast hT.discard_le
    _ ≤ 73 * (3 * u * (Fintype.card V : ℝ)) := by gcongr
    _ = _ := by ring
  obtain ⟨s, Q, hc, hs, he, hx⟩ := TwinQuotient.exists_fin G T S (.ofSelection hT)
    ⌊2 * d⌋₊ ⌊4 * u * d⌋₊ (fun w => Nat.le_floor (hmax w))
    (fun w hw z hz => Nat.le_floor (hT.symmDiff_le w hw z hz))
  have htotal : (univ \ T).card + 9 * s = Fintype.card V := by
    rw [hs]; simpa only [card_univ] using card_sdiff_add_card_eq_card (subset_univ T)
  have htotalR : ((univ \ T).card : ℝ) + 9 * (s : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast htotal
  refine ⟨s, Q, hc, hs.trans_le T.card_le_univ, by linarith only [htotalR, hloss],
    edge_le_of_clone_contained hc, ?_, hx⟩
  calc
    _ ≤ 81 * (Q.edgeFinset.card : ℝ) + (univ \ T).card * (⌊2 * d⌋₊ : ℝ) +
        9 * (Fintype.card V : ℝ) + 729 * (Fintype.card V : ℝ) * (⌊4 * u * d⌋₊ : ℝ) := by
      exact_mod_cast he
    _ ≤ 81 * (Q.edgeFinset.card : ℝ) + (219 * u * (Fintype.card V : ℝ)) * (2 * d) +
        9 * (Fintype.card V : ℝ) + 729 * (Fintype.card V : ℝ) * (4 * u * d) := by
      gcongr <;> first | exact hloss | exact Nat.floor_le (by positivity)
    _ = 81 * (Q.edgeFinset.card : ℝ) + 3354 * u * (Fintype.card V : ℝ) * d +
        9 * (Fintype.card V : ℝ) := by ring
    _ ≤ _ := by gcongr; norm_num

open scoped Classical in
/-- Compression at the scale `d = 3√n`. Both input budgets are now in units of
`9 n²`. Pass `rfl` for `hcard` to use `Fintype.card V`, or `Fintype.card_fin n`
for an ambient graph on `Fin n`. -/
theorem exists_fin_sqrt (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 0 < n) (u : ℝ) (hu : 0 < u) (hu16 : u ≤ 1 / 16)
    (hmax : (G.maxDegree : ℝ) ≤ 6 * Real.sqrt n)
    (hv : Favorite.degreeVariance G (3 * Real.sqrt n) ≤ 9 * u^3 * (n : ℝ)^2)
    (hm : Favorite.failureMass G ≤ 9 * u^2 * (n : ℝ)^2) :
    ∃ (s : ℕ) (Q : SimpleGraph (Fin s)),
      clone Q 9 ⊑ G ∧ 9 * s ≤ n ∧ (n : ℝ) ≤ 9 * (s : ℝ) + 219 * u * n ∧
      81 * Q.edgeFinset.card ≤ G.edgeFinset.card ∧
      (G.edgeFinset.card : ℝ) ≤ 81 * (Q.edgeFinset.card : ℝ) +
        30000 * u * n * Real.sqrt n + 9 * n ∧
      729 * TwinQuotient.excess Q 1 ≤ TwinQuotient.excess G 9 := by
  let d := 3 * Real.sqrt n
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d^2 = 9 * (n : ℝ) := by
    norm_num [d, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hcap (w : V) : (G.degree w : ℝ) ≤ 2 * d := calc
    _ ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree w
    _ ≤ _ := hmax.trans_eq (by dsimp [d]; ring)
  obtain ⟨s, Q, hc, hs, hn', he₁, he₂, hx⟩ := exists_fin G d u hd hu hu16 hcap
    (hv.trans_eq (by rw [hd2, hcard]; ring)) (hm.trans_eq (by rw [hd2, hcard]; ring))
  rw [hcard] at hs hn' he₂
  exact ⟨s, Q, hc, hs, hn', he₁, he₂.trans_eq (by dsimp [d]; ring), hx⟩

end NonFano.Compression
