import Submission.E713.PortUpperDefs

/-! # A finite record gives a uniform hereditary bound

The maximum is taken over vertex subsets of one fixed host, never over graph
orders. Only the maximizing induced graph, relabeled by `Fin`, needs the cap.
-/

open Finset SimpleGraph
open scoped BigOperators
noncomputable section
namespace E713.Port

private theorem record_darts_iso {U V : Type*} [Fintype U] [Fintype V]
    {J : SimpleGraph U} {G : SimpleGraph V} (e : J ≃g G) : Darts J = Darts G := by
  classical
  exact Fintype.sum_equiv e.toEquiv _ _ fun x => (e.degree_eq x).symm

/-- Each induced graph of the smaller host is isomorphic to the graph on
its image finset in the larger host. -/
private theorem record_pullback {m n : ℕ} {J : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (e : J ↪g G) {L : ℝ} (hh : HereditaryBound G L) : HereditaryBound J L := by
  intro T
  let U := T.map e.toEmbedding
  let i : J.induce (T : Set _) ≃g G.induce (U : Set _) :=
    { toEquiv := Finset.equivMap e.toEmbedding T
      map_rel_iff' := fun {x y} => e.map_adj_iff (v := x.val) (w := y.val) }
  rw [record_darts_iso i]
  simpa only [U, card_map] using hh U

private def recordDensity {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℝ :=
  (Darts (G.induce (S : Set _)) : ℝ) / (S.card * Real.sqrt S.card)

private theorem recordDensity_spec {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (Darts (G.induce (S : Set _)) : ℝ) = recordDensity G S * S.card * Real.sqrt S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [Darts]
  · have hs : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
    rw [recordDensity, mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Given a cap for positive hereditary records and the arc bound on free
`Fin`-labeled graphs, all free `Fin`-labeled graphs have one hereditary bound.
The forbidden graph's vertex type is independent of the host labels. -/
theorem coarseRecord {A : Type*} (F : SimpleGraph A) (R : ℝ)
    (hCap : ∃ B : ℝ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℝ),
      0 < L → 0 < n → (Darts G : ℝ) = L * n * Real.sqrt n → HereditaryBound G L →
      (∀ H : SimpleGraph (Fin n), H ≤ G → (arcCount H : ℝ) ≤ R * (n : ℝ)^(5/3 : ℝ)) → L ≤ B)
    (hArc : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), F.Free H →
      (arcCount H : ℝ) ≤ R * (m : ℝ)^(5/3 : ℝ)) :
    ∃ L0 : ℝ, 0 < L0 ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)), F.Free G → HereditaryBound G L0 := by
  obtain ⟨B, hB⟩ := hCap
  have hpos : 0 < max B 1 := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨max B 1, hpos, ?_⟩
  intro n G hf
  obtain ⟨S, hmax⟩ := Finite.exists_max (recordDensity G)
  let L := recordDensity G S
  have hh : HereditaryBound G L := by
    intro T
    rw [recordDensity_spec G T]
    gcongr; exact hmax T
  have hL : L ≤ max B 1 := by
    by_cases hp : 0 < L
    · have hs : 0 < S.card := by
        by_contra h
        simp [L, recordDensity, Nat.eq_zero_of_not_pos h] at hp
      let I := G.induce (S : Set _)
      let J := I.comap S.equivFin.symm
      let i : J ≃g I := Iso.comap S.equivFin.symm I
      let e : J ↪g G := (Embedding.induce (S : Set _)).comp i.toEmbedding
      refine (hB J L hp hs ?_ (record_pullback e hh) ?_).trans (le_max_left B 1)
      · rw [record_darts_iso i]
        exact recordDensity_spec G S
      · intro H hHJ
        exact hArc H fun hFH => hf ((hFH.trans_le hHJ).trans e.isContained)
    · exact (le_of_not_gt hp).trans hpos.le
  intro T
  exact (hh T).trans (by gcongr)

end E713.Port
