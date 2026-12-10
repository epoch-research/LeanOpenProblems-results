import Submission.Regularize
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! # Reducing an extremal upper bound to graphs with comparable degrees -/

namespace Erdos571

open SimpleGraph Filter Finset

/-- Inside an induced graph, erasing a vertex loses exactly its degree there. -/
private theorem pd_edges_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : (s : Set V)) :
    #(G.induce (↑(s.erase v.val) : Set V)).edgeFinset + (G.induce (s : Set V)).degree v =
      #(G.induce (s : Set V)).edgeFinset := by
  classical
  let J := G.induce (s : Set V)
  let i : G.induce (↑(s.erase v.val) : Set V) ≃g J.induce {v}ᶜ := {
    toFun := fun x ↦ ⟨⟨x.val, (mem_erase.mp x.property).2⟩,
      fun h ↦ (mem_erase.mp x.property).1 (congrArg Subtype.val h)⟩
    invFun := fun x ↦ ⟨x.val.val, mem_erase.mpr ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }
  rw [i.card_edgeFinset_eq, J.card_edgeFinset_induce_compl_singleton,
    J.card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (J.degree_le_card_edgeFinset v)

/-- Prune an induced subgraph of positive excess `edges - d * vertices` to minimum
    degree at least `d`, and relabel it by an initial segment of the naturals. -/
private theorem pd_pruned_core {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfull : d * n < #G.edgeFinset) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ∃ J : SimpleGraph (Fin m), ∃ _ : DecidableRel J.Adj,
      J ⊑ G ∧ ∀ v, d ≤ J.degree v := by
  classical
  -- Adding the constant `d*n` to the excess lets us maximize a natural-valued score.
  let score (s : Finset (Fin n)) := #(G.induce (s : Set (Fin n))).edgeFinset + d * (n - #s)
  obtain ⟨s, _, hs⟩ := exists_max_image univ score univ_nonempty
  have huniv : score univ = #G.edgeFinset := by
    simpa [score] using
      (card_filter_edgeFinset_toFinset_subset (G := G) (univ : Finset (Fin n))).symm
  have hpos : d * n < score s := (hfull.trans_eq huniv.symm).trans_le (hs _ (mem_univ _))
  have hsn : #s ≤ n := by simpa using s.card_le_univ
  let J := G.induce (s : Set (Fin n))
  have hspos : 0 < #s := by
    by_contra! hz
    have hs0 : #s = 0 := by omega
    have hJ0 : #J.edgeFinset = 0 := Nat.eq_zero_of_le_zero (by
      simpa [J, hs0] using J.card_edgeFinset_le_card_choose_two)
    change d * n < #J.edgeFinset + d * (n - #s) at hpos
    simp [hJ0, hs0] at hpos
  have hlo (v : (s : Set (Fin n))) : d ≤ J.degree v := by
    have he := pd_edges_erase G s v
    change #(G.induce (↑(s.erase v.val) : Set (Fin n))).edgeFinset + J.degree v = #J.edgeFinset at he
    have hdel := hs (s.erase v.val) (mem_univ _)
    have hc := card_erase_add_one v.property
    have hsub : n - #(s.erase v.val) = n - #s + 1 := by omega
    change #(G.induce (↑(s.erase v.val) : Set (Fin n))).edgeFinset + d * (n - #(s.erase v.val)) ≤
      #J.edgeFinset + d * (n - #s) at hdel
    rw [hsub, Nat.mul_add, Nat.mul_one] at hdel
    omega
  let i := J.overFinIso (Fintype.card_coe s)
  refine ⟨#s, hspos, hsn, J.overFin (Fintype.card_coe s), inferInstanceAs (DecidableRel _),
    ⟨(Copy.induce G _).comp i.symm.toCopy⟩, ?_⟩
  intro v
  obtain ⟨x, rfl⟩ := i.surjective v
  exact (hlo x).trans_eq (i.degree_eq x).symm

/-- For a superlinear power it suffices to bound the common degree scale `d` of
    nonempty forbidden-graph-free graphs having all degrees in `[d, K*d]`. -/
theorem upper_of_almost_regular {W : Type*} (H : SimpleGraph W) {u : ℝ} (hu : 0 < u)
    (h : ∀ K : ℕ, 0 < K → ∃ d0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ), d0 ≤ d → H.Free G →
      (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K * d) → (d : ℝ) ≤ C * (n : ℝ) ^ u) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + u)) := by
  classical
  apply upper_of_bounded_maxDegree H hu
  intro K hK
  obtain ⟨k, hk⟩ := exists_nat_gt K
  have hkpos : 0 < k := by exact_mod_cast hK.trans hk
  obtain ⟨d0, C, hC, bound⟩ := h (4 * k) (by omega)
  refine ⟨2 * (C + d0 + 1), ?_⟩
  intro n G inst hG hdeg
  by_cases hn0 : n = 0
  · subst n
    have he : G.edgeFinset = ∅ := eq_empty_of_forall_notMem fun e ↦ isEmptyElim e
    rw [he]; simp only [card_empty, Nat.cast_zero]; positivity
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hone : 1 ≤ (n : ℝ) ^ u := Real.one_le_rpow (by exact_mod_cast hn) hu.le
  let d := #G.edgeFinset / (2 * n)
  have hup : #G.edgeFinset ≤ (2 * n) * (d + 1) := (Nat.lt_mul_div_succ _ (by omega : 0 < 2*n)).le
  have hscale : (d : ℝ) + 1 ≤ (C + d0 + 1) * (n : ℝ) ^ u := by
    by_cases hd : d0 + 1 ≤ d
    · have hdpos : 0 < d := by omega
      have hfull : d * n < #G.edgeFinset := calc
        d * n < 2 * (d * n) := by have := Nat.mul_pos hdpos hn; omega
        _ = (2 * n) * d := by ring
        _ ≤ _ := Nat.mul_div_le _ _
      obtain ⟨m, hm, hmn, J, instJ, hJG, hlo⟩ := pd_pruned_core G hfull
      have hcap : n * G.maxDegree ≤ k * #G.edgeFinset := by
        exact_mod_cast hdeg.trans (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))
      have hmax : G.maxDegree ≤ 4 * k * d := by
        apply Nat.le_of_mul_le_mul_left _ hn
        calc n * G.maxDegree ≤ k * #G.edgeFinset := hcap
             _ ≤ k * ((2 * n) * (d + 1)) := Nat.mul_le_mul_left _ hup
             _ ≤ k * ((2 * n) * (2 * d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
             _ = n * (4 * k * d) := by ring
      have hlocal := bound m hm J d (by omega) (fun hc ↦ hG (hc.trans hJG)) hlo
        (fun v ↦ (J.degree_le_maxDegree v).trans (hJG.maxDegree_mono.trans hmax))
      have hdn : (d : ℝ) ≤ C * (n : ℝ) ^ u := hlocal.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmn) hu.le) hC)
      have h1 : 1 ≤ ((d0 : ℝ) + 1) * (n : ℝ) ^ u := calc
        (1 : ℝ) ≤ d0 + 1 := le_add_of_nonneg_left (Nat.cast_nonneg d0)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hone
      linarith only [hdn, h1]
    · have hdd : (d : ℝ) ≤ d0 := by exact_mod_cast (show d ≤ d0 by omega)
      exact (show (d : ℝ) + 1 ≤ C + d0 + 1 by linarith).trans
        (le_mul_of_one_le_right (by positivity) hone)
  calc
    (#G.edgeFinset : ℝ) ≤ (2 * n) * ((d : ℝ) + 1) := by exact_mod_cast hup
    _ ≤ (2 * n) * ((C + d0 + 1) * (n : ℝ) ^ u) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by rw [Real.rpow_add hn', Real.rpow_one]; ring

end Erdos571
