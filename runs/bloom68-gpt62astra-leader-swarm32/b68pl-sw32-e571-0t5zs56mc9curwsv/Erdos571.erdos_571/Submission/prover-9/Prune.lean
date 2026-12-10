import Mathlib

namespace Erdos571
open Finset SimpleGraph
open scoped Classical

/-- Peeling vertices of degree at most `d` must leave a nonempty subgraph if
there are more than `d` edges per vertex initially. -/
theorem exists_contained_min_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (h : d * Fintype.card V < G.edgeFinset.card) :
    ∃ (m : ℕ) (K : SimpleGraph (Fin m)),
      0 < m ∧ m ≤ Fintype.card V ∧ K ⊑ G ∧ ∀ x, d < K.degree x := by
  let P (m : ℕ) := ∃ K : SimpleGraph (Fin m), K ⊑ G ∧ d * m < K.edgeFinset.card
  have P0 : P (Fintype.card V) :=
    ⟨G.overFin rfl, (G.overFinIso rfl).isContained', (G.overFinIso rfl).card_edgeFinset_eq ▸ h⟩
  have exP : ∃ m, P m := ⟨_, P0⟩
  let m := Nat.find exP
  obtain ⟨K, hkg, hK⟩ : P m := Nat.find_spec exP
  have hmpos : 0 < m := by
    by_contra! hm
    have hm' : m = 0 := Nat.eq_zero_of_le_zero hm
    let : IsEmpty (Fin m) := hm' ▸ inferInstanceAs (IsEmpty (Fin 0))
    have hem : K.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem (fun e _ => isEmptyElim e)
    rw [hem, Finset.card_empty] at hK
    omega
  refine ⟨m, K, hmpos, Nat.find_min' exP P0, hkg, ?_⟩
  intro x
  by_contra! hx
  let s : Set (Fin m) := {x}ᶜ
  let B := K.induce s
  have hs : Fintype.card s = m - 1 := by
    dsimp only [s]
    rw [Fintype.card_compl_set, Fintype.card_fin, Fintype.card_unique]
  have hdeg : d * (m-1) < B.edgeFinset.card := by
    dsimp [B,s]
    rw [K.card_edgeFinset_induce_compl_singleton x, K.card_edgeFinset_deleteIncidenceSet x]
    have hsplit : m-1+1 = m := Nat.succ_pred_eq_of_pos hmpos
    have heq : d * (m-1) + d = d*m := by rw [← Nat.mul_succ]; exact congrArg (d * ·) hsplit
    omega
  have hB : P (m-1) := ⟨B.overFin hs, (B.overFinIso hs).isContained'.trans
      ((SimpleGraph.Copy.induce K s).isContained.trans hkg), (B.overFinIso hs).card_edgeFinset_eq ▸ hdeg⟩
  exact Nat.find_min exP (show m-1 < m by omega) hB

private noncomputable def flipCut {V : Type*} (x : V) : (V → Bool) ≃ (V → Bool) where
  toFun c v := if v = x then !(c v) else c v
  invFun c v := if v = x then !(c v) else c v
  left_inv c := by ext v; by_cases h : v = x <;> simp [h]
  right_inv c := by ext v; by_cases h : v = x <;> simp [h]

private theorem cut_count {V : Type*} [Fintype V] {x y : V} (h : x ≠ y) :
    (∑ c : V → Bool, 2 * (if c x ≠ c y then 1 else 0 : ℕ)) = Fintype.card (V → Bool) := by
  let f (c : V → Bool) : ℕ := if c x ≠ c y then 1 else 0
  have hf (c : V → Bool) : f c + f (flipCut x c) = 1 := by
    simp only [f, flipCut, Equiv.coe_fn_mk, if_neg h.symm]
    cases c x <;> cases c y <;> decide
  change (∑ c, 2 * f c) = _
  calc
    _ = (∑ c, f c) + ∑ c, f c := by simp_rw [two_mul, Finset.sum_add_distrib]
    _ = ∑ c, (f c + f (flipCut x c)) := by rw [Finset.sum_add_distrib, Equiv.sum_comp]
    _ = _ := by simp [hf]

/-- One of the binary cuts retains at least half of the graph's edges. -/
theorem exists_dense_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧ G.edgeFinset.card ≤ 2 * B.edgeFinset.card := by
  let arcs : Finset (V × V) := univ.filter (fun (x,y) => G.Adj x y)
  let w (c : V → Bool) := (arcs.filter (fun e => c e.1 ≠ c e.2)).card
  have hsum : (∑ c, 2*w c) = Fintype.card (V → Bool) * arcs.card := by
    simp_rw [w, Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcut (e : V × V) (he : e ∈ arcs) : e.1 ≠ e.2 :=
      ((Finset.mem_filter.mp he).2).ne
    simpa [mul_comm] using Finset.sum_congr rfl (fun e he => cut_count (hcut e he))
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image univ w univ_nonempty
  have hle : arcs.card ≤ 2 * w c := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card (V → Bool)) _ Fintype.card_pos
    rw [← hsum]
    simpa using Finset.sum_le_sum (s := univ) (fun c' h' => Nat.mul_le_mul_left 2 (hc c' h'))
  let s : Set V := {v | c v = true}
  let t : Set V := {v | c v = false}
  have hdisj : Disjoint s t := Set.disjoint_left.mpr fun _ hs ht => Bool.noConfusion (hs.symm.trans ht)
  let B := G.between s t
  refine ⟨B, between_le, between_isBipartite hdisj, ?_⟩
  have hcnt : 2 * B.edgeFinset.card = w c := by
    rw [B.two_mul_card_edgeFinset]
    congr 1
    ext ⟨x,y⟩
    simp only [arcs, B, s, t, Finset.mem_filter, Finset.mem_univ, true_and,
      between_adj, Set.mem_ofPred_eq]
    cases c x <;> cases c y <;> simp
  have hG : 2 * G.edgeFinset.card = arcs.card := G.two_mul_card_edgeFinset
  calc
    G.edgeFinset.card ≤ w c := by omega
    _ = 2 * B.edgeFinset.card := hcnt.symm
    _ ≤ _ := le_of_eq (by congr; apply Subsingleton.elim)

end Erdos571
