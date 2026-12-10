import Submission.Annular

/-!
# A divergent deletion profile forcing four colors

The inverse of the finite-obstruction bound grows to infinity but stays below
any prescribed transversal budget on the corresponding witness sizes.
The resulting coloring criterion applies to arbitrary vertex types.
-/

namespace E74

open Filter SimpleGraph

universe u

/-- The annular cutoff is positive at every index. -/
theorem cutoff_pos (t : ℕ) : 0 < cutoff t := by
  unfold cutoff domBound
  positivity

/-- The annular cutoff increases with the transversal budget. -/
theorem cutoff_monotone : Monotone cutoff := by
  intro i j hij
  apply domBound_mono hij
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right hij 1) 2)

/-- Witness size corresponding to transversal budget `n + 2`. -/
def bound (n : ℕ) : ℕ := transversalBound (cutoff (n + 2)) (n + 2)

theorem bound_monotone : Monotone bound := by
  intro i j hij
  exact transversalBound_mono (cutoff_monotone (Nat.add_le_add_right hij 2))
    (Nat.add_le_add_right hij 2)

theorem le_bound (n : ℕ) : n ≤ bound n :=
  (Nat.le_add_right n 2).trans (budget_le_transversalBound (cutoff_pos (n + 2)) (n + 2))

theorem exists_le_bound (n : ℕ) : ∃ k, n ≤ bound k := ⟨n, le_bound n⟩

/-- A slowly growing, divergent upper bound for local bipartizing deletions. -/
noncomputable def slow (n : ℕ) : ℕ := Nat.find (exists_le_bound n)

theorem slow_spec (n : ℕ) : n ≤ bound (slow n) := Nat.find_spec (exists_le_bound n)

theorem slow_le {n k : ℕ} (h : n ≤ bound k) : slow n ≤ k :=
  Nat.find_min' (exists_le_bound n) h

theorem slow_monotone : Monotone slow := by
  intro n m hnm
  exact slow_le (hnm.trans (slow_spec m))

/-- On all witness sizes for budget `t`, the profile is strictly below `t`. -/
theorem slow_below {t n : ℕ} (ht : 2 ≤ t)
    (hn : n ≤ transversalBound (cutoff t) t) : slow n < t := by
  have heq : t - 2 + 2 = t := Nat.sub_add_cancel ht
  have h : n ≤ bound (t - 2) := by simpa only [bound, heq] using hn
  exact lt_of_le_of_lt (slow_le h) (by omega)

/-- Despite these local restrictions, the profile tends to infinity. -/
theorem slow_tendsto : Tendsto slow atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  apply Filter.eventually_atTop.mpr
  refine ⟨bound b + 1, fun n hn => ?_⟩
  by_contra h
  have hle : slow n ≤ b := by omega
  have := (slow_spec n).trans (bound_monotone hle)
  omega

/-- The slow local-deletion profile forces four colors on finite graphs. -/
theorem finite_colorable_of_profile {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : ∀ S : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ slow S.card ∧
      ((G.deleteEdges E).induce (S : Set V)).IsBipartite) : G.Colorable 4 := by
  apply finite_colorable_of_transversals G
  intro t ht
  apply transversal_of_local_deletions G (cutoff t) t (by omega)
  intro S hS
  obtain ⟨E, hE, hb⟩ := h S
  exact ⟨E, lt_of_le_of_lt hE (slow_below ht hS), hb⟩

/-- The de Bruijn–Erdős compactness step, using finite Rado selection. -/
theorem colorable_of_finite_induced {V : Type u} (G : SimpleGraph V) (k : ℕ)
    (h : ∀ s : Finset V, (G.induce (s : Set V)).Colorable k) : G.Colorable k := by
  classical
  let c (s : Finset V) : (G.induce (s : Set V)).Coloring (Fin k) := (h s).some
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V => Fin k)
    (fun s v => c s v)
  refine ⟨Coloring.mk χ ?_⟩
  intro v w hvw heq
  obtain ⟨t, hst, ht⟩ := hχ {v, w}
  have hv : v ∈ ({v, w} : Finset V) := by simp
  have hw : w ∈ ({v, w} : Finset V) := by simp
  have hcv := ht ⟨v, hv⟩
  have hcw := ht ⟨w, hw⟩
  exact (c t).valid (v := ⟨v, hst hv⟩) (w := ⟨w, hst hw⟩) hvw
    (hcv.symm.trans (heq.trans hcw))

/-- Local deletion bounds pass to every induced graph, without any monotonicity
assumption on the bound. Deleted edges outside the induced graph are discarded. -/
theorem local_deletions_induce {V : Type u} (G : SimpleGraph V) (f : ℕ → ℕ)
    (T : Set V)
    (h : ∀ S : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f S.card ∧
      ((G.deleteEdges E).induce (S : Set V)).IsBipartite) :
    ∀ S : Finset T, ∃ E : Finset (Sym2 T), E.card ≤ f S.card ∧
      (((G.induce T).deleteEdges E).induce (S : Set T)).IsBipartite := by
  classical
  intro S
  obtain ⟨E, hE, hb⟩ := h (S.image (Subtype.val : T → V))
  let j : Sym2 T → Sym2 V := Sym2.map Subtype.val
  have hj : Function.Injective j := Sym2.map.injective Subtype.val_injective
  let F := E.preimage j hj.injOn
  refine ⟨F, ?_, ?_⟩
  · have hF : F.card ≤ E.card := by
      dsimp [F]
      rw [Finset.card_preimage]
      exact Finset.card_filter_le _ _
    exact hF.trans (by
      simpa only [Finset.card_image_of_injective S Subtype.val_injective] using hE)
  · apply hb.of_hom
    refine ⟨fun x => ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩, ?_⟩
    intro a b hab
    change ((G.induce T).deleteEdges F).Adj a.val b.val at hab
    change (G.deleteEdges E).Adj a.val.val b.val.val
    obtain ⟨hab, hnot⟩ := deleteEdges_adj.mp hab
    refine deleteEdges_adj.mpr ⟨hab, ?_⟩
    intro hd
    apply hnot
    exact Finset.mem_preimage.mpr hd

/-- On an arbitrary vertex type, the slow local-deletion profile forces a
uniform four-coloring. No finiteness or countability hypothesis is needed. -/
theorem colorable_of_profile {V : Type u} (G : SimpleGraph V)
    (h : ∀ S : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ slow S.card ∧
      ((G.deleteEdges E).induce (S : Set V)).IsBipartite) : G.Colorable 4 := by
  classical
  apply colorable_of_finite_induced G 4
  intro S
  exact finite_colorable_of_profile (G.induce (S : Set V))
    (local_deletions_induce G slow (S : Set V) h)

end E74
