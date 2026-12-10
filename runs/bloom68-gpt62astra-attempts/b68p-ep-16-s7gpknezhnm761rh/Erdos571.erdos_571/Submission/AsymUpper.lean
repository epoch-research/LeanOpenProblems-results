import Submission.Base

/-! Passing from colored, bipartite hosts to ordinary extremal numbers. -/

namespace E571
open SimpleGraph Finset Asymptotics Filter

/-- An edge-preserving map on the pattern slots is a homomorphism on the
underlying simple graph, regardless of the ordering of the endpoints. -/
def Pat.homOfSlots (P : Pat) {X : Type} {G : SimpleGraph X} (f : P.V → X)
    (hf : ∀ e, G.Adj (f (P.l e)) (f (P.r e))) : P.graph →g G where
  toFun := f
  map_rel' := by
    rintro a b ⟨⟨e, he⟩, _⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hf e
    · exact (hf e).symm

private theorem contained_of_fits {P : Pat} {X : Type} {G : SimpleGraph X} {s : X → Bool}
    (h : P.Fits G s) : P.graph ⊑ G := by
  obtain ⟨f, hf, _⟩ := h
  exact ⟨(P.homOfSlots f hf).toCopy f.injective⟩

private def cut {X : Type} (G : SimpleGraph X) (s : X → Bool) : SimpleGraph X :=
  G ⊓ (⊤ : SimpleGraph Bool).comap s

open scoped Classical in
private theorem half_colorings {X : Type} [Fintype X] {a b : X} (hab : a ≠ b) :
    2 * #(univ.filter (fun s : X → Bool => s a ≠ s b)) = Fintype.card (X → Bool) := by
  classical
  -- Flip the color at just one endpoint to exchange crossing and noncrossing colorings.
  let flip : (X → Bool) ≃ (X → Bool) :=
    Equiv.piCongrRight fun x => if x = a then Equiv.boolNot else Equiv.refl Bool
  have h : #(univ.filter (fun s : X → Bool => s a ≠ s b)) =
      #(univ.filter (fun s : X → Bool => ¬ s a ≠ s b)) := by
    apply card_equiv flip
    intro s
    simp [flip, hab.symm, Bool.eq_not_iff]
  have hsum := card_filter_add_card_filter_not (s := univ) (fun s : X → Bool => s a ≠ s b)
  rw [← h, card_univ] at hsum
  omega

open scoped Classical in
/-- Every graph has a cut keeping at least half its edges. Double count pairs
`(coloring, edge)` such that the edge crosses the cut. -/
private theorem exists_large_cut {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] :
    ∃ s : X → Bool, #G.edgeFinset ≤ 2 * #(cut G s).edgeFinset := by
  classical
  let r (s : X → Bool) (e : Sym2 X) : Prop := ¬ (e.map s).IsDiag
  have hcut (s : X → Bool) : (cut G s).edgeFinset = G.edgeFinset.bipartiteAbove r s := by
    ext e
    rw [mem_bipartiteAbove, mem_edgeFinset, mem_edgeFinset]
    induction e using Sym2.inductionOn with
    | _ a b => rfl
  have hedge (e : Sym2 X) (he : e ∈ G.edgeFinset) :
      2 * #(univ.bipartiteBelow r e) = Fintype.card (X → Bool) := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := (G.mem_edgeSet.mp (mem_edgeFinset.mp he)).ne
      simpa only [r, bipartiteBelow, Sym2.map_mk, Sym2.mk_isDiag_iff] using half_colorings hab
  have hsum : ∑ s : X → Bool, 2 * #(cut G s).edgeFinset =
      ∑ _ : X → Bool, #G.edgeFinset := by
    simp_rw [hcut]
    rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum,
      sum_congr rfl hedge]
    simp [Nat.mul_comm]
  by_contra! h
  exact (sum_lt_sum_of_nonempty univ_nonempty (fun s _ => h s)).ne hsum

/-- A pattern upper bound stated only for bipartite hosts implies the ordinary
extremal-number big-O bound, with a loss of just a factor of two. -/
theorem Pat.Upper.isBigO_extremalNumber {P : Pat} {α : ℝ} (hP : P.Upper α) :
    (fun n : ℕ => (extremalNumber n P.graph : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) := by
  classical
  obtain ⟨C, hC, h⟩ := hP
  refine isBigO_iff'.mpr ⟨2 * C, by positivity, Eventually.of_forall fun n => ?_⟩
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by positivity)).2
  intro G _ hG
  obtain ⟨s, hs⟩ := exists_large_cut G
  have hsmall : (#(cut G s).edgeFinset : ℝ) ≤ C * (Fintype.card (Fin n) : ℝ) ^ α := by
    by_contra! hlt
    have hfits := h _ (cut G s) s (fun _ _ hxy => hxy.2) hlt
    exact hG ((contained_of_fits hfits).mono_right inf_le_left)
  have hs' : (#G.edgeFinset : ℝ) ≤ 2 * #(cut G s).edgeFinset := by exact_mod_cast hs
  linarith

end E571
