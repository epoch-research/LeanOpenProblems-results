import Submission.EG.QuotientCycle

/-! Incidence accounting for lifted quotient pieces. The two charge spaces are
(colour, outside vertex) for a call, and a real neighbor of `x` for a hit at `x`.
In each space the charge sets of distinct tasks are disjoint. -/

namespace EG.Quotient

variable {S U Q : Finset ℕ} {col : ℕ → Fin 3} {M : Edges ℕ} {N : ℕ} {D : Finset Task}

theorem Certified.width {t : Task} (h : Certified t U Q col) : t.req.length ≤ 3 := by
  simpa using Fintype.card_le_of_injective _ h.colors

private lemma sum_charges {α : Type*} [DecidableEq α] (A : Task → Finset α) (w : Task → ℕ)
    {T : Finset α} (hd : (D : Set Task).PairwiseDisjoint A) (hs : ∀ t ∈ D, A t ⊆ T)
    (hw : ∀ t ∈ D, w t ≤ (A t).card) : ∑ t ∈ D, w t ≤ T.card :=
  (Finset.sum_le_sum hw).trans <| (Finset.card_biUnion hd).symm.le.trans <|
    Finset.card_le_card (Finset.biUnion_subset.mpr hs)

/-- Charge a request using the real base edge incident to its source. Across
pieces, equality of the colour and the far end determines that real edge. -/
theorem calls_bound (h : Compressible S U Q col M N)
    (hc : ∀ t ∈ D, Certified t U Q col) (hd : (D : Set Task).PairwiseDisjoint Task.base)
    (hs : ∀ t ∈ D, t.base ⊆ M) : calls D ≤ 3 * S.card := by
  classical
  let T := (Finset.univ : Finset (Fin 3)) ×ˢ S
  let A (t : Task) := T.filter fun p => ∃ x ∈ U \ Q, col x = p.1 ∧ s(x,p.2) ∈ t.base
  have hdis : (D : Set Task).PairwiseDisjoint A := by
    intro t ht u hu hne; apply Finset.disjoint_left.mpr
    intro p h1 h2
    obtain ⟨_,x,hx,hcx,hex⟩ := Finset.mem_filter.mp h1
    obtain ⟨_,y,hy,hcy,hey⟩ := Finset.mem_filter.mp h2
    have hz := far_end h hx (hs t ht hex)
    have heq := h.unique x hx y hy p.2 hz (hcx.trans hcy.symm) (hs t ht hex) (hs u hu hey)
    exact hne (hd.elim_finset ht hu _ hex (heq ▸ hey))
  have hw (t : Task) (ht : t ∈ D) : t.req.length ≤ (A t).card := by
    have port (i : Fin t.req.length) : ∃ z, ((t.req.get i).color, z) ∈ A t := by
      obtain ⟨hx,hc,z,hz⟩ := ((hc t ht).pins _ (t.req.get_mem i)).2.1
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩,
        (t.req.get i).src,hx,hc,hz⟩⟩
      exact (h.onS _ _ (hs t ht hz)).2.1
    choose z hz using port
    let f (i : Fin t.req.length) := ((t.req.get i).color,z i)
    have hl := Finset.card_le_card_of_injOn (s := Finset.univ) (t := A t) f
      (fun i _ => hz i) (fun _ _ _ _ he => (hc t ht).colors (congrArg Prod.fst he))
    simpa using hl
  simpa only [calls, T, Finset.card_product, Finset.card_univ, Fintype.card_fin] using
    sum_charges A (fun t => t.req.length) (T := T) hdis (fun _ _ => Finset.filter_subset ..) hw

private lemma count_positions {α : Type*} (P : α → Prop) [DecidablePred P] {n : ℕ} (f : Fin n → α) :
    ((List.ofFn f).filter (fun a => decide (P a))).length = ∑ i, if P (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
    by_cases h : P (f 0) <;> simp [h, ih, Nat.add_comm]

private def hit (t : Task) (x : ℕ) : Finset (Fin t.req.length) :=
  Finset.univ.filter fun i => (t.req.get i).src = x ∨ (t.req.get i).dst = x

private lemma card_hit (t : Task) (x : ℕ) : (hit t x).card = t.load x := by
  rw [hit, Finset.card_filter]
  simpa only [Task.load, List.ofFn_get] using
    (count_positions (fun a : Ask => a.src = x ∨ a.dst = x) t.req.get).symm

private lemma hit_portal {t : Task} (hc : Certified t U Q col) {x : ℕ} (i : hit t x) :
    Portal t U Q col (t.req.get i).color x := by
  obtain ⟨_,hsrc,hdst⟩ := hc.pins _ (t.req.get_mem i)
  rcases (Finset.mem_filter.mp i.property).2 with h | h
  · exact Eq.mp (congrArg (Portal t U Q col (t.req.get i).color) h) hsrc
  · exact Eq.mp (congrArg (Portal t U Q col (t.req.get i).color) h) hdst

/-- A hit at either end charges an incident edge at `x`. Both ends hitting `x`
need only one charge, and different hits in one task would have the same colour. -/
theorem load_bound (h : Compressible S U Q col M N)
    (hc : ∀ t ∈ D, Certified t U Q col) (hd : (D : Set Task).PairwiseDisjoint Task.base)
    (hs : ∀ t ∈ D, t.base ⊆ M) (x : ℕ) : (load D x : ℝ) ≤ pw N 844 := by
  classical
  by_cases hx : x ∈ U \ Q
  · let A (t : Task) := adjIn t.base x S
    have hdis : (D : Set Task).PairwiseDisjoint A := by
      intro t ht u hu hne; apply Finset.disjoint_left.mpr
      intro y h1 h2
      exact hne (hd.elim_finset ht hu _ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hw (t : Task) (ht : t ∈ D) : t.load x ≤ (A t).card := by
      have port (i : hit t x) := hit_portal (hc t ht) i
      have charge (i : hit t x) : ∃ z, z ∈ A t := by
        obtain ⟨z,hz⟩ := (port i).2.2
        exact ⟨z, Finset.mem_filter.mpr ⟨(h.onS _ _ (hs t ht hz)).2.1,hz⟩⟩
      choose z hz using charge
      rw [← card_hit]
      apply Finset.card_le_card_of_injective (f := fun i : hit t x => ⟨z i,hz i⟩)
      intro i j _; apply Subtype.ext; apply (hc t ht).colors
      exact (port i).2.1.symm.trans (port j).2.1
    have hle : load D x ≤ (adjIn M x S).card := sum_charges A (fun t => t.load x) hdis
      (fun t ht _ hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
        hs t ht (Finset.mem_filter.mp hy).2⟩) hw
    exact (Nat.cast_le.mpr hle).trans (h.cap x hx)
  · have hz : load D x = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      rw [← card_hit, Finset.card_eq_zero]; apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi; exact hx (hit_portal (hc t ht) ⟨i,hi⟩).1
    rw [hz, Nat.cast_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end EG.Quotient
