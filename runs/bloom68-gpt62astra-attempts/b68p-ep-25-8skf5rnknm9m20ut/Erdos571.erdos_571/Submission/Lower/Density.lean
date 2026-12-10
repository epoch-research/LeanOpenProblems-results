import Submission.Lower.RootedGraph

namespace BCResearch
open Function Finset SimpleGraph
noncomputable section

/-- Restrict both parts to prescribed sizes before choosing the densest level. -/
theorem restricted_density {V E : Type} [Field E] [Fintype E] {a b d l r : ℕ}
    (H : SimpleGraph V) (c : Fin a × Monomials (Fin b ⊕ Fin b) d → E)
    (hfree : ∀ w, H.Free (level c w)) (hl : l ≤ Fintype.card E ^ b) (hr : r ≤ Fintype.card E ^ b) :
    (l:ℝ) * r / (Fintype.card E : ℝ)^a ≤ (extremalNumber (l+r) H : ℝ) := by
  classical
  obtain ⟨L : Fin l ↪ (Fin b → E)⟩ := Function.Embedding.nonempty_of_card_le (α := Fin l) (β := Fin b → E) (by simpa using hl)
  obtain ⟨R : Fin r ↪ (Fin b → E)⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := Fin b → E) (by simpa using hr)
  let v : Fin l ⊕ Fin r → Tagged b E := Sum.elim (fun x ↦ (false, L x)) (fun y ↦ (true, R y))
  have vinj : Injective v := by
    rintro (x|x) (y|y) h <;> simp_all [v]
  let e (p : Fin l × Fin r) : (Fin b ⊕ Fin b) → E := Sum.elim (L p.1) (R p.2)
  let f (p : Fin l × Fin r) := color c (e p)
  let bound := (l:ℝ) * r / (Fintype.card E : ℝ)^a
  have hpos : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨w, hw⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (b := bound) f (by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_mul]; dsimp [bound]; field_simp; exact le_rfl)
  let G := (level c w).comap v
  have hg : H.Free G := fun ⟨F⟩ ↦ hfree w ⟨(SimpleGraph.Embedding.comap ⟨v,vinj⟩ _).toCopy.comp F⟩
  let pair (p : Fin l × Fin r) : Sym2 (Fin l ⊕ Fin r) := s(Sum.inl p.1, Sum.inr p.2)
  have pinj : Injective pair := by rintro ⟨x,y⟩ ⟨u,v'⟩ h; simpa [pair, Sym2.eq_iff] using h
  have hs : (univ.filter (fun p ↦ f p = w)).image pair ⊆ G.edgeFinset := by
    intro z hz
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hz
    change s(Sum.inl x, Sum.inr y) ∈ G.edgeFinset
    rw [mem_edgeFinset, mem_edgeSet]
    apply (fromEdgeSet_adj _).mpr
    refine ⟨⟨e (x,y), (mem_filter.mp hxy).2, rfl⟩, ?_⟩
    simp [v]
  have hc := card_le_card hs
  rw [card_image_of_injective _ pinj] at hc
  have h := hc.trans (card_edgeFinset_le_extremalNumber hg)
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  exact hw.trans (by exact_mod_cast h)

#print axioms restricted_density
end
end BCResearch
