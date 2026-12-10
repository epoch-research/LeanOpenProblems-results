import Submission.NonFano.NFFrameFibers

/-! Union bound over the four successive tests. The failure of a later test
is charged only on a domain where the reconstructions used in its fiber
bound are valid. -/
namespace NonFano.Geo.FrameCount
open Finset SimpleGraph
open scoped Classical
variable {V α ι : Type*}

private lemma stage [Fintype α] [Fintype ι] (p q : α → Prop) (f : ι → α → Prop) {B : ℕ}
    (hb : ∀ i, count (f i) ≤ B) (hs : ∀ x, p x → q x ∨ ∃ i, f i x) :
    count p ≤ count q + Fintype.card ι * B :=
  (count_cases hs).trans (Nat.add_le_add_left (count_ex f hb) _)

lemma clean_count [Fintype V] {G : SimpleGraph V} {D : ℕ} (deg : ∀ x, G.degree x ≤ D) :
    (Fintype.card V)^4 ≤ count (Clean G) + 73 * unitCost G D := by
  classical
  obtain ⟨L⟩ := listing_exists deg
  have h₀ := stage (fun _ : Base V => True) (BaseOK G)
    (fun (k : Fin 4 × Fin 4) q => k.1 ≠ k.2 ∧ ¬ Safe G (q k.1) (q k.2))
    (fun k => base_fiber deg k.1 k.2) (by
      intro q _; by_cases h : BaseOK G q
      · exact Or.inl h
      · simp only [BaseOK, not_forall] at h
        obtain ⟨a,b,hne,h⟩ := h; exact Or.inr ⟨(a,b),hne,h⟩)
  have h₁ := stage (BaseOK G) (fun q => BaseOK G q ∧ SideOK G q)
    (fun (k : Fin 6 × Fin 6) q => BaseOK G q ∧ k.1 ≠ k.2 ∧ ¬ Safe G (side G q k.1) (side G q k.2))
    (fun k => side_fiber deg L k.1 k.2) (by
      intro q hb; by_cases h : SideOK G q
      · exact Or.inl ⟨hb,h⟩
      · simp only [SideOK, not_forall] at h
        obtain ⟨a,b,hne,h⟩ := h; exact Or.inr ⟨(a,b),hb,hne,h⟩)
  have h₂ := stage (fun q => BaseOK G q ∧ SideOK G q) (fun q => BaseOK G q ∧ SideOK G q ∧ MixOK G q)
    (fun (k : Fin 4 × Fin 3) q => BaseOK G q ∧ SideOK G q ∧ ¬ Safe G (q k.1) (diag G q k.2))
    (fun k => mix_fiber deg L k.1 k.2) (by
      rintro q ⟨hb,hs⟩; by_cases h : MixOK G q
      · exact Or.inl ⟨hb,hs,h⟩
      · simp only [MixOK, not_forall] at h
        obtain ⟨a,b,h⟩ := h; exact Or.inr ⟨(a,b),hb,hs,h⟩)
  have h₃ := stage (fun q => BaseOK G q ∧ SideOK G q ∧ MixOK G q) (Clean G)
    (fun (k : Fin 3 × Fin 3) q => BaseOK G q ∧ SideOK G q ∧ k.1 ≠ k.2 ∧ ¬ Safe G (diag G q k.1) (diag G q k.2))
    (fun k => diag_fiber deg L k.1 k.2) (by
      rintro q ⟨hb,hs,hm⟩; by_cases h : DiagOK G q
      · exact Or.inl ⟨hb,hs,hm,h⟩
      · simp only [DiagOK, not_forall] at h
        obtain ⟨a,b,hne,h⟩ := h; exact Or.inr ⟨(a,b),hb,hs,hne,h⟩)
  simp only [Fintype.card_prod, Fintype.card_fin] at h₀ h₁ h₂ h₃
  have hsize : count (fun _ : Base V => True) = (Fintype.card V)^4 := by simp [count,Base]
  rw [hsize] at h₀
  omega

end NonFano.Geo.FrameCount
