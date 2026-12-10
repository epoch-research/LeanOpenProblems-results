import Submission.BaseSupport

/-! # A full-rank polynomial evaluation block over any field

The generic part of f219 `RealFrameRank`, with `Interpolates` from its
`FrameSpecialize` import. Kept in a separate namespace so both modules can coexist. -/

noncomputable section
namespace Erdos1083.WallBasis

open MvPolynomial Module Finset BaseSupport Hilbert

/-- Surjectivity of evaluation on polynomials of degree at most `D`. -/
def Interpolates {F : Type*} [Field F] {ι σ : Type*} (x : ι → σ → F) (D : ℕ) : Prop :=
  ∀ f : ι → F, ∃ p : MvPolynomial σ F, p.totalDegree ≤ D ∧ ∀ i, eval (x i) p = f i

variable {K σ α : Type*} [Field K]

/-- Restriction rank on a tagged subcloud. Tags need not have distinct coordinates. -/
abbrev rankOn (z : α → σ → K) (V : Finset α) (D : ℕ) :=
  imageHilbert (cloud fun i : V => z i.val) D

private theorem rankOn_eq (z : α → σ → K) (V : Finset α) (D : ℕ) :
    rankOn z V D = finrank K (Submodule.span K ((fun i => row D (z i)) '' (V : Set α))) := by
  rw [rankOn, cloud_hilbert_eq_row_rank, Set.image_eq_range]
  rfl

/-- A subset of exactly the Hilbert rank gives a surjective polynomial evaluation block. -/
theorem exists_basis_block (z : α → σ → K) (V : Finset α) (D : ℕ) :
    ∃ W ⊆ V, W.card = rankOn z V D ∧ Interpolates (fun i : W => z i.val) D := by
  classical
  let r (i : α) := row D (z i)
  obtain ⟨S, hS, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K r) (Set.empty_subset (↑V : Set α))
  let W := (V.finite_toSet.subset hS).toFinset
  have hW : (↑W : Set α) = S := (V.finite_toSet.subset hS).coe_toFinset
  have hWV : W ⊆ V := by apply Finset.coe_subset.mp; rwa [hW]
  have hspan : Submodule.span K (r '' (↑V : Set α)) = Submodule.span K (r '' (W : Set α)) := by
    rw [hW]
    exact Submodule.span_eq_of_le _ hs (Submodule.span_mono (Set.image_mono hS))
  have hli : LinearIndepOn K r (↑W : Set α) := hW.symm ▸ hi
  have hr : finrank K (Submodule.span K (r '' (W : Set α))) = W.card := by
    rw [Set.image_eq_range, finrank_span_eq_card hli]
    change Fintype.card W = W.card
    simp
  refine ⟨W, hWV, ?_, ?_⟩
  · rw [rankOn_eq]
    change W.card = finrank K (Submodule.span K (r '' (V : Set α)))
    rw [hspan, hr]
  · let ev := cloud (fun i : W => z i.val)
    have hdim : imageHilbert ev D = W.card := (rankOn_eq z W D).trans hr
    have htop : filteredImage ev D = ⊤ := Submodule.eq_top_of_finrank_eq
      (hdim.trans (by simp))
    intro f
    have hf : f ∈ filteredImage ev D := htop.symm ▸ Submodule.mem_top
    obtain ⟨p, hp, he⟩ := hf
    exact ⟨p, (mem_restrictTotalDegree ..).mp hp, congrFun he⟩

end Erdos1083.WallBasis
