import Submission.RealFrame
import Submission.BaseSupport

/-!
# From generic filtered ranks to real translated-frame selectors
-/

noncomputable section

open MvPolynomial Matrix Module Finset
open scoped Matrix
namespace Erdos1083.RealFrame

open FrameSpecialize CayleyCenter BaseSupport Hilbert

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

variable {d : ℕ} {F : Type} [Field F] [Algebra ℝ F]

/-- Hereditary rank lower bounds at a regular extension-field Cayley frame
supply exact real delta tests on a proportion `1/k` of *every* subfamily at
ONE actual special-orthogonal real frame. The subset degree does not increase. -/
theorem exists_large_blocks [DecidableEq α] (x y : α → Fin d → ℝ) (S : Finset α) (k D : ℕ)
    (u : Edge d → F) (hu : (1+skew u).det ≠ 0)
    (h : ∀ V ⊆ S, V.card ≤ k * rankOn
      (fun i => visible (algebraMap ℝ F) (cayley u) (x i) (y i)) V D) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ, Uᵀ * U = 1 ∧ U.det = 1 ∧
    ∀ V ⊆ S, ∃ W ⊆ V, V.card ≤ k * W.card ∧
      ∃ p : W → MvPolynomial (Fin d) ℝ, (∀ i, (p i).totalDegree ≤ D) ∧
        ∀ i j : W, eval (y i - U *ᵥ x i) (p j) = if i.val = j.val then 1 else 0 := by
  classical
  let z i := visible (algebraMap ℝ F) (cayley u) (x i) (y i)
  choose B hB hcard hB' using (fun V : Finset α => exists_basis_block z V D)
  obtain ⟨U, hU, hd, hs⟩ := specialize (G := S.powerset) (I := fun V => ↥(B V))
    (fun _ i => x i) (fun _ i => y i) (fun _ => D) u hu (fun V _ => hB' V)
  refine ⟨U, hU, hd, fun V hV => ⟨B V, hB V, hcard V ▸ h V hV, ?_⟩⟩
  choose p hp he using (interpolates_iff_deltas _ _).mp (hs V (mem_powerset.mpr hV))
  exact ⟨p, hp, fun i j => by simpa only [Subtype.ext_iff] using he j i⟩

end Erdos1083.RealFrame
