import Submission.Proof66.Work66.GeometryGlue
/-! Apply profile invariance using the finite product code for the actual slots. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset
open scoped Topology
namespace E66.Layout
variable (L : Layout)

theorem smallProfiles_of_geometry (hc : L.CapsOK) (hbot : Monotone L.bot)
    (hwide : ∀ᶠ j in atTop, 4 ≤ j - L.bot j)
    (hdiv : ∀ᶠ j in atTop, ∀i≤j+20, L.J i ∣ L.D j)
    (htag : ∀ᶠ j in atTop, ∀ i∈nearIdx j, L.J i ∣ L.J j)
    (hroot : ∀ᶠ j in atTop, ∀i∈L.farIdx j, Cells.upperRootBound L i j)
    (hsmall : ∀ δ > (0:ℝ), ∀ᶠ j in atTop, ∀ i∈nearIdx j,
      (((2*L.N (j+1)/L.M i + 1) * L.D j * ∏ s ∈ L.active i ∩ L.active j,
        (L.slot s).S^2 * (2*(1+4*(L.slot s).C^2)^2)^(4*L.J j) : ℕ) : ℝ) ≤ Real.exp (δ*L.t j)) :
    L.SmallProfiles := by
  classical
  have hp : ∀ᶠ j in atTop, L.J j ∣ L.D j := hdiv.mono (fun j h => h j (by omega))
  let mx := fun j => 2 * L.N (j+1)
  have hn (j) (n : L.targets j) : n.val ≤ mx j := (mem_Ico.mp n.property).2.le
  refine L.smallProfiles_of_code ?_ (fun i j => ProfileCode.S L i j (mx j))
    (fun i j n => ProfileCode.code L i j _ _ (hn j n)) ?_ ?_
  · filter_upwards [L.overlap_near hwide, eventually_near_indices hp,hp,htag,hc.regular] with j hoj hpi hp' ht hu i hi
    have h := (mem_nearIdx.mp hi).1
    exact ⟨h,hbot h,hoj _ hi,hpi _ hi,hp',ht _ hi,hu _ hi⟩
  · filter_upwards [hdiv,hroot] with j hj hr i hi n n' eq
    have h := (mem_nearIdx.mp hi).1
    exact ProfileCode.code_eq_imp_sameProf (hn _ _) (hn _ _) (hj _ (by omega))
      (hr i (L.nearIdx_sub_farIdx j hi)) eq
  · intro δ hδ
    filter_upwards [hsmall δ hδ] with j hj i hi
    rw [ProfileCode.card]
    exact hj _ hi
end E66.Layout
