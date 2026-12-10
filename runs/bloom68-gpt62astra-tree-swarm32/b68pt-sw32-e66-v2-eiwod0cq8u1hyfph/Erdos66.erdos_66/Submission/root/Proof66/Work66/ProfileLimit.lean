import Submission.Proof66.Work66.ProfileEq
import Submission.Proof66.Work66.Limit
/-! Transferring a finite code for pairs of true target digits to the concentration criterion. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Filter
open scoped Topology
namespace E66.Layout
variable (L : Layout)
/-- Structural requirements for the profile transport at a given pair of stages. -/
structure Transportable (i j : ℕ) : Prop where
  order : i≤j
  bottom : L.bot i ≤ L.bot j
  overlap : L.bot j ≤ i
  pin_left : L.J i ∣ L.D i
  pin_right : L.J j ∣ L.D j
  tags : L.J i ∣ L.J j
  unique : ∀ n h g u v, L.pairKernel i j (L.goodPairs i j n) h g u v ≤ 1

theorem smallProfiles_of_code
    (ht : ∀ᶠ j in atTop, ∀ i∈nearIdx j,L.Transportable i j)
    (S : ℕ → ℕ → Type) [∀ i j,Fintype (S i j)]
    (code : (i j:ℕ) → L.targets j → S i j)
    (hcode : ∀ᶠ j in atTop, ∀ i ∈ nearIdx j,∀ n n' : L.targets j, code i j n = code i j n' → L.SameProf i j n n')
    (hsmall : ∀ δ > (0:ℝ), ∀ᶠ j in atTop, ∀ i∈nearIdx j,(Fintype.card (S i j):ℝ) ≤ Real.exp (δ*L.t j)) :
    L.SmallProfiles := by
  intro δ hδ
  filter_upwards [ht,hcode,hsmall δ hδ] with j hT hc hs i hi
  let E := Fintype.equivFin (S i j)
  refine ⟨_,fun n => E (code i j n), hs i hi, ?_⟩
  intro n n' he ω
  obtain ⟨hij,hb,ho,hJi,hJj,hJ,hu⟩ := hT _ hi
  unfold goodObs
  exact_mod_cast L.chosen_eq_of_sameProf hij hb ho hJi hJj hJ (hc i hi n n' (E.injective he)) ω hu
end E66.Layout
