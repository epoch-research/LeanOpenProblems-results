import Submission.Upper.Regularization.Counting

/-! Finite maximization of the normalized induced edge density. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Regularization
open Finset Function SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Choose a genuine induced vertex set maximizing `mass/|S|^r`. Its normalized
density is at least that of the original host, and all its induced subsets
satisfy the exact maximality inequality. -/
theorem maximal_density (r : ℝ) (hE : 0 < mass G univ) :
    ∃ U : Finset V, U.Nonempty ∧ 0 < mass G U ∧
      (mass G univ : ℝ)/(Fintype.card V : ℝ)^r ≤
        (mass G U : ℝ)/(U.card : ℝ)^r ∧
      ∀ S ⊆ U, (mass G S : ℝ) ≤
        (mass G U : ℝ)*((S.card : ℝ)/(U.card : ℝ))^r := by
  let density (S : Finset V) : ℝ := (mass G S : ℝ)/(S.card : ℝ)^r
  obtain ⟨U, hU, hmax⟩ := (univ : Finset V).powerset.exists_max_image density (by simp)
  have hn : 0 < Fintype.card V := by
    by_contra hh
    have hz : (univ : Finset V) = ∅ := card_eq_zero.mp (by simp; omega)
    simp only [hz, mass_empty] at hE
    omega
  have hnR : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hD : 0 < density univ := by
    dsimp [density]
    apply div_pos _ (Real.rpow_pos_of_pos hnR r)
    exact_mod_cast hE
  have hwhole : density univ ≤ density U := hmax univ (by simp)
  have hUmass : 0 < mass G U := by
    by_contra hh
    have hz : mass G U = 0 := by omega
    have hpos := hD.trans_le hwhole
    simp [density, hz] at hpos
  have hUne : U.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    simp [he] at hUmass
  have hp : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hUne
  refine ⟨U, hUne, hUmass, by simpa only [density, card_univ] using hwhole, ?_⟩
  intro S hSU
  have hh := hmax S (mem_powerset.mpr (subset_univ S))
  by_cases hs : S.card = 0
  · have he : S = ∅ := card_eq_zero.mp hs
    simp only [he, mass_empty, Nat.cast_zero]
    positivity
  have hspos : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  dsimp [density] at hh
  have hbound := (div_le_iff₀ (Real.rpow_pos_of_pos hspos r)).mp hh
  rw [Real.div_rpow (by positivity) hp.le]
  convert hbound using 1 <;> first | rfl | ring

end Erdos571.Upper.Regularization
