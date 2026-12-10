import Submission.E571LowerFree

/-! Dense power-free hosts on orders coming from all large extensions of the binary field. -/
namespace E571Lower
open SimpleGraph

private theorem exists_weight_parameter (F : Type) [Field F] [Fintype F] {L : ℕ}
    (hL : L < Fintype.card F) : ∃ ζ : F, Function.Injective (fun i : Fin L => ζ ^ (i : ℕ)) := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units] at hg
  refine ⟨g,fun {i j} hij => Fin.ext <| pow_injOn_Iio_orderOf (x := g) ?_ ?_ (Units.ext hij)⟩
  · change i.val < orderOf g
    have := i.isLt
    omega
  · change j.val < orderOf g
    have := j.isLt
    omega

open scoped Classical in
theorem power_field_orders {R U : Type} [Fintype R] [Fintype U] [Nonempty U]
    (T : SimpleGraph (R ⊕ U)) (hroot : ∀ r s : R, ¬T.Adj (.inl r) (.inl s))
    (hab : Fintype.card U ≤ T.edgeFinset.card) : ∃ p N : ℕ,
      ∀ l : ℕ, l ≠ 0 → N < 2^l → (2^l)^(2*T.edgeFinset.card - Fintype.card U) ≤
        extremalNumber (2*(2^l)^T.edgeFinset.card) (purePower T p) := by
  classical
  let a := Fintype.card U
  let b := T.edgeFinset.card
  -- Besides the root coordinates there are two extra scalar chart parameters:
  -- the weight generator and the inverse of the separating block determinant.
  let h := Fintype.card R * b + 3
  let m := h*b
  let u₀ : U := Classical.choice inferInstance
  let d (i : Fin h) : Slots R U h := .inr (i,u₀)
  let e : Fin (b-a) ⊕ Fin a ≃ Fin b := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hab))
  have hdim : Fintype.card (Slots R U h)*b + 2 < h + m*Fintype.card (Fin a) := by
    simp only [Slots, Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp only [a,m,h]
    ring_nf
    omega
  obtain ⟨N,M,hM⟩ := finite_configuration_bound (K := ZMod 2) hdim e d
  refine ⟨2*M+1,max N (WeightCount m),?_⟩
  intro l hl hlN
  let F := GaloisField 2 l
  let _ : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2^l := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 l hl)
  rw [← hF] at hlN
  obtain ⟨c,hc⟩ := hM F ((le_max_left ..).trans_lt hlN)
  obtain ⟨ζ,hζ⟩ := exists_weight_parameter F ((le_max_right ..).trans_lt hlN)
  have hf := free_of_configuration_bound T hroot e u₀ ζ c (hc ζ hζ)
  have he := card_edgeFinset_le_extremalNumber hf
  rw [algebraic_host_edges (a := a) (b := b) hab,algebraic_host_vertices hab,hF] at he
  exact he

end E571Lower
