import Submission.Block

/-! Recover a subset from its cardinality and its cyclic-coordinate sums. -/
namespace DSS.Transfer

private def atom {I : Type} [DecidableEq I] (i : I) : Word I := Pi.single i 1

private theorem incidence_apply {I : Type} [DecidableEq I] (s : Finset I) (j : I) :
    (s.sum atom) j = if j ∈ s then 1 else 0 := by
  simp [atom, Finset.sum_apply, Pi.single_apply]

/-- The two incidence words differ by a short word. Equal cardinalities give
height zero, and equal images in the quotient put the difference in `K`. -/
private theorem subset_recovery {I : Type} [Fintype I] [DecidableEq I]
    (K : AddSubgroup (Word I)) (hb : Balanced K) (s t : Finset I) (hc : s.card = t.card)
    (hg : (QuotientAddGroup.mk' K) (s.sum atom) = (QuotientAddGroup.mk' K) (t.sum atom)) :
    s = t := by
  have hK : s.sum atom - t.sum atom ∈ K := QuotientAddGroup.eq_iff_sub_mem.mp hg
  have hs : Short (s.sum atom - t.sum atom) := by
    intro i
    simp only [Pi.sub_apply, incidence_apply]
    by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp [his, hit]
  have hh : height (s.sum atom - t.sum atom) = 0 := by
    simp only [height, Pi.sub_apply, incidence_apply, Finset.sum_sub_distrib]
    simp [hc]
  have hz := sub_eq_zero.mp (hb _ hK hs hh)
  ext i
  have hi := congrFun hz i
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;>
    simp_all only [incidence_apply, if_true, if_false, one_ne_zero, zero_ne_one]

/-- Standard basis labels modulo a balanced lattice, written in finite cyclic
coordinates. Their modulus product is the exact lattice index. -/
theorem cyclic_seed {I : Type} [Fintype I] (K : AddSubgroup (Word I))
    (hf : K.index ≠ 0) (hb : Balanced K) :
    ∃ (r : ℕ) (q : Fin r → ℕ) (g : (j : Fin r) → I → ZMod (q j)),
      (∀ j, 0 < q j) ∧ (∏ j, q j) = K.index ∧
      ∀ s t : Finset I, s.card = t.card → (∀ j, s.sum (g j) = t.sum (g j)) → s = t := by
  classical
  let : Fintype (Word I ⧸ K) := AddSubgroup.fintypeOfIndexNeZero hf
  obtain ⟨J, instJ, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (Word I ⧸ K)
  let E := e.trans (DirectSum.addEquivProd (fun a : J => ZMod (n a)))
  let u := (Fintype.equivFin J).symm
  let label (i : I) := (QuotientAddGroup.mk' K) (atom i)
  refine ⟨Fintype.card J, fun j => n (u j), fun j i => E (label i) (u j),
    fun j => (hn _).trans' Nat.zero_lt_one, ?_, ?_⟩
  · have (a : J) : NeZero (n a) := ⟨(Nat.zero_lt_one.trans (hn a)).ne'⟩
    rw [u.prod_comp, AddSubgroup.index_eq_card, Nat.card_eq_fintype_card,
      Fintype.card_congr E.toEquiv, Fintype.card_pi]
    simp only [ZMod.card]
  · intro s t hc h
    apply subset_recovery K hb s t hc
    apply E.injective
    funext a
    obtain ⟨j, rfl⟩ := u.surjective a
    simpa only [map_sum, Finset.sum_apply, label] using h j

end DSS.Transfer
