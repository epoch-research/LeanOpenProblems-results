import Submission.E571.SponsorCore

/-! Simultaneous group peeling for the sparse four-bond construction. A tag is
kept or erased *globally*, but needs enough neighbors in *each* labelled
group. States in different groups need not be physically disjoint. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical BigOperators
namespace Erdos571.Upper.FourBond

/-- Maximize a potential on tag subsets. The credit of a state is its deficit
below degree `L`. Erasing a tag earns one credit at **every** adjacent low
state. If that tag fails in one group, this already pays for more than the
`Q` debit of erasing it. Credits of the other groups cannot decrease. -/
theorem group_peel {I Y B : Type*} [Fintype I] (X : I → Finset Y) (W : Finset B)
    (R : I → Y → B → Prop) (L Q : ℕ)
    (rich : ∀ g b, b ∈ W → Q+L ≤ ((X g).filter (fun y => R g y b)).card)
    (mass : L * (∑ g, (X g).card) < Q * W.card) :
    ∃ T ⊆ W, T.Nonempty ∧ ∀ g b, b ∈ T →
      L ≤ ((X g).filter (fun y => R g y b ∧ L ≤ (T.filter (R g y)).card)).card := by
  classical
  let credit (T : Finset B) (g : I) (y : Y) := L - (T.filter (R g y)).card
  let cost (T : Finset B) (g : I) := ∑ y ∈ X g, credit T g y
  let pot (T : Finset B) := Q*T.card + ∑ g, cost T g
  obtain ⟨T,hT,hmax⟩ := exists_max_image W.powerset pot ⟨W,mem_powerset.mpr Subset.rfl⟩
  replace hT := mem_powerset.mp hT
  refine ⟨T,hT,?_,?_⟩
  · by_contra hn
    have h := hmax W (mem_powerset.mpr Subset.rfl)
    rw [not_nonempty_iff_eq_empty.mp hn] at h
    simp only [pot, cost, credit,filter_empty,card_empty,Nat.sub_zero,Nat.mul_zero,Nat.zero_add,
      sum_const,nsmul_eq_mul,Nat.cast_id] at h
    rw [← sum_mul, mul_comm (∑ g, (X g).card) L] at h
    omega
  · intro g b hb
    let T' := T.erase b
    have hm := hmax T' (mem_powerset.mpr ((erase_subset ..).trans hT))
    have hc : T'.card + 1 = T.card := card_erase_add_one hb
    let bad (y : Y) := R g y b ∧ (T.filter (R g y)).card < L
    have mono (j : I) (y : Y) : credit T j y ≤ credit T' j y :=
      Nat.sub_le_sub_left (card_le_card (filter_subset_filter _ (erase_subset ..))) _
    have gain (y : Y) (hy : bad y) : credit T g y + 1 ≤ credit T' g y := by
      have he : T'.filter (R g y) = (T.filter (R g y)).erase b := by ext; simp [T']; tauto
      have hc' := card_erase_add_one (mem_filter.mpr ⟨hb,hy.1⟩ : b ∈ T.filter (R g y))
      dsimp only [credit]; rw [he]; have := hy.2; omega
    have one : cost T g + ((X g).filter bad).card ≤ cost T' g := by
      simp only [cost,card_filter,← sum_add_distrib]
      apply sum_le_sum; intro y _; split_ifs with h
      · exact gain y h
      · simpa using mono g y
    have all : (∑ j, cost T j) + ((X g).filter bad).card ≤ ∑ j, cost T' j := by
      rw [← add_sum_erase _ (cost T) (mem_univ g),← add_sum_erase _ (cost T') (mem_univ g)]
      have h := sum_le_sum (s := univ.erase g) (fun j _ => sum_le_sum (s := X j) (fun y _ => mono j y))
      unfold cost at one ⊢; omega
    have hbnd : ((X g).filter bad).card ≤ Q := by
      dsimp only [pot] at hm
      have := congrArg (fun n : ℕ => Q*n) hc; simp only [Nat.mul_add,Nat.mul_one] at this
      omega
    have part : (((X g).filter (fun y => R g y b ∧ L ≤ (T.filter (R g y)).card)).card +
        ((X g).filter bad).card) = ((X g).filter (fun y => R g y b)).card := by
      let E := (X g).filter (fun y => R g y b)
      have he := card_filter_add_card_filter_not (s := E) (fun y => L ≤ (T.filter (R g y)).card)
      simpa only [E,filter_filter,not_le,bad] using he
    have := rich g b (hT hb); omega

end Erdos571.Upper.FourBond
