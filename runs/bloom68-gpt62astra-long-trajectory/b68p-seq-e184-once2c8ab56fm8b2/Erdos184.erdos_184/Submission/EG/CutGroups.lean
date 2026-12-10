import Submission.EG.Groups

/-! A maximum cut supplies a disjoint reservoir for the common-neighbor groups. -/

namespace EG
namespace CutGroups

open scoped BigOperators

/-- For disjoint sides, this counts each crossing edge once. -/
private def crossing (E : Edges) (A B : Finset ℕ) : ℕ :=
  ∑ x ∈ A, (nbr B E x).card

private theorem crossing_comm (E : Edges) (A B : Finset ℕ) :
    crossing E A B = crossing E B A := by
  calc
    _ = ∑ y ∈ B, (A.filter fun x => edge x y ∈ E).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := A) (t := B) (fun x y => edge x y ∈ E)
    _ = _ := Finset.sum_congr rfl fun y _ =>
      congrArg Finset.card (Finset.filter_congr fun x _ => by rw [edge_comm x y])

/-- Moving `x` across a maximum cut loses its opposite-side neighbors and gains
its same-side neighbors. Thus at least half of its neighbors are across the cut. -/
private theorem max_cut_degree {W A : Finset ℕ} {E : Edges} (hE : On W E) (hA : A ⊆ W)
    (hmax : ∀ T ⊆ W, crossing E T (W \ T) ≤ crossing E A (W \ A)) {x : ℕ} (hx : x ∈ A) :
    (nbr W E x).card ≤ 2 * (nbr (W \ A) E x).card := by
  have hxB : x ∉ W \ A := fun h => (Finset.mem_sdiff.mp h).2 hx
  have hself : edge x x ∉ E := by
    intro he
    simpa [edge] using (hE _ he).2.2
  have herase : nbr (A.erase x) E x = nbr A E x := by
    unfold nbr
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    exact fun h => hself (Finset.mem_filter.mp h).2
  have hmove : crossing E (A.erase x) (W \ A.erase x) =
      (nbr (A.erase x) E x).card + crossing E (A.erase x) (W \ A) := by
    rw [Finset.sdiff_erase (hA hx), crossing_comm E (A.erase x) (insert x (W \ A)),
      crossing_comm E (A.erase x) (W \ A)]
    exact Finset.sum_insert hxB
  have hstay : (nbr (W \ A) E x).card + crossing E (A.erase x) (W \ A) =
      crossing E A (W \ A) := Finset.add_sum_erase A (fun y => (nbr (W \ A) E y).card) hx
  have hcmp := hmax (A.erase x) ((Finset.erase_subset x A).trans hA)
  rw [hmove, ← hstay, herase] at hcmp
  have htotal : (nbr W E x).card ≤ (nbr A E x).card + (nbr (W \ A) E x).card := calc
    _ = (nbr (A ∪ (W \ A)) E x).card := by rw [Finset.union_sdiff_of_subset hA]
    _ ≤ _ := by rw [nbr, Finset.filter_union]; exact Finset.card_union_le ..
  omega

/-- Orient a maximum cut so that its first side contains at least half of `X`. -/
private theorem large_side {W X : Finset ℕ} {E : Edges} (hE : On W E) (hx : X ⊆ W) :
    ∃ A ⊆ W, X.card ≤ 2 * (X ∩ A).card ∧
      ∀ x ∈ A, (nbr W E x).card ≤ 2 * (nbr (W \ A) E x).card := by
  obtain ⟨A, hA, hmax⟩ := W.powerset.exists_max_image
    (fun T => crossing E T (W \ T)) W.powerset_nonempty
  have hAW := Finset.mem_powerset.mp hA
  have hbest (T : Finset ℕ) (hT : T ⊆ W) :
      crossing E T (W \ T) ≤ crossing E A (W \ A) := hmax T (Finset.mem_powerset.mpr hT)
  by_cases hhalf : X.card ≤ 2 * (X ∩ A).card
  · exact ⟨A, hAW, hhalf, fun _ hxA => max_cut_degree hE hAW hbest hxA⟩
  · refine ⟨W \ A, Finset.sdiff_subset, ?_, ?_⟩
    · rw [← Finset.inter_sdiff_assoc, Finset.inter_eq_left.mpr hx]
      have := Finset.card_inter_add_card_sdiff X A
      omega
    · intro x hxB
      refine max_cut_degree hE Finset.sdiff_subset ?_ hxB
      intro T hT
      rw [Finset.sdiff_sdiff_eq_self hAW, crossing_comm E (W \ A) A]
      exact hbest T hT

private theorem thick_degree {q : ℕ} {W X : Finset ℕ} {E : Edges} (ht : q ^ 10000 ≤ W.card)
    (hd : Thick W X E) {x : ℕ} (hx : x ∈ X) : q ^ 9999 ≤ (nbr W E x).card := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
  calc
    (q ^ 9999) ^ 10000 = (q ^ 10000) ^ 9999 := pow_right_comm q 9999 10000
    _ ≤ W.card ^ 9999 := pow_le_pow_left' ht _
    _ ≤ (nbr W E x).card ^ 10000 := hd x hx

end CutGroups

open CutGroups in
/-- At least half of the targets can be grouped using only neighbors on the other
side of a cut. Distinct members of a group have many common neighbors there. -/
theorem cut_groups {q : ℕ} (hq : 2 ^ 10000 ≤ q) {W X : Finset ℕ} {E : Edges}
    (ht₁ : q ^ 10000 ≤ W.card) (ht₂ : W.card ≤ q ^ 10001) (hE : On W E) (hx : X ⊆ W)
    (hd : Thick W X E) :
    ∃ (S U : Finset ℕ) (f : ℕ → ℕ), S ⊆ X ∧ U ⊆ W ∧ Disjoint S U ∧ X.card ≤ 2 * S.card ∧
      (∀ x ∈ S, f x < q ^ 100) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
        q ^ 8000 ≤ ((nbr U E x) ∩ (nbr U E y)).card := by
  obtain ⟨A, hA, hhalf, hcross⟩ := large_side hE hx
  have hq₂ : 2 ≤ q := (le_self_pow₀ (by decide : 1 ≤ (2 : ℕ))
    (by decide : (10000 : ℕ) ≠ 0)).trans hq
  have htwice : 2 * q ^ 9998 ≤ q ^ 9999 := by
    rw [show (9999 : ℕ) = 9998 + 1 from rfl, pow_succ' q 9998]
    exact Nat.mul_le_mul_right _ hq₂
  have hdeg (x : ℕ) (h : x ∈ X ∩ A) : q ^ 9998 ≤ (nbr (W \ A) E x).card := by
    obtain ⟨hxX, hxA⟩ := Finset.mem_inter.mp h
    exact Nat.le_of_mul_le_mul_left (htwice.trans ((thick_degree ht₁ hd hxX).trans (hcross x hxA)))
      (by decide : 0 < 2)
  obtain ⟨f, hf⟩ := common_groups hq ht₁ ht₂ (Finset.inter_subset_right.trans hA)
    Finset.sdiff_subset hdeg
  exact ⟨X ∩ A, W \ A, f, Finset.inter_subset_left, Finset.sdiff_subset,
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right, hhalf, hf⟩

end EG
