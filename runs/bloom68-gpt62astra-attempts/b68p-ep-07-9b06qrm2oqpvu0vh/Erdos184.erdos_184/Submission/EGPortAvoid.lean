import Submission.EGBase

/-! # Finite avoidance by counting

A local-lemma argument, entirely in cardinalities. The disjoint-variable count
below will be used for Boolean orientations; the conditional-count lemma itself
does not depend on how the events were constructed.
-/

namespace EG.Port

open Finset

variable {A H : Type*}

/-- Outcomes avoiding every event indexed by `S`. -/
def safe [DecidableEq A] (Ω : Finset A) (E : H → Finset A) (S : Finset H) : Finset A :=
  Ω.filter fun z ↦ ∀ i ∈ S, z ∉ E i

private theorem safe_anti [DecidableEq A] (Ω : Finset A) (E : H → Finset A) {T S : Finset H} (h : T ⊆ S) :
    safe Ω E S ⊆ safe Ω E T := by
  intro z hz
  obtain ⟨hz, he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, fun i hi ↦ he i (h hi)⟩

/-- Symmetric finite local lemma with a union bound for the nearby events.
`N i` may include `i`. Remote conditioning must leave the bad fraction at
most `1/(4*D)`. There is no restriction on the total number of events. -/
theorem avoid [DecidableEq A] [DecidableEq H] (Ω : Finset A) (J : Finset H)
    (E : H → Finset A) (N : H → Finset H) (D : ℕ) (hD : 0 < D) (hΩ : Ω.Nonempty)
    (hN : ∀ i ∈ J, (N i).card ≤ D)
    (hremote : ∀ i ∈ J, ∀ T ⊆ J, Disjoint T (N i) →
      4 * D * (safe Ω E T ∩ E i).card ≤ (safe Ω E T).card) :
    (safe Ω E J).Nonempty := by
  classical
  have cond (S : Finset H) : S ⊆ J → ∀ i ∈ J,
      2 * D * (safe Ω E S ∩ E i).card ≤ (safe Ω E S).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hS i hi
      let T := S \ N i
      let U := S ∩ N i
      have hTS : T ⊆ S := sdiff_subset
      have hdis : Disjoint T (N i) := sdiff_disjoint
      have hr := hremote i hi T (hTS.trans hS) hdis
      by_cases hEq : T = S
      · rw [hEq] at hr
        exact le_trans (Nat.mul_le_mul_right _ (by omega)) hr
      have hlt : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hEq⟩
      let L := safe Ω E T \ safe Ω E S
      have hcover : L ⊆ U.biUnion (fun j ↦ safe Ω E T ∩ E j) := by
        intro z hz
        obtain ⟨hzt, hzs⟩ := mem_sdiff.mp hz
        have hzΩ := (mem_filter.mp hzt).1
        have hbad : ¬ ∀ j ∈ S, z ∉ E j := fun h ↦ hzs (mem_filter.mpr ⟨hzΩ, h⟩)
        push Not at hbad
        obtain ⟨j, hj, hzj⟩ := hbad
        have hjn : j ∈ N i := by
          by_contra hh
          exact (mem_filter.mp hzt).2 j (mem_sdiff.mpr ⟨hj, hh⟩) hzj
        exact mem_biUnion.mpr ⟨j, mem_inter.mpr ⟨hj, hjn⟩, mem_inter.mpr ⟨hzt, hzj⟩⟩
      have hLoss : 2 * D * L.card ≤ D * (safe Ω E T).card := calc
        _ ≤ 2 * D * (∑ j ∈ U, (safe Ω E T ∩ E j).card) :=
          Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)
        _ = ∑ j ∈ U, 2 * D * (safe Ω E T ∩ E j).card := mul_sum ..
        _ ≤ ∑ _j ∈ U, (safe Ω E T).card := sum_le_sum fun j hj ↦
          ih T hlt (hTS.trans hS) j (hS (mem_inter.mp hj).1)
        _ = U.card * (safe Ω E T).card := by simp
        _ ≤ D * (safe Ω E T).card := Nat.mul_le_mul_right _
          ((card_le_card (inter_subset_right (s₁ := S) (s₂ := N i))).trans (hN i hi))
      have hsmall : 2 * L.card ≤ (safe Ω E T).card :=
        Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hLoss) hD
      have hanti := safe_anti Ω E hTS
      have hsplit : L.card + (safe Ω E S).card = (safe Ω E T).card :=
        card_sdiff_add_card_eq_card hanti
      have hsub : (safe Ω E S ∩ E i).card ≤ (safe Ω E T ∩ E i).card :=
        card_le_card (inter_subset_inter_right hanti)
      have hfour := (Nat.mul_le_mul_left (4*D) hsub).trans hr
      rw [show 4*D = 2*(2*D) by omega, Nat.mul_assoc] at hfour
      omega
  have pos (S : Finset H) (hS : S ⊆ J) : (safe Ω E S).Nonempty := by
    induction S using Finset.induction_on with
    | empty => simpa [safe] using hΩ
    | insert i S hi ih =>
      have hSj : S ⊆ J := (subset_insert ..).trans hS
      have hiJ := hS (mem_insert_self i S)
      have hp := card_pos.mpr (ih hSj)
      have hc := cond S hSj i hiJ
      by_contra! he
      have hh : safe Ω E S ⊆ E i := by
        intro z hz
        by_contra hzi
        have hz' : z ∈ safe Ω E (insert i S) := mem_filter.mpr ⟨(mem_filter.mp hz).1, by
          intro j hj; rcases mem_insert.mp hj with rfl | hj
          · exact hzi
          · exact (mem_filter.mp hz).2 j hj⟩
        simp [he] at hz'
      rw [inter_eq_left.mpr hh] at hc
      have := Nat.mul_le_mul_right (safe Ω E S).card (show 2 ≤ 2*D by omega)
      omega
  exact pos J Subset.rfl

end EG.Port
