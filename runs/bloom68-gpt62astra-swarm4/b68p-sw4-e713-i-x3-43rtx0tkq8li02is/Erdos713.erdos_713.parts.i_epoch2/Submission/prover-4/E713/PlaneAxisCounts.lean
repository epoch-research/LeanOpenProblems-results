import Submission.E713.PlaneDefs

/-! Deterministic cell and diagonal bounds, valid before selecting typical axes. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace E713.Pencil
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On an incident pencil exactly the line itself has been removed. -/
theorem card_pencil_add_one {i l : V} (hi : G.Adj l i) :
    Fintype.card (pencil G i l) + 1 = G.degree i := by
  have hc : Fintype.card (pencil G i l) = ((G.neighborFinset i).erase l).card := by
    let e : pencil G i l ≃ ↥((G.neighborFinset i).erase l) :=
      Equiv.subtypeEquivRight (fun x => by simp [and_comm])
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  rw [hc, card_erase_add_one ((G.mem_neighborFinset i l).mpr hi.symm), G.card_neighborFinset_eq_degree]

namespace PlaneAxisDetail
private def miss (G : SimpleGraph V) (x : V) := univ.filter (fun y => join G x y = none)

/-- Every point off the line neighborhood joined to both directions gives an
occupied cell. Distinct points have distinct cells (the occupant is a function). -/
theorem holeCells_bound (A : Axis G) (hG : Linear G) :
    A.holeCells + Fintype.card V ≤ Fintype.card A.Row * Fintype.card A.Col +
      G.degree A.l + holes G A.h + holes G A.v := by
  let E := G.neighborFinset A.l ∪ miss G A.h ∪ miss G A.v
  let Z := (univ : Finset (A.Row × A.Col)).filter (fun z => A.cell z.1 z.2 = none)
  have hcE : E.card ≤ G.degree A.l + holes G A.h + holes G A.v := by
    have h₁ := card_union_le (G.neighborFinset A.l) (miss G A.h)
    have h₂ := card_union_le (G.neighborFinset A.l ∪ miss G A.h) (miss G A.v)
    change E.card ≤ (G.neighborFinset A.l).card + (miss G A.h).card + (miss G A.v).card
    dsimp only [E]; omega
  have ex (x : ↥(Eᶜ)) : ∃ z : ↥(Zᶜ), A.cell z.val.1 z.val.2 = some x.val := by
    have hx := mem_compl.mp x.property
    simp only [E, miss, mem_union, mem_filter, mem_univ, true_and, not_or, G.mem_neighborFinset] at hx
    obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp hx.1.2
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hx.2
    have ar := join_adj hr
    have ac := join_adj hc
    let R : A.Row := ⟨r,ar.1,fun he => hx.1.1 (he ▸ ar.2.symm)⟩
    let C : A.Col := ⟨c,ac.1,fun he => hx.1.1 (he ▸ ac.2.symm)⟩
    have hrc : r ≠ c := by
      intro he
      have hvc : G.Adj A.v r := he ▸ ac.1
      exact R.property.2 (hG A.hv ar.1 hvc A.lh.symm A.lv.symm)
    have hp : A.cell R C = some x.val := join_eq hG hrc ar.2.symm ac.2.symm
    exact ⟨⟨(R,C),mem_compl.mpr fun hz => by simpa [hp] using (mem_filter.mp hz).2⟩,hp⟩
  choose f hf using ex
  have hle : Eᶜ.card ≤ Zᶜ.card := by
    apply card_le_card_of_injective (f := f)
    intro x y hxy
    exact Subtype.ext (Option.some.inj ((hf x).symm.trans (by rw [hxy]; exact hf y)))
  have h₁ := card_add_card_compl E
  have h₂ := card_add_card_compl Z
  rw [Fintype.card_prod] at h₂
  change Z.card + _ ≤ _
  omega

omit [DecidableRel G.Adj] in
private theorem card_missing_pairs :
    ((univ : Finset (V × V)).filter (fun z => join G z.1 z.2 = none)).card = totalHoles G := by
  simp only [card_filter, Fintype.sum_prod_type, totalHoles, holes]

/-- Cover the failing diagonals either by absent joins or by the squares of
neighborhoods of exceptional joining labels. The cover includes repeated pairs. -/
theorem badD_bound (A : Axis G) (I : Finset V) (D : ℕ) (hD : ∀ x, G.degree x ≤ D) :
    A.badD I ≤ totalHoles G + (G.degree A.l + holes G A.l +
      ((G.neighborFinset A.l) \ I).card*D)*D^2 := by
  let N (x : V) := G.neighborFinset x
  let B := (N A.l \ I).biUnion N
  let E := N A.l ∪ miss G A.l ∪ B
  let M := (univ : Finset (V × V)).filter (fun z => join G z.1 z.2 = none)
  let P := E.biUnion (fun u => N u ×ˢ N u)
  have hE : E.card ≤ G.degree A.l + holes G A.l + (N A.l \ I).card * D := by
    have h₁ := card_union_le (N A.l) (miss G A.l)
    have h₂ := card_union_le (N A.l ∪ miss G A.l) B
    have h₃ : B.card ≤ (N A.l \ I).card * D :=
      card_biUnion_le_card_mul _ N D (fun x _ => hD x)
    change E.card ≤ (N A.l).card + (miss G A.l).card + _
    dsimp only [E]; omega
  have hP : P.card ≤ E.card * D^2 := by
    apply card_biUnion_le_card_mul
    intro u _; rw [card_product, pow_two]; exact Nat.mul_le_mul (hD u) (hD u)
  have hcov : (univ.filter (fun z : V × V => ¬A.DiagOK I z.1 z.2)) ⊆ M ∪ P := by
    intro z hz
    have hbad := (mem_filter.mp hz).2
    cases hj : join G z.1 z.2 with
    | none => exact mem_union_left P (mem_filter.mpr ⟨mem_univ _,hj⟩)
    | some u =>
      have au := join_adj hj
      have hu : u ∈ E := by
        by_cases hul : G.Adj A.l u
        · exact mem_union_left B (mem_union_left _ ((G.mem_neighborFinset _ _).mpr hul))
        cases hs : join G A.l u with
        | none => exact mem_union_left B (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hs⟩))
        | some s =>
          have asu := join_adj hs
          by_cases hI : s ∈ I
          · exact False.elim (hbad ⟨u,s,au.1,au.2,hI,asu.2.symm,hul⟩)
          · exact mem_union_right _ (mem_biUnion.mpr ⟨s,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr asu.1,hI⟩,
              (G.mem_neighborFinset _ _).mpr asu.2.symm⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_product.mpr
        ⟨(G.mem_neighborFinset _ _).mpr au.1.symm,(G.mem_neighborFinset _ _).mpr au.2.symm⟩⟩)
  have hM : M.card = totalHoles G := card_missing_pairs
  exact (card_le_card hcov).trans ((card_union_le M P).trans
    (Nat.add_le_add hM.le (hP.trans (Nat.mul_le_mul_right _ hE))))

end PlaneAxisDetail
end
end E713.Pencil
