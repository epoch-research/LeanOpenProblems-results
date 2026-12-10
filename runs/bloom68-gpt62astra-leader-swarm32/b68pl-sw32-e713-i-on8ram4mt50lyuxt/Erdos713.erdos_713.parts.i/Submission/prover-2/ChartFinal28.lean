import Submission.ChartExtraction28
import Submission.ChartCross24

/-! Complete finite chart budget (ordinary adjacency graph). -/
open SimpleGraph Function Finset
namespace Erdos713.Chart28
open scoped Classical
noncomputable section

theorem num_eq_natCard {A : Type*} [Fintype A] (P : A→Prop) : num P = Nat.card {a : A // P a} := by
  let equiv : {a : A // P a} ≃ ↥(obj P) := Equiv.subtypeEquivRight (fun _ ↦ mem_obj.symm)
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]; rfl

/-- The full finite reduction: almost every quadruple gives a chart intercalate when
missing pairs and the collision/collinearity errors are small. -/
theorem exists_intercalating_chart {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {d : ℕ}
    (hG : BaseLinear G) (hf : AvoidNF G) (hd : 0 < d) (hΔ : ∀ v, G.degree v ≤ d) :
    ∃ E : Fin d→Fin d→Fin d→Prop, PartialLatin E ∧
      let n := Fintype.card V
      let m := Nat.card {p : V × V // ¬HasJoin G p.1 p.2}
      let s := Nat.card {v : Trip d // Success E v.1 v.2.1 v.2.2}
      n^4 ≤ n*d^3*s + 6*m*n^2 + 4*n^2*d^3 + 6*m*d^4 + 63*n^3*d := by
  obtain ⟨J,hJ⟩ := exists_selects hG
  obtain ⟨E,hE,he⟩ := exists_chart_with_cross hG hf hd hΔ J hJ
  refine ⟨E,hE,?_⟩
  have hc : num (Cross G J) ≤ 63*Fintype.card V^3*d := by
    refine (num_mono (P:=Cross G J) (Q:=fun a ↦ Good G J a ∧ Injective (ln J a)) fun _ h ↦ ⟨h.1,h.2.1⟩).trans ?_
    convert! card_good_ln_injective_le G hG d hΔ J hf using 1
    unfold num
    apply congrArg Finset.card
    ext a; simp
  simpa [Missing, Scores, num_eq_natCard] using (he.trans (Nat.add_le_add_left hc _))

end
end Erdos713.Chart28
