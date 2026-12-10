import Submission.E713.PartialLatinDefs

/-! Averaging ordered rectangles over directions. A passing triple and its direction
determine the fourth column uniquely, even when there are holes in the pencils. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin
noncomputable section
variable {I R C S : Type*}

/-- An intercalate with the fourth column explicitly supplied by the chart. -/
def PLRect (L : R → C → Option S) (r s : R) (c c' : C) : Prop :=
  ∃ u v, L r c = some u ∧ L s c' = some u ∧ L r c' = some v ∧ L s c = some v

theorem plPass_iff_exists_rect (L : R → C → Option S) (r s : R) (c : C) :
    PLPass L r s c ↔ ∃ c', PLRect L r s c c' := Iff.rfl

/-- Uniqueness of the matching column only uses row injection, not the fourth equality. -/
theorem PLRect.col_unique {L : R → C → Option S} (hL : PLatin L) {r s : R} {c a b : C}
    (ha : PLRect L r s c a) (hb : PLRect L r s c b) : a = b := by
  obtain ⟨u,_,hr,hs,_,_⟩ := ha
  obtain ⟨v,_,hr',hs',_,_⟩ := hb
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  exact hL.row_inj hs hs'

variable [Fintype R] [Fintype C]

/-- Product-finset form of the raw passing-triple count. -/
theorem plPassCount_eq_card (L : R → C → Option S) :
    plPassCount L = (univ.filter (fun a : R × R × C => PLPass L a.1 a.2.1 a.2.2)).card := by
  conv_rhs => rw [card_filter]
  simp only [Fintype.sum_prod_type, plPassCount, plPassCols, card_filter]

variable [Fintype I] {B : I → Type*}

/-- Count good ordered rectangles against all tested triples in a family of charts.
`G` need not exclude diagonals, and symbol types can depend on the direction. -/
theorem plRects_le_sum_pass (L : ∀ i, R → C → Option (B i)) (hL : ∀ i, PLatin (L i))
    (G : Finset (R × R × C × C))
    (hg : ∀ a ∈ G, ∃ i, PLRect (L i) a.1 a.2.1 a.2.2.1 a.2.2.2) :
    G.card ≤ ∑ i, plPassCount (L i) := by
  let P := univ.filter (fun a : I × R × R × C => PLPass (L a.1) a.2.1 a.2.2.1 a.2.2.2)
  have hc : P.card = ∑ i, plPassCount (L i) := by
    dsimp only [P]
    rw [card_filter]
    simp only [Fintype.sum_prod_type, plPassCount, plPassCols, card_filter]
  choose d hd using fun a : G => hg a a.property
  let tag (a : G) : I × R × R × C := (d a, a.val.1, a.val.2.1, a.val.2.2.1)
  have ht (a : G) : tag a ∈ P := mem_filter.mpr ⟨mem_univ _,a.val.2.2.2,hd a⟩
  have hinj : Function.Injective tag := by
    rintro ⟨⟨r,s,c,a⟩,ha⟩ ⟨⟨r',s',c',b⟩,hb⟩ h
    have hr : r = r' := congrArg (fun x => x.2.1) h
    have hs : s = s' := congrArg (fun x => x.2.2.1) h
    have hcol : c = c' := congrArg (fun x => x.2.2.2) h
    subst r' s' c'
    have hi := congrArg Prod.fst h
    have h₁ := hd ⟨(r,s,c,a),ha⟩
    have h₂ := hd ⟨(r,s,c,b),hb⟩
    dsimp only [tag] at hi
    rw [hi] at h₁
    have hab := PLRect.col_unique (hL _) h₁ h₂
    cases hab
    rfl
  have hn := card_le_card_of_injOn (s := univ) (t := P) tag (fun a _ => ht a) hinj.injOn
  simpa only [card_univ,Fintype.card_coe,hc] using hn

/-- Pigeonhole step for selecting a third direction: near `|I|·|R|²·|C|` good
ordered rectangles yield a chart with near-full triple pass count. -/
theorem exists_pencil_many_pass [Nonempty I] (L : ∀ i, R → C → Option (B i))
    (hL : ∀ i, PLatin (L i)) (G : Finset (R × R × C × C))
    (hg : ∀ a ∈ G, ∃ i, PLRect (L i) a.1 a.2.1 a.2.2.1 a.2.2.2) :
    ∃ i, G.card ≤ Fintype.card I * plPassCount (L i) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => plPassCount (L i)) univ_nonempty
  have hb := sum_le_sum (s := univ) (fun j hj => hi j hj)
  exact ⟨i, (plRects_le_sum_pass L hL G hg).trans (by simpa using hb)⟩

/-- Real-threshold form, for direct use with a pass-density threshold such as
`(1-ε) * |R|² * |C|`. -/
theorem exists_pencil_pass_threshold [Nonempty I] (L : ∀ i, R → C → Option (B i))
    (hL : ∀ i, PLatin (L i)) (G : Finset (R × R × C × C))
    (hg : ∀ a ∈ G, ∃ i, PLRect (L i) a.1 a.2.1 a.2.2.1 a.2.2.2) {q : ℝ}
    (hq : (Fintype.card I : ℝ) * q ≤ (G.card : ℝ)) :
    ∃ i, q ≤ (plPassCount (L i) : ℝ) := by
  obtain ⟨i,hi⟩ := exists_pencil_many_pass L hL G hg
  have hn : (G.card : ℝ) ≤ (Fintype.card I : ℝ) * (plPassCount (L i) : ℝ) := by exact_mod_cast hi
  exact ⟨i, le_of_mul_le_mul_left (hq.trans hn) (by exact_mod_cast Fintype.card_pos)⟩

end
end E713.Latin
