import Submission.NonFano.Block
import Submission.NonFano.Pattern
import Submission.NonFano.BLatinGeometry
import Submission.NonFano.LatinRows

/-! # From a pattern-free block to a padded partial Latin table -/

namespace NonFano
open Latin Finset

section Padding
variable {V : Type*} {G : SimpleGraph V} (B : Block V G) {q : ℕ}
variable (enc : ∀ i, B.side i ↪ Fin q)

private def BLatin_idx (i : Fin 3) (w : B.lines) : Fin q := enc i (B.val w i)

private theorem BLatin_det {w v : B.lines} {i j : Fin 3} (hij : i ≠ j)
    (hi : BLatin_idx B enc i w = BLatin_idx B enc i v)
    (hj : BLatin_idx B enc j w = BLatin_idx B enc j v) : w = v :=
  B.pair_det w v i j hij ((enc i).injective hi) ((enc j).injective hj)

/-- Symbol on the unique transversal over `(r,x)`, or `none` if no such line exists. -/
noncomputable def BLatin_cell (r x : Fin q) : Option (Fin q) :=
  if h : ∃ w, BLatin_idx B enc 1 w = r ∧ BLatin_idx B enc 2 w = x
  then some (BLatin_idx B enc 0 h.choose) else none

private theorem BLatin_some {r x y : Fin q} : BLatin_cell B enc r x = some y ↔
    ∃ w, BLatin_idx B enc 1 w = r ∧ BLatin_idx B enc 2 w = x ∧ BLatin_idx B enc 0 w = y := by
  unfold BLatin_cell
  split <;> rename_i h
  · rw [Option.some.injEq]
    constructor
    · intro e
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, e⟩
    · rintro ⟨w,hr,hx,hy⟩
      rwa [BLatin_det B enc (by decide) (h.choose_spec.1.trans hr.symm) (h.choose_spec.2.trans hx.symm)]
  · constructor
    · simp
    · rintro ⟨w,hr,hx,_⟩
      exact (h ⟨w,hr,hx⟩).elim

/-- Row, column, and symbol are on sides `1`, `2`, and `0`, respectively. -/
noncomputable def BLatin_table : Table q where
  cell := BLatin_cell B enc
  rowInj := by
    intro r x z y hx hz
    obtain ⟨w,hr,hx,hy⟩ := (BLatin_some B enc).mp hx
    obtain ⟨v,hr',hz,hy'⟩ := (BLatin_some B enc).mp hz
    have e := BLatin_det B enc (by decide) (hr.trans hr'.symm) (hy.trans hy'.symm)
    subst v
    exact hx.symm.trans hz
  colInj := by
    intro r t x y hr ht
    obtain ⟨w,hr,hx,hy⟩ := (BLatin_some B enc).mp hr
    obtain ⟨v,ht,hx',hy'⟩ := (BLatin_some B enc).mp ht
    have e := BLatin_det B enc (by decide) (hx.trans hx'.symm) (hy.trans hy'.symm)
    subst v
    exact hr.symm.trans ht

/-- Characterize the actual entries without mentioning any of the choices in the padding. -/
theorem BLatin_cell_eq_some_iff {r x y : Fin q} : (BLatin_table B enc).cell r x = some y ↔
    ∃ w : B.lines, enc 1 (B.val w 1) = r ∧ enc 2 (B.val w 2) = x ∧ enc 0 (B.val w 0) = y :=
  BLatin_some B enc

/-- Positions of the defined cells of the padded table. -/
noncomputable def BLatin_filled {q : ℕ} (T : Table q) : Finset (Fin q × Fin q) :=
  univ.filter fun p => T.cell p.1 p.2 ≠ none

/-- Padding creates no new defined cells and loses no transversal. -/
theorem BLatin_filled_card : (BLatin_filled (BLatin_table B enc)).card = B.lines.card := by
  let pos (w : B.lines) := (BLatin_idx B enc 1 w, BLatin_idx B enc 2 w)
  have hi : Function.Injective pos := fun w v h =>
    BLatin_det B enc (i := 1) (j := 2) (by decide) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have he : BLatin_filled (BLatin_table B enc) = univ.image pos := by
    ext ⟨r,x⟩
    simp only [BLatin_filled, mem_filter, mem_univ, true_and, mem_image, Option.ne_none_iff_exists']
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨w,hr,hx,_⟩ := (BLatin_some B enc).mp hy
      exact ⟨w, Prod.ext hr hx⟩
    · rintro ⟨w,hw⟩
      exact ⟨_, (BLatin_some B enc).mpr ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw, rfl⟩⟩
  rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_coe]

/-- In a full rectangle, equality on one diagonal forces equality on the other. -/
def BLatinClosed {q : ℕ} (T : Table q) : Prop := ∀ {s t x z y v u : Fin q},
  T.cell s x = some y → T.cell t z = some y → T.cell s z = some v → T.cell t x = some u → v = u

private def BLatin_pair {α : Type*} (x y : α) (h : x ≠ y) : Fin 2 ↪ α :=
  ⟨![x,y], by intro i j e; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]⟩

private def BLatin_triple {α : Type*} (x y z : α) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Fin 3 ↪ α := ⟨![x,y,z], by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy, Ne.symm hyz, Ne.symm hxz]⟩

/-- A split rectangle would embed `pattern`. Degenerate rectangles close as well. -/
theorem BLatin_closed (hfree : pattern.Free G) : BLatinClosed (BLatin_table B enc) := by
  let T := BLatin_table B enc
  change BLatinClosed T
  intro s t x z y v u hsx htz hsz htx
  by_contra hvu
  have hst : s ≠ t := by
    rintro rfl
    exact hvu ((Option.some.inj (hsz.symm.trans htz)).trans (Option.some.inj (hsx.symm.trans htx)))
  have hzx : z ≠ x := by
    rintro rfl
    exact hvu ((Option.some.inj (hsz.symm.trans hsx)).trans (Option.some.inj (htz.symm.trans htx)))
  have hvy : v ≠ y := fun h => hzx (T.rowInj (h ▸ hsz) hsx)
  have hyu : y ≠ u := fun h => hzx (T.rowInj (h ▸ htz) htx)
  let a := BLatin_triple v y u hvy hyu hvu
  let b := BLatin_pair s t hst
  let c := BLatin_pair z x hzx
  have hw (k : Fin 4) : ∃ w, BLatin_idx B enc 1 w = b (BLatinRow k) ∧
      BLatin_idx B enc 2 w = c (BLatinCol k) ∧ BLatin_idx B enc 0 w = a (BLatinSym k) := by
    fin_cases k
    · exact (BLatin_some B enc).mp hsz
    · exact (BLatin_some B enc).mp hsx
    · exact (BLatin_some B enc).mp htz
    · exact (BLatin_some B enc).mp htx
  choose w hr hc ha using hw
  exact hfree (BLatin_contained B enc a b c w ha hr hc)

end Padding

section Counting

/-- Complete the graph of one partial row to a permutation. The two coordinate
projections from the graph are injections by functionality and row injectivity. -/
private theorem BLatin_complete {q : ℕ} (T : Table q) (s : Fin q) :
    ∃ F : Equiv.Perm (Fin q), ∀ {x y}, T.cell s x = some y → F x = y := by
  let D := {p : Fin q × Fin q // T.cell s p.1 = some p.2}
  let X (p : D) := p.val.1
  let Y (p : D) := p.val.2
  have hX : Function.Injective X := by
    intro p r h
    exact Subtype.ext (Prod.ext h (Option.some.inj
      (p.property.symm.trans ((congrArg (T.cell s) h).trans r.property))))
  have hY : Function.Injective Y := by
    intro p r h
    exact Subtype.ext (Prod.ext (T.rowInj (p.property.trans (congrArg some h)) r.property) h)
  obtain ⟨F,hF⟩ := Equiv.Perm.exists_extending_pair X Y hX hY
  exact ⟨F, fun {x y} h => hF ⟨(x,y),h⟩⟩

private theorem BLatin_missing {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Fintype.card α - (univ.filter P).card = ∑ i, if P i then 0 else 1 := by
  have h := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at h
  rw [← h, Nat.add_sub_cancel_left, card_filter]
  simp only [ite_not]

/-- The row completions prescribe a partner column `k s t x`. If all four
corners exist, closure makes the triple successful. Each corner charges exactly
`q` triples per hole, since `k s t` permutes the columns. -/
theorem BLatin_failure_bound {q : ℕ} (T : Table q) (hclosed : BLatinClosed T) :
    q^3 - successCount T ≤ 4*q*(q^2 - (BLatin_filled T).card) := by
  classical
  choose F hF using BLatin_complete T
  let k (s t : Fin q) : Equiv.Perm (Fin q) := (F s).trans (F t).symm
  have hdiag (s t x) : F t (k s t x) = F s x := (F t).apply_symm_apply _
  let H (s x : Fin q) : ℕ := if T.cell s x ≠ none then 0 else 1
  have filled (s x : Fin q) (h : H s x = 0) : ∃ y, T.cell s x = some y := by
    apply Option.ne_none_iff_exists'.mp
    intro e
    simp [H,e] at h
  have charge (s t x : Fin q) : (if Success T s t x then 0 else 1) ≤
      H s x + H t (k s t x) + H s (k s t x) + H t x := by
    split
    · exact Nat.zero_le _
    · rename_i hbad
      by_contra! hsmall
      obtain ⟨y,h1⟩ := filled s x (by omega)
      obtain ⟨y',h2⟩ := filled t (k s t x) (by omega)
      obtain ⟨v,h3⟩ := filled s (k s t x) (by omega)
      obtain ⟨u,h4⟩ := filled t x (by omega)
      have ey : y' = y := (hF t h2).symm.trans ((hdiag s t x).trans (hF s h1))
      subst y'
      have ev := hclosed h1 h2 h3 h4
      subst u
      exact hbad ⟨k s t x, y, v, h1, h2, h3, h4⟩
  have failures : q^3 - successCount T = ∑ s, ∑ t, ∑ x, if Success T s t x then 0 else 1 := by
    have e : Fintype.card (Fin q × Fin q × Fin q) = q^3 := by simp [pow_succ, mul_assoc]
    rw [successCount, ← e, BLatin_missing]
    simp only [Fintype.sum_prod_type]
  have holes : q^2 - (BLatin_filled T).card = ∑ s, ∑ x, H s x := by
    have e : Fintype.card (Fin q × Fin q) = q^2 := by simp [pow_two]
    rw [BLatin_filled, ← e, BLatin_missing, Fintype.sum_prod_type]
  rw [failures, holes]
  calc
    _ ≤ ∑ s, ∑ t, ∑ x, (H s x + H t (k s t x) + H s (k s t x) + H t x) :=
      sum_le_sum fun s _ => sum_le_sum fun t _ => sum_le_sum fun x _ => charge s t x
    _ = _ := by
      simp only [sum_add_distrib, Equiv.sum_comp, sum_const, card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul, ← mul_sum]
      ring

end Counting

variable {V : Type*} {G : SimpleGraph V}

/-- Any pattern-free block whose coordinate sorts fit in `Fin q` gives a table
with at most four times `q` failures per missing transversal. No density or
positivity hypothesis is needed. -/
theorem Block.exists_latin_table (B : Block V G) {q : ℕ} (hfree : pattern.Free G)
    (hside : ∀ i, (B.side i).card ≤ q) :
    ∃ T : Table q, q^3 - successCount T ≤ 4*q*(q^2 - B.lines.card) := by
  have henc (i : Fin 3) : Nonempty (B.side i ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hside i)
  let enc i := (henc i).some
  refine ⟨BLatin_table B enc, ?_⟩
  simpa only [BLatin_filled_card] using BLatin_failure_bound _ (BLatin_closed B enc hfree)

/-- A directly scaled version for a block with relative deficit at most `1/M`. -/
theorem Block.exists_latin_table_dense (B : Block V G) {q M : ℕ} (hfree : pattern.Free G)
    (hside : ∀ i, (B.side i).card ≤ q) (h : M*(q^2 - B.lines.card) ≤ q^2) :
    ∃ T : Table q, q^3 - successCount T ≤ 5*q*(q^2 - B.lines.card) ∧
      M*(q^3 - successCount T) ≤ 4*q^3 := by
  obtain ⟨T,hT⟩ := B.exists_latin_table hfree hside
  refine ⟨T, hT.trans ?_, ?_⟩
  · gcongr; decide
  · calc
      M*(q^3 - successCount T) ≤ M*(4*q*(q^2 - B.lines.card)) := Nat.mul_le_mul_left M hT
      _ = 4*q*(M*(q^2 - B.lines.card)) := by ring
      _ ≤ 4*q*q^2 := Nat.mul_le_mul_left _ h
      _ = 4*q^3 := by ring

/-- With a block deficit of at most `1/(4*M)`, the success deficit is at most `1/M`. -/
theorem Block.exists_latin_table_scaled (B : Block V G) {q M : ℕ} (hfree : pattern.Free G)
    (hside : ∀ i, (B.side i).card ≤ q) (h : (4*M)*(q^2 - B.lines.card) ≤ q^2) :
    ∃ T : Table q, M*(q^3 - successCount T) ≤ q^3 := by
  obtain ⟨T, _, ht⟩ := B.exists_latin_table_dense hfree hside h
  refine ⟨T, ?_⟩
  rw [Nat.mul_assoc] at ht
  omega

end NonFano
