import Submission.Proof.Work.BareSteps27
import Submission.Proof.Work.BareReindex8
import Submission.Proof.Work.SafeAvailable26

/-! # The bare split dispatch

The proper endpoints are paid with the actual two-pass safe forest, using the
original polar eligibility mask and the same chart on both shores. Combining
with the rank-two witness cuts gives the bare branch with only its strict-leaf
bill, without appealing to any same-ambient geometric conjecture. -/

noncomputable section
namespace Erdos1083.BareSplit27
open BareNode27 BareFmt27 BareFormat8 BarePolarWitness BareReindex8 FoldedForest PolarForest32 PolarClaims5 RealRank
open Finset

variable {d L b h j : ℕ} {ε : ℝ} {i : Input d L}

abbrev slots (d : ℕ) := Fintype.card (Label (I d))
abbrev order (d : ℕ) : Fin (slots d) ≃ Label (I d) := (Fintype.equivFin _).symm
abbrev coeff (L : ℕ) : ℝ := (max 2 L : ℕ)

private theorem rect_price (hd : 0 < d) (hε : 0 ≤ ε) (K : Finset (Edge i))
    (hK : K ⊆ (Fam d L).flags i)
    (h : ∀ z ∈ K, ∀ t ∈ K, Perp (QuadraticMap.associated i.A.Q) z.1 t.2) :
    (K.card : ℝ) ≤ coeff L * price d d i.R ε := by
  have hc : K.card ≤ max 2 L * i.R^(d+d-1) :=
    CanonicalBill.split_rectangle hd hd i.R_one i.A.Q i.hdim i.hpos i.hneg i.hX i.hY K hK h
  have hr : (1 : ℝ) ≤ i.R := by exact_mod_cast i.R_one
  calc (K.card:ℝ) ≤ coeff L*(i.R:ℝ)^(d+d-1) := by exact_mod_cast hc
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
         rw [← Real.rpow_natCast]
         exact Real.rpow_le_rpow_of_exponent_le hr (le_add_of_nonneg_right hε)

/-- All rectangle charges are for actual crosses, including mixed pairs absent from
`E` or exempt at the parent. Only their perpendicularity is used by the rectangle bill. -/
private def scene (hd : 0 < d) (hε : 0 ≤ ε) (c : C d) (E : Finset (Edge i))
    (hE : E ⊆ (Fam d L).flags i) : Safe26.Scene (Fam d L) i (slots d) (slots d) 1 (coeff L) ε := by
  let e := order d
  let v := name i c
  have eqp {p q : Edge i} (hp : p ∈ E) (hq : q ∈ E) :
      Perp (QuadraticMap.associated i.A.Q) p.1 q.2 ↔ BarePolarWitness.eval (v p.1) (v q.2) = 0 :=
    perp_iff_eval_zero (model i) c (i.hX.mem_carrier _ (mem_flags.mp (hE hp)).1)
      (i.hY.mem_carrier _ (mem_flags.mp (hE hq)).2.1)
  have edge (z : Edge i) (hz : z ∈ E) : BarePolarWitness.eval (v z.1) (v z.2) = 0 :=
    (eqp hz hz).mp (mem_flags.mp (hE hz)).2.2.1
  refine { E := E, sub := hE, x := fun U => recode e (v U), y := fun T => recode e (v T),
           px := fun T => test e (v T), py := fun U => test e (v U),
           degX := fun z _ => test_degree .., degY := fun z _ => test_degree ..,
           hitX := fun z hz => (eval_test ..).trans (edge z hz),
           hitY := fun z hz => (eval_test_swap ..).trans (edge z hz),
           rectX := ?_, rectY := ?_ }
  · intro K hK h
    apply rect_price hd hε K (hK.trans hE)
    intro p hp q hq
    exact (eqp (hK hp) (hK hq)).mpr ((eval_test e (v p.1) (v q.2)).symm.trans (h p hp q hq))
  · intro K hK h
    apply rect_price hd hε K (hK.trans hE)
    intro p hp q hq
    exact (eqp (hK hp) (hK hq)).mpr ((eval_test_swap e (v q.2) (v p.1)).symm.trans (h p hp q hq))

private def shape (d L h j : ℕ) : Mask (Fam d L) := fun b i E =>
  ∃ (c : C d) (X Y : Set (P d)), Fmt X b ∧ Fmt Y b ∧ dim X ≤ h ∧ dim Y ≤ j ∧
    ∀ z ∈ E, name i c z.1 ∈ X ∧ name i c z.2 ∈ Y

private def node (hd : 0 < d) (hε : 0 ≤ ε) (c : C d) (X Y : Set (P d))
    (E : Finset (Edge i)) (hE : E ⊆ (Fam d L).flags i) (fX : Fmt X b) (fY : Fmt Y b)
    (hx : dim X ≤ h) (hy : dim Y ≤ j) (ends : ∀ z ∈ E, name i c z.1 ∈ X ∧ name i c z.2 ∈ Y) :
    Safe26.Node (Fam d L) i (slots d) (slots d) 1 (coeff L) ε h j := {
  scene := scene hd hε c E hE
  Sx := project (order d) X
  Sy := project (order d) Y
  hx := (dim_project (order d) X).le.trans hx
  hy := (dim_project (order d) Y).le.trans hy
  fmt := b
  fx := format_project (order d) fX
  fy := format_project (order d) fY
  E := E
  sub := fun _ hz => hz
  ends := fun z hz => ⟨⟨_,(ends z hz).1,rfl⟩,⟨_,(ends z hz).2,rfl⟩⟩ }

private theorem shape_paid (hd : 0 < d) (hε : 0 < ε) (bill : DirtyBill (Fam d L) ε)
    (sched : Safe26.Schedulable d d h j) : Affordable (Fam d L) ε (shape d L h j) := by
  let G := Safe26.strata (Fam d L) (slots d) (slots d) 1 h j (coeff L) ε
  have cut : Cuts G ε := Safe26.ordinaryCuts hd hd hε (Nat.cast_nonneg _) sched
  let bound := (h+j)*(2^slots d+2^slots d+1)+2^slots d+2^slots d
  apply (Affordable.of_forest G cut bill bound).of_subsets
  intro b
  refine ⟨b,?_⟩
  rintro i E hE ⟨c,X,Y,fX,fY,hx,hy,ends⟩
  let N := node hd hε.le c X Y E hE fX fY hx hy ends
  exact ⟨E,fun _ hz => hz,hE,N,N.score_le,le_rfl,fun _ hz => hz⟩

/-- Each high-label mask belongs to one of two fixed safe dimension regimes; both
are paid uniformly *before* the parent, including their proper-wall and full exits. -/
theorem affordable (hd : 2 ≤ d) (hε : 0 < ε) (bill : DirtyBill (Fam d L) ε) :
    Affordable (Fam d L) ε (HighMask d L) := by
  have hd' : 0 < d := by omega
  let S : Bool → Mask (Fam d L) := fun u => if u then shape d L (2*d-2) (2*d) else shape d L (2*d) (2*d-2)
  have pay (u : Bool) : Affordable (Fam d L) ε (S u) := by
    cases u
    · apply shape_paid hd' hε bill
      apply Safe26.schedulable_of_regime hd' hd'
      exact .criticalLeft (by omega) (by omega) le_rfl
    · apply shape_paid hd' hε bill
      apply Safe26.schedulable_of_regime hd' hd'
      exact .criticalRight (by omega) (by omega) le_rfl
  apply (Affordable.anyOf pay).of_subsets
  intro b
  refine ⟨b,?_⟩
  rintro i E hE ⟨c,X,Y,fX,fY,-,-,hx,hy,hm,ends⟩
  refine ⟨E,fun _ hz => hz,hE,?_⟩
  rcases min_le_iff.mp hm with h | h
  · exact ⟨true,c,X,Y,fX,fY,h,hy,ends⟩
  · exact ⟨false,c,X,Y,fX,fY,hx,h,ends⟩

/-- Split bare branch for the outer induction, with no additional geometry or recursive
call. The bill in this interface is already supplied by the strict-leaf theorem. -/
theorem branch (d L : ℕ) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (bill : DirtyBill (Fam d L) ε) :
    SplitClaim RealCanon d 0 0 L ε := BareSteps27.split_of_high hd hε (affordable hd hε bill) bill

end Erdos1083.BareSplit27
