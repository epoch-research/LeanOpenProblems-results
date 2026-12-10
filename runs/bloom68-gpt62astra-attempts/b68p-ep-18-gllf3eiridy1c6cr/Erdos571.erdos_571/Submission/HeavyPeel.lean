import Submission.HeavyMarks
import Submission.HeavyCore

namespace E571.HeavyTools
open Finset SimpleGraph
open scoped Classical

/-- Prune the last edges of the admissible paths. On the penultimate shore we
use *prefix words* as vertices: this implements the weighting by prefix counts.
There are at most `(Kd)^m` such vertices, and at most `D` with any fixed end.
Thus a degree `MD` in words yields a degree `M` in distinct vertices of `G`. -/
theorem last_edge_core {V : Type} [Fintype V] (G : SimpleGraph V) {m K d D M F : ℕ}
    {A : Finset (Word V (m+1))} (hA : Prepared G (m+1) D A) (hm : 0 < m) (hD : 0 < D)
    (hdeg : ∀ v, G.degree v ≤ K*d) (x : V) (T B : Finset V) (hT : T.Nonempty)
    (hmass : d^m ≤ F*T.card)
    (hrich : ∀ y ∈ T, D*B.card + M*D*(K^m*F+1) < (between A x y).card) :
    ∃ Y Z : Finset V, Y ⊆ T ∧ Y.Nonempty ∧ Z.Nonempty ∧ Disjoint B Z ∧
      (∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card) ∧
      (∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card) := by
  let pre (p : Word V (m+1)) : Word V m := fun i => p i.castSucc
  let fin (q : Word V m) := q (Fin.last m)
  let P := (A.image pre).filter (fun q => q 0 = x)
  let Bad := P.filter (fun q => fin q ∈ B)
  let Q := P.filter (fun q => fin q ∉ B)
  let R (q : Word V m) (y : V) := G.Adj (fin q) y
  have hl : 0+m ≤ m+1 := by omega
  have hpre : (fun p : Word V (m+1) => piece p 0 m hl) = pre := by
    funext p i; apply congrArg p; apply Fin.ext; simp
  have fiber (z : V) : (P.filter (fun q => fin q = z)).card ≤ D := by
    have h := hA.2 m 0 hm (by omega) hl x z
    rw [hpre] at h
    refine le_trans (card_le_card ?_) h
    intro q hq; obtain ⟨hq, hz⟩ := mem_filter.mp hq
    obtain ⟨hq, hx⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq, hx, hz⟩
  have hbad : Bad.card ≤ D*B.card := by
    refine card_le_mul_card_image_of_maps_to (f := fin) (fun _ h => (mem_filter.mp h).2) D ?_
    intro z _; exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (fiber z)
  have hQ : Q.card ≤ (K^m*F)*T.card := by
    have hsub : P ⊆ (walks G m).filter (fun q => q 0 = x) := by
      intro q hq; obtain ⟨h, hx⟩ := mem_filter.mp hq
      obtain ⟨p, ha, rfl⟩ := mem_image.mp h
      have hw : WalkWord G (piece p 0 m hl) := walk_piece (hA.1 p ha).1
      rw [congrFun hpre p] at hw
      exact mem_filter.mpr ⟨by simpa [walks] using hw, hx⟩
    calc
      Q.card ≤ P.card := card_filter_le ..
      _ ≤ (K*d)^m := (card_le_card hsub).trans (walk_from_le G hdeg m x)
      _ = K^m*d^m := mul_pow ..
      _ ≤ K^m*(F*T.card) := Nat.mul_le_mul_left _ hmass
      _ = _ := by ac_rfl
  have per (y : V) (hy : y ∈ T) : M*D*(K^m*F+1) < (Q.filter (fun q => R q y)).card := by
    have hcnt : (between A x y).card ≤ (Bad ∪ (Q.filter (fun q => R q y))).card := by
      refine card_le_card_of_injOn pre ?_ ?_
      · intro p h; obtain ⟨ha, hx, he⟩ := mem_filter.mp h
        have hP : pre p ∈ P := mem_filter.mpr ⟨mem_image_of_mem _ ha, hx⟩
        by_cases hz : fin (pre p) ∈ B
        · exact mem_union_left _ (mem_filter.mpr ⟨hP, hz⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hP, hz⟩, ?_⟩)
          rw [← he]; exact (hA.1 p ha).1 (Fin.last m)
      · intro p hp q hq he; funext i
        exact Fin.lastCases ((mem_filter.mp hp).2.2.trans (mem_filter.mp hq).2.2.symm)
          (fun a => congrFun he a) i
    have hh := hcnt.trans (card_union_le ..)
    have hr := hrich y hy
    omega
  have hden : (M*D)*(Q.card + T.card) < ∑ y ∈ T, (Q.filter (fun q => R q y)).card := by
    calc
      _ ≤ (M*D)*((K^m*F)*T.card + T.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hQ _)
      _ = ∑ _y ∈ T, M*D*(K^m*F+1) := by simp; ring
      _ < _ := sum_lt_sum_of_nonempty hT per
  obtain ⟨U, Y, hU, hY, hUn, hYn, hleft, hright⟩ := bip_core Q T R (M*D) hden
  let Z := U.image fin
  refine ⟨Y, Z, hY, hYn, hUn.image fin, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro z hz hzZ; obtain ⟨q, hq, rfl⟩ := mem_image.mp hzZ
    exact (mem_filter.mp (hU hq)).2 hz
  · intro y hy
    have hcnt : (U.filter (fun q => R q y)).card ≤ D*(Z.filter (G.Adj y)).card := by
      refine card_le_mul_card_image_of_maps_to (f := fin) ?_ D ?_
      · intro q hq; obtain ⟨hq, he⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_image_of_mem fin hq, he.symm⟩
      · intro z _; refine le_trans (card_le_card (filter_subset_filter _ ?_)) (fiber z)
        exact (filter_subset ..).trans (hU.trans (filter_subset ..))
    apply Nat.le_of_mul_le_mul_right (c := D) _ hD
    simpa only [Nat.mul_comm D (Z.filter (G.Adj y)).card] using (hright y hy).trans hcnt
  · intro z hz; obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    calc
      M = M*1 := by simp
      _ ≤ M*D := Nat.mul_le_mul_left _ hD
      _ ≤ _ := hleft q hq

end E571.HeavyTools
