import Submission.Packing

/-! Discard the high `F`-degree vertices. Count incidences of exceptional
vertices with unordered edges, so the total charge is at most `2 * F.card`. -/
namespace EG.Grouping
open Finset
variable {V : Type*} [DecidableEq V]

/-- At most `2 s^.97 ≤ s/20` vertices are lost from `X`. -/
theorem eligible (W X : Finset V) (F : ES V) (hon : On W F)
    (hX : W.card ≤ 4 * X.card) (hp : 0 < (W.card : ℝ))
    (hgap : 40 ≤ (W.card : ℝ)^(3/100 : ℝ)) (hf : (F.card : ℝ) ≤ (W.card : ℝ)^(19/10 : ℝ)) :
    ∃ U ⊆ X, W.card ≤ 5 * U.card ∧
      ∀ x ∈ U, ((nb W F x).card : ℝ) ≤ (W.card : ℝ)^(93/100 : ℝ) := by
  classical
  let t := (W.card : ℝ)
  let H := X.filter (fun x => t^(93/100 : ℝ) < ((nb W F x).card : ℝ))
  let rel (x : V) (e : Sym2 V) := x ∈ e
  have lower (x : V) (hx : x ∈ H) : t^(93/100 : ℝ) ≤ ((F.bipartiteAbove rel x).card : ℝ) := by
    apply (mem_filter.mp hx).2.le.trans
    exact_mod_cast card_le_card_of_injOn (s := nb W F x) (t := F.bipartiteAbove rel x)
      (fun y => s(x,y)) (fun y hy => mem_filter.mpr ⟨(mem_nb.mp hy).2, Sym2.mem_mk_left ..⟩)
      (fun _ _ _ _ heq => Sym2.congr_right.mp heq)
  have upper (e : Sym2 V) (he : e ∈ F) : ((H.bipartiteBelow rel e).card : ℝ) ≤ 2 := by
    have hsub : H.bipartiteBelow rel e ⊆ e.toFinset :=
      fun x hx => Sym2.mem_toFinset.mpr (mem_filter.mp hx).2
    exact_mod_cast (card_le_card hsub).trans_eq (Sym2.card_toFinset_of_not_isDiag e (hon e he).1)
  have hcharge : (H.card : ℝ) * t^(93/100 : ℝ) ≤ (F.card : ℝ) * 2 := by
    simpa only [nsmul_eq_mul] using card_nsmul_le_card_nsmul rel lower upper
  have hbad : (H.card : ℝ) ≤ 2*t^(97/100 : ℝ) := by
    apply le_of_mul_le_mul_right (a := t^(93/100 : ℝ)) _ (Real.rpow_pos_of_pos hp _)
    calc
      _ ≤ (F.card : ℝ) * 2 := hcharge
      _ ≤ 2*t^(19/10 : ℝ) := by linarith only [hf]
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hp]; norm_num [t]
  have hsmall : 20 * (H.card : ℝ) ≤ t := calc
    _ ≤ 40*t^(97/100 : ℝ) := by linarith only [hbad]
    _ ≤ t^(3/100 : ℝ) * t^(97/100 : ℝ) := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num [t]
  have hn : 20*H.card ≤ W.card := by dsimp only [t] at hsmall; exact_mod_cast hsmall
  have hHX : H ⊆ X := filter_subset _ _
  refine ⟨X \ H, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset hHX]; omega
  intro x hx
  obtain ⟨hxX, hxH⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun h => hxH (mem_filter.mpr ⟨hxX, h⟩)

end EG.Grouping
