import Submission.Proof.MesoPackChart

/-! # Sign-bin visits along the rational chart

The rank of a real parameter is the number of distinct roots strictly below
it. Two nonroots with equal rank bound an interval free of wall zeros. All
factor signs agree there. No assertion about the components of a planar bin.
-/
namespace MesoPack
noncomputable section
open Finset Polynomial HamPartition
open scoped Classical

private theorem chart_cont (p : ℂ) : Continuous (fun t => coord (chart p t)) := by
  apply continuous_pi; intro i; fin_cases i <;> dsimp [coord,chart] <;> fun_prop (disch := intro t; positivity)

private def below (R : Finset ℝ) (t : ℝ) := (R.filter (· < t)).card

private theorem bin_eq {m : ℕ} (p : ℂ) (f : Fin m → PlanePoly) (R : Finset ℝ)
    (hits : ∀ t, MvPolynomial.eval (coord (chart p t)) (wall f) = 0 → t ∈ R)
    {x y : ℝ} (hxy : x ≤ y) (hy : y ∉ R) (he : below R x = below R y) :
    code f (coord (chart p x)) = code f (coord (chart p y)) := by
  let g := fun t => coord (chart p t)
  have nohit {t : ℝ} (ht : t ∈ Set.Icc x y) : t ∉ R := by
    intro h
    have lt : t < y := lt_of_le_of_ne ht.2 (fun e => hy (e ▸ h))
    have hlt : below R x < below R y := card_lt_card ((ssubset_iff_of_subset
      (show R.filter (· < x) ⊆ R.filter (· < y) from fun _ hr =>
        mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans_le hxy⟩)).mpr
      ⟨t,mem_filter.mpr ⟨h,lt⟩,fun hm => (not_lt.mpr ht.1) (mem_filter.mp hm).2⟩)
    exact hlt.ne he
  obtain ⟨b,hb⟩ := preconnected_subset_leaf f (isPreconnected_Icc.image g (chart_cont p).continuousOn)
    (fun _ ⟨t,ht,eq⟩ => eq ▸ fun h => nohit ht (hits t h))
  have a := (mem_leaf_iff ..).mp (hb (Set.mem_image_of_mem g (Set.left_mem_Icc.mpr hxy)))
  have b' := (mem_leaf_iff ..).mp (hb (Set.mem_image_of_mem g (Set.right_mem_Icc.mpr hxy)))
  exact a.2.trans b'.2.symm

/-- At most `2D+2` distinct strict sign words are read anywhere on a unit
circle, including the omitted pole. Contained circles need no special
nonvanishing assumption in this statement. -/
theorem circle_visits {m : ℕ} (p : ℂ) (f : Fin m → PlanePoly) (B : Finset (Bin m))
    (hB : ∀ b ∈ B, ∃ z : ℂ, dist z p = 1 ∧ coord z ∈ leaf f b) :
    B.card ≤ 2*(wall f).totalDegree+2 := by
  let J := B.erase (code f (coord (pole p)))
  have paramBin (b : J) : ∃ t : ℝ, coord (chart p t) ∈ leaf f b.val := by
    obtain ⟨z,hz,hl⟩ := hB b (mem_of_mem_erase b.property)
    have hn : z ≠ pole p := by
      intro e; apply (mem_erase.mp b.property).1
      exact ((mem_leaf_iff ..).mp hl).2.symm.trans (congrArg (fun v => code f (coord v)) e)
    exact ⟨param p z, by rwa [chart_param hz hn]⟩
  choose t ht using paramBin
  let Q := numerator p (wall f)
  let R := Q.roots.toFinset
  have no (b : J) : ¬Q.IsRoot (t b) := fun h => ((mem_leaf_iff ..).mp (ht b)).1 ((numerator_root_iff ..).mp h)
  have hr : R.card ≤ 2*(wall f).totalDegree := (Multiset.toFinset_card_le _).trans
    ((card_roots' Q).trans (numerator_degree ..))
  have compare (a b : J) (h : t a ≤ t b) (eq : below R (t a) = below R (t b)) : a=b := by
    have hn : Q ≠ 0 := fun e => no b (by simp [e])
    have hx := bin_eq p f R (fun s hs => Multiset.mem_toFinset.mpr
      ((mem_roots hn).mpr ((numerator_root_iff ..).mpr hs))) h
      (fun hb => no b ((mem_roots hn).mp (Multiset.mem_toFinset.mp hb))) eq
    apply Subtype.ext
    exact ((mem_leaf_iff ..).mp (ht a)).2.symm.trans (hx.trans ((mem_leaf_iff ..).mp (ht b)).2)
  let rank (b : J) : Fin (R.card+1) := ⟨below R (t b),Nat.lt_succ_of_le (card_filter_le ..)⟩
  have hj := Fintype.card_le_of_injective rank (fun a b e => by
    have h := congrArg Fin.val e
    rcases le_total (t a) (t b) with h' | h'
    · exact compare a b h' h
    · exact (compare b a h' h.symm).symm)
  simp only [Fintype.card_fin,Fintype.card_coe] at hj
  have hp : B.card - 1 ≤ J.card := pred_card_le_card_erase
  omega

end
end MesoPack
