import Submission.E66PhysicalCycle
import Submission.E66PhysicalPath

/-! A common application needs *no* supplied decomposition: compare an arbitrary old
uniform pairing to a snapshot where each old pair either survives or its two vertices are
both anchored (typically by two new inversions). All promoted old tests may be dropped.
The grid covers the old word only; the new high y slots need not belong to it. -/
noncomputable section
namespace E66PhysicalGraph
open E66Layout
namespace Comparison
variable {G : Comparison}

/-- Both native tests on a common physical link, with nonopposite slopes. -/
structure Common (G : Comparison) (e : Link) : Prop where
  oldMem : e ∈ G.kept
  newMem : e ∈ G.right
  oldUnit : G.old.slope G.P e ≠ 0
  newUnit : G.new.slope G.P e ≠ 0
  nonopp : G.old.slope G.P e + G.new.slope G.P e ≠ 0

private def oldPair (x y : G.V) (a : ℕ) := ((G.pair x a).1, (G.pair y a).1)

private theorem pair_count (x y : G.V) {U : ℕ} (hu : 0 < U)
    (h : G.Common (G.edge x y) ∨ G.Anchor U (G.slot x) ∧ G.Anchor U (G.slot y)) (c : G.Chart) :
    (oldPair x y '' G.fiber c).ncard ≤ (2*U)^4 := by
  rcases h with h | ⟨hx,hy⟩
  · let C : G.Cycle := ⟨1, fun _ => x, fun _ => y, 1⟩
    have hc : C.Good := by
      refine ⟨Equiv.Perm.isCycleOn_of_subsingleton _ _, ?_, fun _ => h.oldMem, fun _ => h.newMem,
        fun _ => h.oldUnit, fun _ => h.newUnit⟩
      intro bad
      have he : G.new.slope G.P (G.edge x y) = -G.old.slope G.P (G.edge x y) := by
        simpa [C, Cycle.A, Cycle.B, Cycle.right, Cycle.left, Fin.prod_univ_one] using bad
      exact h.nonopp (by rw [he, add_neg_cancel])
    have H := Set.ncard_le_ncard_of_injOn (s := oldPair x y '' G.fiber c) (t := C.obs '' G.fiber c)
      (fun z _ => digit G.P z.1) (by rintro _ ⟨a,ha,rfl⟩; exact ⟨a,ha,rfl⟩) (by
        rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
        obtain ⟨hx,hy⟩ := C.recover hc ha hb he 0
        exact Prod.ext hx hy)
    exact (H.trans (C.count hc c)).trans (show 2^1 ≤ (2*U)^4 from
      (Nat.pow_le_pow_left (by omega : 2 ≤ 2*U) _).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  · have anchor {v : G.V} (hv : G.Anchor U (G.slot v)) :
        ((fun a => (G.pair v a).1) '' G.fiber c).ncard ≤ (2*U)^2 := by
      rw [← Set.image_image (g := Prod.fst) (f := G.pair v)]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (hv.pair_bound hu c)
    have H := Set.ncard_le_ncard (s := oldPair x y '' G.fiber c)
      (t := ((fun a => (G.pair x a).1) '' G.fiber c) ×ˢ ((fun a => (G.pair y a).1) '' G.fiber c))
      (by rintro _ ⟨a,ha,rfl⟩; exact ⟨⟨a,ha,rfl⟩,⟨a,ha,rfl⟩⟩)
    rw [Set.ncard_prod] at H
    exact H.trans ((Nat.mul_le_mul (anchor hx) (anchor hy)).trans_eq (pow_add (2*U) 2 2).symm)

/-- A fixed old grid, with no restriction on the size or pairing of the new layout. -/
abbrev forUniform (P : SitePlan) (old new : Row) (n w d : ℕ) (del : Finset Link) : Comparison :=
  ⟨P,old,new,n,w,d+d,del⟩

/-- Ordinary growth endpoint with **no `Cover` hypothesis**. `π` is any old permutation.
For each old pair supply either both surviving unit field tests with nonopposite slopes, or
two literal anchor placements. The second case makes no test on the old edge. -/
theorem uniform_promotions (P : SitePlan) (old new : Row) (n w d : ℕ) (del : Finset Link)
    (π : Equiv.Perm (Fin d)) (hl : P.layout old.t = uniform w d π)
    {U : ℕ} (hu : 0 < U) (hw : wrappers P w ≤ U)
    (localCases : ∀ i : Fin d, let G := forUniform P old new n w d del
      let e := atom w i.val (d+(π i).val)
      G.Common e ∨ G.Anchor U e.xs ∧ G.Anchor U e.ys) :
    (forUniform P old new n w d del).candidates.ncard ≤ (2*U)^(12*d+1) := by
  let G := forUniform P old new n w d del
  let x (i : Fin d) : G.V := Fin.castAdd d i
  let y (i : Fin d) : G.V := Fin.natAdd d (π i)
  have fit : G.top ≤ G.N*G.w := by change 2*(P.layout old.t).half ≤ (d+d)*w; rw [hl]; dsimp [uniform]; rw [two_mul,Nat.add_mul]
  have fiber (c : G.Chart) : (G.fiber c).ncard ≤ (2*U)^(4*d) := by
    calc
      _ ≤ ∏ i : Fin d, (oldPair (x i) (y i) '' G.fiber c).ncard := by
        apply E66LinkCount.ncard_le_component_prod (G.fiber c) (fun i => oldPair (x i) (y i))
          (fun i => oldPair (x i) (y i) '' G.fiber c) (fun _ _ ha => ⟨_,ha,rfl⟩)
        intro a ha b hb he
        apply eq_of_grid fit ha.1 hb.1
        have H (i) := Prod.mk.inj (he i)
        exact Fin.addCases (fun i => (H i).1) (fun j => by
          obtain ⟨i, rfl⟩ := π.surjective j; exact (H i).2)
      _ ≤ ∏ _i : Fin d, (2*U)^4 := Finset.prod_le_prod' (fun i _ => pair_count (x i) (y i) hu (localCases i) c)
      _ = _ := by simp [pow_mul]
  have hc : (G.chart '' G.candidates).ncard ≤ 2*(16*wrappers P w)^(d+d) := by
    simpa only [Nat.card_eq_fintype_card, card_chart] using (G.chart '' G.candidates).ncard_le_card
  have hW : 16*wrappers P w ≤ (2*U)^4 := calc
    _ ≤ 16*U := Nat.mul_le_mul_left 16 hw
    _ ≤ 16*U^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    _ = _ := by ring
  calc
    _ ≤ (G.chart '' G.candidates).ncard * (2*U)^(4*d) := E66LinkCount.ncard_le_image_mul_fiber G.candidates _ _
      (fun c _ => fiber c) G.candidates_finite
    _ ≤ ((2*U)*((2*U)^4)^(d+d))*(2*U)^(4*d) := Nat.mul_le_mul_right _ (hc.trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hW _)))
    _ = _ := by rw [← pow_mul, Nat.mul_assoc, ← pow_add, mul_comm (2*U), ← pow_succ]; congr 1; omega

end Comparison
end E66PhysicalGraph
