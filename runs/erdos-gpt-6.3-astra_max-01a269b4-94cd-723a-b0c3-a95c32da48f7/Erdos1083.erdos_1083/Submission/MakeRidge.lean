import Submission.Bridge

/-! # Sharp ranks and hulls in the non-null narrow case -/
noncomputable section
namespace Erdos1083
open Module
variable {K I : Type} [Field K] [CharZero K] [Fintype I] {F : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {X Y : Plane I K} {x y : Finset K} {d a b : ℕ}

omit [CharZero K] in
private lemma Trial.hull_le_ann_core (h : Trial F B X Y x y d a b) {G : Plane I K}
    (gx : Core F X G) : hull F Y ≤ ann B G :=
  hull_le (gx.1.ann h.form) ((h.edge.swap h.sym).sub le_rfl gx.2.1)

/-- Count parameters inside the hull itself, so that sharpness will also determine it. -/
private lemma Trial.core_hull_rank (h : Trial F B X Y x y d a b) {H : Plane I K}
    (hy : Core F Y H) : rk F y + finrank K H + 1 ≤ finrank K (hull F Y) := by
  obtain ⟨q⟩ := exists_chart Y (Fintype.card_fin _)
  have := rk_le_adj (h.ysmall _ (le_adj F _) (q.defined F))
  have := rank_extension h.big (hull_def F Y) hy.1 hy.2.1 (le_hull F Y) hy.2.2.symm q
  omega

/-- A null hull would allow at most `b` parameters. Thus the quadratic equation
costs a further parameter when the core is in the radical of the hull. -/
private lemma Trial.core_hull_rank_quad (h : Trial F B X Y x y d a b) {H : Plane I K}
    (hy : Core F Y H) (hi : IsoPlane B Y) (hr : Perp B H (hull F Y)) :
    rk F y + finrank K H + 2 ≤ finrank K (hull F Y) := by
  have hn : ¬IsoPlane B (hull F Y) := by
    intro hn
    have := iso_dim h.nd hn
    have := h.dim
    have := hy.2.2.trans (h.right.null hi)
    have := h.core_hull_rank hy
    have := (h.ranks h.not_free).2
    omega
  obtain ⟨q⟩ := exists_chart Y (Fintype.card_fin _)
  have := rk_le_adj (h.ysmall _ (le_adj F _) (q.defined F))
  have := rank_extension_quad h.big (hull_def F Y) hy.1 hy.2.1 (le_hull F Y) hy.2.2.symm
    h.form h.sym hi hn hr q
  omega

/-- Non-freeness makes the whole left record a shot, with its exact conditional rank. -/
private lemma Trial.record_shot (h : Trial F B X Y x y d a b) :
    ∃ p, Shot F x y p (rk (adj F y) x) ∧ rk F x = p + rk (adj F y) x := by
  have lt := (rk_anti (le_adj F y) x).lt_of_ne (fun e => h.not_free (free_iff.mpr e).symm)
  have e := (Nat.sub_add_cancel lt.le).symm
  exact ⟨_, ⟨x, fun _ hz => le_acl _ (mem_adj hz), Nat.sub_pos_of_lt lt, e, le_rfl⟩, e⟩

open scoped Classical in
/-- Pressure forces both upper bounds to be sharp and the rank drop to be one. -/
private lemma Trial.ridge_ranks (h : Trial F B X Y x y d a b) (hab : a ≤ b)
    (hx : rk F x ≤ a+b) (hy : rk F y + 1 ≤ a+b) :
    rk F x = a+b ∧ rk F y + 1 = a+b ∧ rk F (x ∪ y) + 2 = 2*(a+b) := by
  obtain ⟨p, sx, ex⟩ := h.record_shot
  obtain ⟨q, sy, ey⟩ := h.swap.record_shot
  have hp := sx.pos
  have hq := sy.pos
  have hi : rk (adj F y) x + 1 ≤ a+b := by omega
  have hj : rk (adj F x) y + 1 ≤ a+b := by omega
  have mix := sx.block sy h.ban
  have := shot_arith h.ha h.hb hp hq hi hj mix
  have := shot_arith' h.ha h.hb hp hq hi hj mix hab
  rw [rk_union]
  omega

lemma Trial.ridge (h : Trial F B X Y x y d a b) (n : Narrow F B X Y a b) (hX : ¬IsoPlane B X) :
    ∃ G H, Ridge F B G H X Y x y d a b := by
  obtain ⟨H, hy, hHX⟩ := n.common
  obtain ⟨hab, G, gx⟩ := n.extra hX
  have hg := gx.maximal h.not_def hy.1 hHX
  have gd : finrank K G = d-a+1 := Nat.add_right_cancel (gx.2.2.trans (h.left.quad hX).2)
  have hd : finrank K H = d-b := Nat.add_right_cancel (hy.2.2.trans (h.right.null n.null))
  have dims : finrank K (ann B H) = finrank K G + (a+b) + 1 ∧
      finrank K (ann B G) = finrank K H + (a+b) + 1 := by
    have := h.dim
    have := h.ad
    have := h.bd
    have := ann_finrank h.nd G
    have := ann_finrank h.nd H
    omega
  have xsub := h.swap.hull_le_ann_core hy
  have ysub := h.hull_le_ann_core gx
  have perp : Perp B (hull F Y) H := ysub.trans (ann_anti B hg)
  have xl := h.swap.core_hull_rank gx
  have yl := h.core_hull_rank_quad hy n.null (perp.swap h.sym)
  have xu := Submodule.finrank_mono xsub
  have yu := Submodule.finrank_mono ysub
  obtain ⟨rx, ry, joint⟩ := h.ridge_ranks n.le (by omega) (by omega)
  refine ⟨G, H, h, hab, gx, hy, hg, gd, hd, hX, n.null, rx, ry, joint, ?_, ?_⟩
  · exact Submodule.eq_of_le_of_finrank_le ysub (by omega)
  · exact Submodule.eq_of_le_of_finrank_le xsub (by omega)

end Erdos1083
