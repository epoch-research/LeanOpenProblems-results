import Submission.Proof.RetuneFinite
import Submission.Proof.RetuneLocal

/-! Exact complete-channel product algebra on ALL actual common roots.
The holes are exactly the coincident root and neighbors in the ONE frozen B. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def rootAtom (G : SimpleGraph V) (t : Sym2 V → ℝ) (x z u : V) : ℝ :=
  if u ∈ G.neighborFinset x ∩ G.neighborFinset z then t s(x,u)*t s(z,u) else 0

theorem rootAtom_nonneg (G : SimpleGraph V) (t : Sym2 V → ℝ) (h0 : ∀ e, 0 ≤ t e) (x z u : V) :
    0 ≤ rootAtom G t x z u := by
  unfold rootAtom
  split_ifs
  · exact mul_nonneg (h0 _) (h0 _)
  · exact le_rfl

theorem rootAtom_le_one (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (x z u : V) :
    rootAtom G t x z u ≤ 1 := by
  unfold rootAtom
  split_ifs
  · exact mul_le_one₀ (h1 _) (h0 _) (h1 _)
  · norm_num

theorem rootAtom_total (G : SimpleGraph V) (t : Sym2 V → ℝ) (x z : V) :
    (∑ u, rootAtom G t x z u) = WeakSector.pairZ G t x z := by
  exact Gibbs713.sum_mask_subset univ (G.neighborFinset x ∩ G.neighborFinset z)
    (subset_univ _) _

def holes (B : SimpleGraph V) (u : V) : Finset V := insert u (B.neighborFinset u)

theorem holes_card (B : SimpleGraph V) (u : V) : (holes B u).card = B.degree u+1 := by
  simp [holes]

/-- Full physical root holes cost at most ten, even for an external root label.
The global frozen degree K is NOT used in this estimate. -/
theorem hole_sum_le (G B : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (hc : StarRetune134.BallCap G B)
    (x z u : V) : (∑ v ∈ holes B u, rootAtom G t x z v) ≤ 10 := by
  let A := (holes B u).filter (fun v => v ∈ G.neighborFinset x)
  have he : (∑ v ∈ A, rootAtom G t x z v) = ∑ v ∈ holes B u, rootAtom G t x z v := by
    apply sum_subset (filter_subset _ _)
    intro v hv hn
    have hx : v ∉ G.neighborFinset x := by
      intro hx
      exact hn (mem_filter.mpr ⟨hv,hx⟩)
    simp [rootAtom,hx]
  have hsub : A ⊆ G.neighborFinset x ∩ MaskCleanup.closedHBall B 2 u := by
    intro v hv
    obtain ⟨hh,hx⟩ := mem_filter.mp hv
    refine mem_inter.mpr ⟨hx,?_⟩
    rcases mem_insert.mp hh with rfl | hvB
    · exact MaskCleanup.closedHBall_self B 2 _
    · exact (MaskCleanup.mem_closedHBall B 2 u v).mpr
        ⟨.cons ((B.mem_neighborFinset _ _).mp hvB) .nil,by simp⟩
  rw [← he]
  calc
    _ ≤ ∑ _v ∈ A, (1:ℝ) := sum_le_sum (fun v _ => rootAtom_le_one G t h0 h1 x z v)
    _ = A.card := by simp
    _ ≤ 10 := by exact_mod_cast (card_le_card hsub).trans (hc x u)


namespace Product
variable {G : SimpleGraph V} {B : SimpleGraph V} {b a c : ℝ} {w0 : Gibbs713.SquareWeight G}
    (R : Gibbs713.NormalizedResidual G B.edgeFinset b w0 a c)

/-- Four distinct physical edges factor into the two root products. -/
theorem four_factor {x z u v : V} (hs : Gibbs713.IsSquare R.host (x,u) (v,z)) :
    (∏ e ∈ Gibbs713.squareEdges R.host (Gibbs713.squareKey (x,u) (v,z)), R.factor e) =
      (R.factor s(x,u)*R.factor s(z,u))*(R.factor s(x,v)*R.factor s(z,v)) := by
  rw [Gibbs713.squareEdges_key hs]
  rcases hs with ⟨h1,h2,h3,h4,h5,h6,_,_,_,_⟩
  have hvz : s(v,z) = s(z,v) := Sym2.eq_swap
  have huz : s(u,z) = s(z,u) := Sym2.eq_swap
  rw [hvz,huz]
  simp [h1,h2,h3,h4,h5,h6,Ne.symm h1,Ne.symm h2,Ne.symm h3,
    Ne.symm h4,Ne.symm h5,Ne.symm h6]
  ring

/-- Actual matrix entry; no hole is inserted as a square and every allowed
square is present, including previously zero incoming square coordinates. -/
theorem matrix_product (x z u v : V) (hxz : x ≠ z) (hp : ¬B.Adj x z) :
    (toBalance R.pack).matrix s(x,z) s(u,v) =
      if v ∉ holes B u then b*rootAtom R.host R.factor x z u*rootAtom R.host R.factor x z v else 0 := by
  let w := toBalance R.pack
  by_cases hg : v ∉ holes B u
  · rw [if_pos hg]
    have huv : u ≠ v := by intro h; apply hg; simp [holes,h]
    have huvB : ¬B.Adj u v := by intro h; apply hg; simp [holes,h]
    by_cases hu : u ∈ R.host.neighborFinset x ∩ R.host.neighborFinset z
    · by_cases hv : v ∈ R.host.neighborFinset x ∩ R.host.neighborFinset z
      · have hu' := mem_inter.mp hu
        have hv' := mem_inter.mp hv
        have hxu := R.host.mem_neighborFinset x u |>.mp hu'.1
        have hzu := R.host.mem_neighborFinset z u |>.mp hu'.2
        have hxv := R.host.mem_neighborFinset x v |>.mp hv'.1
        have hzv := R.host.mem_neighborFinset z v |>.mp hv'.2
        have hs : Gibbs713.IsSquare R.host (x,u) (v,z) :=
          ⟨hxu.ne,hxv.ne,hxz,huv,hzu.ne.symm,hzv.ne.symm,hxu,hzv.symm,hxv,hzu.symm⟩
        have hsq : s(s(x,z),s(u,v)) ∈ Balance713.squares R.host :=
          Gibbs713.mem_squares_iff.mpr ⟨(x,u),(v,z),hs,rfl⟩
        have hallow : s(s(x,z),s(u,v)) ∈ Gibbs713.allowedSquares R.host B.edgeFinset := by
          apply Gibbs713.mem_allowedSquares _ _ _ |>.mpr
          exact ⟨hsq,by simp [Gibbs713.Avoids,hp,huvB]⟩
        rw [Balance713.SquareWeight.matrix,if_pos hsq]
        change R.pack.weight (Gibbs713.squareKey (x,u) (v,z)) = _
        change Gibbs713.squareKey (x,u) (v,z) ∈ Gibbs713.allowedSquares R.host B.edgeFinset at hallow
        rw [R.product _ hallow,four_factor R hs]
        simp only [rootAtom,if_pos hu,if_pos hv]
        ring
      · rw [w.matrix_off (by
          intro hs
          have hh := (Balance713.pair_actual_iff R.host s(x,z) u v).mp hs
          simp only [Balance713.isWedge_mk] at hh
          apply hv
          simpa only [mem_inter,mem_neighborFinset,Balance713.isWedge_mk] using
            ⟨hh.2.1.2.1,hh.2.1.2.2⟩)]
        simp only [rootAtom,if_neg hv,mul_zero]
    · rw [w.matrix_off (by
        intro hs
        have hh := (Balance713.pair_actual_iff R.host s(x,z) u v).mp hs
        simp only [Balance713.isWedge_mk] at hh
        apply hu
        simpa only [mem_inter,mem_neighborFinset,Balance713.isWedge_mk] using
          ⟨hh.1.2.1,hh.1.2.2⟩)]
      simp only [rootAtom,if_neg hu,mul_zero,zero_mul]
  · rw [if_neg hg]
    by_cases hs : s(s(x,z),s(u,v)) ∈ Balance713.squares R.host
    · rw [Balance713.SquareWeight.matrix,if_pos hs]
      apply R.off_family
      intro ha
      have huv : u ≠ v := (Balance713.pair_actual_iff R.host s(x,z) u v).mp hs |>.2.2
      have hB : B.Adj u v := by
        have hmem : v ∈ holes B u := not_not.mp hg
        simpa [holes,Ne.symm huv] using hmem
      exact (Gibbs713.mem_allowedSquares _ _ _ |>.mp ha).2 s(u,v)
        (Sym2.mem_mk_right _ _) (SimpleGraph.mem_edgeFinset.mpr hB)
    · exact w.matrix_off hs

/-- Exact formula q=b*s(u)*(Z-h(u)), with h including the coincident root.
The current host supplies ALL common roots, not merely supported old ones. -/
theorem root_formula (x z u : V) (hxz : x ≠ z) (hp : ¬B.Adj x z) :
    (toBalance R.pack).q s(x,z) u = b*rootAtom R.host R.factor x z u *
      (WeakSector.pairZ R.host R.factor x z - ∑ v ∈ holes B u, rootAtom R.host R.factor x z v) := by
  let f := rootAtom R.host R.factor x z
  have hh : (∑ v, if v ∈ holes B u then f v else 0) = ∑ v ∈ holes B u, f v :=
    Gibbs713.sum_mask_subset univ (holes B u) (subset_univ _) f
  have he : (∑ v, if v ∉ holes B u then f v else 0) =
      WeakSector.pairZ R.host R.factor x z - ∑ v ∈ holes B u, f v := by
    have hsum : (∑ v, if v ∉ holes B u then f v else 0) +
        (∑ v ∈ holes B u, f v) = ∑ v, f v := by
      rw [← hh,← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ holes B u <;> simp only [hv,not_true_eq_false,not_false_eq_true,
        if_true,if_false,zero_add,add_zero]
    rw [rootAtom_total] at hsum
    linarith
  calc
    _ = ∑ v, if v ∉ holes B u then b*f u*f v else 0 := by
      unfold Balance713.SquareWeight.q
      exact sum_congr rfl (fun v _ => matrix_product R x z u v hxz hp)
    _ = (b*f u)*(∑ v, if v ∉ holes B u then f v else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      split_ifs <;> simp
    _ = _ := by rw [he]

/-- The complete product alone, not complementarity, pays the high tail. -/
theorem demand_lower (hb : 0 ≤ b) (hball : StarRetune134.BallCap R.host B)
    (x z : V) (hxz : x ≠ z) (hp : ¬B.Adj x z) :
    b/2*((WeakSector.pairZ R.host R.factor x z)^2 -
      (10:ℝ)*WeakSector.pairZ R.host R.factor x z) ≤ (toBalance R.pack).demand s(x,z) := by
  let Z := WeakSector.pairZ R.host R.factor x z
  let f := rootAtom R.host R.factor x z
  have hf : ∀ u, 0 ≤ f u := rootAtom_nonneg _ _ (fun e => (R.factor_pos e).le) x z
  have hpoint (u : V) : b*f u*(Z-(10:ℝ)) ≤ (toBalance R.pack).q s(x,z) u := by
    rw [root_formula R x z u hxz hp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (hole_sum_le _ _ _ (fun e => (R.factor_pos e).le) R.factor_le_one hball x z u) Z)
      (mul_nonneg hb (hf u))
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun u _ => hpoint u)
  rw [(toBalance R.pack).total_q] at hsum
  have he : (∑ u, b*f u*(Z-(10:ℝ))) = b*(Z-(10:ℝ))*Z := by
    calc
      _ = ∑ u, (b*(Z-(10:ℝ)))*f u := sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [← mul_sum,rootAtom_total]
  rw [he] at hsum
  change b/2*(Z^2-(10:ℝ)*Z) ≤ _
  nlinarith only [hsum]

theorem demand_quadratic (hb : 0 ≤ b) (hball : StarRetune134.BallCap R.host B)
    (x z : V) (hxz : x ≠ z) (hp : ¬B.Adj x z)
    (hZ : 20 ≤ WeakSector.pairZ R.host R.factor x z) :
    b*(WeakSector.pairZ R.host R.factor x z)^2/4 ≤ (toBalance R.pack).demand s(x,z) := by
  have hl := demand_lower R hb hball x z hxz hp
  have hz : 0 ≤ WeakSector.pairZ R.host R.factor x z := by
    rw [← rootAtom_total]
    exact sum_nonneg (fun u _ => rootAtom_nonneg _ _ (fun e => (R.factor_pos e).le) x z u)
  have hm := mul_nonneg (mul_nonneg hb hz) (sub_nonneg.mpr hZ)
  nlinarith only [hl,hm]

end Product
end
end Retune713
