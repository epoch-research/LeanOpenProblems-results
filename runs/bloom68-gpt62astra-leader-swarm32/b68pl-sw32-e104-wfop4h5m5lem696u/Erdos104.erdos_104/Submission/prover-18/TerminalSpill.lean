import Submission.ParabolicTransverse

/-! # One-exit geometry at a terminal tangent child

The entire family of one-endpoint spills is bounded using a single
chart and reference site. No estimate is multiplied by chain length. -/
namespace Erdos104.TerminalSpill
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows ShearDirections SameProfile
open ParabolicScale ParabolicChart ParabolicFiber TangentTight PreparedAlternative StarLock
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)
variable (P:Family I A B C F)

lemma opp_unit {r o:F} (hu:v (r-o)=1) : v ((2*o-r)-o)=1 := by
  rw [show (2*o-r)-o= -(r-o) by ring,v.map_neg,hu]

/-- A single old mark carrying both surviving opposite labels may be
outside the retained subtree. Its actual center is still in the terminal
strict parabolic box, even if its first escape was arbitrarily earlier. -/
theorem envelope [IsAlgClosed F] (E L:Finset I) (root:L⊆E) (D:Γ) (tight:Tight v P L D)
    (t:I) (ht:t∈L) (hd:D≤1) (r o y:F) (hu:v (r-o)=1) (marks:∀e∈E,Opp v P r o y e)
    {e:I} (he:e∈E) (pinA:Persists P.a L e) (pinC:Persists P.c L e) :
    v (P.z e-P.z t)<D ∧ v (rawY (P.bz t) (P.q e)-rawY (P.bz t) (P.q t))<D^2 := by
  obtain ⟨i,hi,ai⟩ := pinA; obtain ⟨j,hj,cj⟩ := pinC
  have m := marks e he; have mt := marks t (root ht)
  have mi := marks i (root hi); have mj := marks j (root hj)
  have hs := first_unit v hu mt.bnear mt.znear
  have hcj := first_unit v (opp_unit v hu) mj.cnear mj.znear
  have X := cross_of_scales v mi.ha mj.hc mi.ra hcj (in_ball' v mi.znear mj.znear) (in_ball' v mi.wnear mj.wnear).le
  have hflat : v (P.cz j+P.bz t-2*P.z t)<D := by
    rw [show P.cz j+P.bz t-2*P.z t=P.cz j-(2*P.z t-P.bz t) by ring]
    exact tight.mix j hj t ht t ht
  have T := X.envelope v (P.bz t) 0 (P.z t) (rawY (P.bz t) (P.q t)) hd (tight.z i hi t ht) (tight.z j hj t ht) hs
    (first_unit v (opp_unit v hu) mj.cnear mt.znear) (Or.inr hflat) (ai ▸ m.ha) (cj ▸ m.hc)
    (by rw [v.map_sub_swap]; exact ai ▸ m.ra) (tight.yB t ht i hi t ht) (tight.yB t ht j hj t ht)
  exact T

/-- The first disagreement leaves the nonsurviving pole at distance at
least D. The surviving site stays much flatter, by the tangent sum of the
terminal retained poles. This prepares the mark for coordinate-slot locking. -/
theorem prepare [IsAlgClosed F] [NeZero (2:Residue v)] (E L:Finset I) (root:L⊆E) (D:Γ) (tight:Tight v P L D)
    (t:I) (ht:t∈L) (hd:D≤1) (r o y:F) (hu:v (r-o)=1) (marks:∀e∈E,Opp v P r o y e)
    {e:I} (he:e∈E) (pinA:Persists P.a L e) (pinC:Persists P.c L e) (escape:D≤v (P.bz e-P.bz t)) :
    Mark v (P.bz t) 0 (P.z t) (rawY (P.bz t) (P.q t)) D (P.pa (P.a e)) (P.pb (P.b e)) (P.pc (P.c e)) (P.q e) := by
  have box := envelope v P E L root D tight t ht hd r o y hu marks he pinA pinC
  have m := marks e he; have mt := marks t (root ht)
  have hb := first_unit v hu m.bnear mt.znear; have hc := first_unit v (opp_unit v hu) m.cnear mt.znear
  have sameB := bias v (first_unit v hu mt.bnear mt.znear) (by simp : v (P.bz t-P.bz t)<1) (in_ball' v m.bnear mt.bnear)
  have ht2 : D^2≤D := by simpa only [pow_two,one_mul] using mul_le_mul' hd (le_refl D)
  refine ⟨m.ha,m.hb,m.hc,m.ra,hb,hc,sameB,Or.inr ⟨?_,escape⟩,box.1,box.2.trans_le ht2⟩
  obtain ⟨j,hj,cj⟩ := pinC
  have eq : P.cz e=P.cz j := congrArg (fun q ↦ (P.pc q).1) cj
  change v (P.cz e+P.bz t-2*P.z t)<D; rw [eq,show P.cz j+P.bz t-2*P.z t=P.cz j-(2*P.z t-P.bz t) by ring]
  exact tight.mix j hj t ht t ht

/-- Uniform finite obstruction to a dense *entire* one-exit family at
one terminal tangent box. Assumptions on its exit times are just `escape`,
independently of how many times were visited. A C-only spill uses `P.flip`.
The transfer applies unchanged if `L` is a descendant of the last parabolic
child with subsequent height cuts only. -/
theorem entire [IsAlgClosed F] [NeZero (2:Residue v)] [Fintype A] [Fintype B] [Fintype C]
    (E L S:Finset I) (root:L⊆E) (trueMarks:S⊆E) (D:Γ) (tight:Tight v P L D) (t:I) (ht:t∈L) (hd:D≤1)
    (r o y:F) (hu:v (r-o)=1) (marks:∀e∈E,Opp v P r o y e) (keep:∀e∈S,Persists P.a L e ∧ Persists P.c L e)
    (escape:∀e∈S,D≤v (P.bz e-P.bz t)) {k J n:ℕ} (hk:0<k) (hJ:0<J) (hn:8*k*J≤n) (den:n^2≤J*S.card)
    (ha:Fintype.card A≤n) (hb:Fintype.card B≤n) (hc:Fintype.card C≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) (inj:Set.InjOn P.q (E:Set I)) (cut:ℕ) :
    Yield v (yieldCost k J) n cut S P.a P.b P.c := by
  have mt := marks t (root ht)
  exact PreparedAlternative.main v S P.a P.b P.c P.pa P.pb P.pc P.q (P.bz t) 0 (P.z t) (rawY (P.bz t) (P.q t)) D
    hk hJ hn den ha hb hc (cap_subset trueMarks ab) (cap_subset trueMarks cb) (cap_subset trueMarks ac)
    (inj.mono (coe_subset.mpr trueMarks)) hd (first_unit v hu mt.bnear mt.znear)
    (fun e he ↦ prepare v P E L root D tight t ht hd r o y hu marks (trueMarks he) (keep e he).1 (keep e he).2 (escape e he))
    (fun e he ↦ in_ball' v (marks e (trueMarks he)).bnear mt.bnear) cut

end Erdos104.TerminalSpill
