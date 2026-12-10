import Submission.ShearDirections

/-! # Finite alternative in a prepared sheared unit window

Includes the whole-run spill configuration: slopes and tag densities
are independent of the length of the tangent run preparing the window. -/
namespace Erdos104.PreparedAlternative
open Finset StarLock StrictSpokes ShearWindows FixedSpokes SamePivot ShearDirections
attribute [local instance] Classical.decEq Classical.propDecidable
noncomputable section
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)

def Tags (Γ : Type*) [LinearOrderedCommGroupWithZero Γ] (M:Finset I) (a:I→A) (b:I→B) (c:I→C) : Prop :=
  ∃u:A→Additive Γˣ,∃t:B→Additive Γˣ,∃w:C→Additive Γˣ,
    Set.InjOn u (M.image a) ∧ Set.InjOn t (M.image b) ∧ Set.InjOn w (M.image c) ∧
    ∀e∈M,u (a e)+t (b e)+w (c e)=0

lemma Tags.swap {M:Finset I} {a:I→A} {b:I→B} {c:I→C} (d:Tags Γ M a b c) : Tags Γ M a c b := by
  obtain ⟨u,t,w,hu,ht,hw,eq⟩ := d
  exact ⟨u,w,t,hu,hw,ht,fun e he ↦ by rw [add_right_comm]; exact eq _ he⟩

def Yield (D n cut:ℕ) (E:Finset I) (a:I→A) (b:I→B) (c:I→C) : Prop :=
  ∃M⊆E,(cut^2<D*M.card ∧ (TagLock.width M a b c)^2≤D*M.card ∧ Transverse v M a b c) ∨
       (n^2≤D*(cut+1)^3*M.card ∧ Tags Γ M a b c)

lemma Yield.mono {D D' n h:ℕ} {E S:Finset I} {a:I→A} {b:I→B} {c:I→C} (r:Yield v D n h S a b c)
    (hz:S⊆E) (hD:D≤D') : Yield v D' n h E a b c := by
  obtain ⟨M,hM,⟨g,f,t⟩|⟨g,t⟩⟩ := r
  · exact ⟨M,hM.trans hz,Or.inl ⟨g.trans_le (Nat.mul_le_mul_right _ hD),f.trans (Nat.mul_le_mul_right _ hD),t⟩⟩
  · exact ⟨M,hM.trans hz,Or.inr ⟨g.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD)),t⟩⟩

lemma Yield.swap {D n h:ℕ} {E:Finset I} {a:I→A} {b:I→B} {c:I→C} (r:Yield v D n h E a b c) : Yield v D n h E a c b := by
  obtain ⟨M,hM,⟨g,f,t⟩|⟨g,t⟩⟩ := r
  · exact ⟨M,hM,Or.inl ⟨g,by simpa only [TagLock.width,max_comm (a:=(M.image c).card) (b:=(M.image b).card)] using f,t.swap v⟩⟩
  · exact ⟨M,hM,Or.inr ⟨g,t.swap⟩⟩

def lockCost (k J:ℕ) := J*(2*((16*k*J)^3*(16*k*J+1)^2))
def yieldCost (k J:ℕ) := (6*k*lockCost k J)^2+lockCost k J*2

/-- Untyped labels as in sorted mixed frameworks. Preparation uses only
actual incidences, pole displacements and coordinate bounds, no conditional
prefix-split data. The fixed-scale alternative already has unary transverse
residue slopes at *all* prefixes. -/
theorem main [IsAlgClosed F] [NeZero (2:Residue v)] [Fintype A] [Fintype B] [Fintype C]
    (E:Finset I) (a:I→A) (b:I→B) (c:I→C) (pa:A→F×F) (pb:B→F×F) (pc:C→F×F) (q:I→F×F)
    (s H o y:F) (D:Γ) {k J n:ℕ} (hk:0<k) (hJ:0<J) (hn:8*k*J≤n) (hd:n^2≤J*E.card)
    (hA:Fintype.card A≤n) (hB:Fintype.card B≤n) (hC:Fintype.card C≤n)
    (ab:Cap E a b k) (cb:Cap E c b k) (ac:Cap E a c k) (inj:Set.InjOn q (E:Set I))
    (hD:D≤1) (hs:v (s-o)=1) (marks:∀e∈E,Mark v s H o y D (pa (a e)) (pb (b e)) (pc (c e)) (q e))
    (small:∀e∈E,v ((pb (b e)).1-s)<1) (cut:ℕ) : Yield v (yieldCost k J) n cut E a b c := by
  classical
  have nn : 0<n := (show 0<8*k*J by positivity).trans_le hn
  obtain ⟨t,ht,lo,hi⟩ := mesh hk hJ hn
  have dg := density_deg b hJ hd ((card_le_univ _).trans hB) lo
  obtain ⟨S,hS,sz,minstar⟩ := trim_low E b _ dg
  have h0 := (dnonempty nn hd).card_pos
  obtain ⟨ua,uc,M,hM,keep,reln⟩ := lock v S a b c pa pb pc q s H o y D hD hs (card_pos.mp (by omega)) hk ht
    (cap_subset hS ab) (cap_subset hS cb) ((card_le_univ _).trans (hA.trans hi)) ((card_le_univ _).trans (hC.trans hi))
    minstar (inj.mono (coe_subset.mpr hS)) (fun e he ↦ marks e (hS he))
  have ME := hM.trans hS
  let L := lockCost k J
  let ub (j:B) := v ((pb j).1-s)
  have mden : n^2≤L*M.card := hd.trans ((Nat.mul_le_mul_left J (sz.trans (Nat.mul_le_mul_left 2 keep))).trans_eq (by dsimp [L,lockCost]; ring))
  let U i := addTag (ua i)
  let V j := addTag (ub j)
  let W k := -addTag (uc k)
  have ub0 {e} (he:e∈M) : 0<ub (b e) := by
    have hr := reln e he
    by_contra! h
    have heq := le_antisymm h zero_le; change v ((pb (b e)).1-s)=0 at heq
    exact hr.2.1.ne' (hr.2.2.trans (by rw [heq,zero_mul]))
  have eq (e) (he:e∈M) : U (a e)+V (b e)+W (c e)=0 := by
    have hr := reln e he
    have E0 : U (a e)+V (b e)=addTag (uc (c e)) := by
      apply Additive.toMul.injective; apply Units.ext
      change (((addTag (ua (a e))).toMul*(addTag (ub (b e))).toMul : Γˣ):Γ) = _
      rw [Units.val_mul,addTag_coe hr.1,addTag_coe (ub0 he),addTag_coe hr.2.1]
      exact (mul_comm ..).trans hr.2.2.symm
    rw [E0]; exact add_neg_cancel _
  have Lpos : 0<L := by dsimp [L,lockCost]; positivity
  obtain ⟨G,hG,hh|hh⟩ := TagLock.lock_or_injective M a b c U V W (fun e ↦ ub (b e)) hk Lpos hA hB hC mden
    (gauge_cap (cap_subset ME ab)) (gauge_cap (cap_swap (cap_subset ME cb))) (gauge_cap (cap_swap (cap_subset ME ac))) eq
    (fun e he f hf _ hz ↦ (addTag_coe (ub0 he)).symm.trans ((congrArg (fun t:Additive Γˣ ↦ (t.toMul:Γ)) hz).trans (addTag_coe (ub0 hf)))) cut
  · obtain ⟨g,hg,R,lev⟩ := hh
    have Gne : G.Nonempty := by by_contra h; rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at g; omega
    obtain ⟨e,he⟩ := Gne
    let μ := (pb (b e)).1-s
    have hm : μ≠0 := v.pos_iff.mp (ub0 (hG he))
    have hw := ShearDirections.prepared v G a b c pa pb pc q s H o y μ D hD hs hm (small _ (ME (hG he)))
      (inj.mono (coe_subset.mpr (hG.trans ME))) (fun j hj ↦ marks j (ME (hG hj)))
      (fun j hj ↦ (lev j hj).trans (lev e he).symm)
    exact ⟨G,hG.trans ME,Or.inl ⟨g.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
      hg.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),hw⟩⟩
  · obtain ⟨g,hU,hV,hW⟩ := hh
    refine ⟨G,hG.trans ME,Or.inr ⟨g.trans (Nat.mul_le_mul_right _ ?_),U,V,W,hU,hV,hW,fun e he ↦ eq e (hG he)⟩⟩
    change L*(2*_ )≤(_+L*2)*_
    rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

end
end Erdos104.PreparedAlternative
