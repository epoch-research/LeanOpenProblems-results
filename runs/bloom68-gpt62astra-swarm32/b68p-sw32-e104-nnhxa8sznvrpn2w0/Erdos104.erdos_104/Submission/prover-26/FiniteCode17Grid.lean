import Submission.FiniteCode17Counts

/-!
# Building a torus array from finite ranked sites

The finite site type can be a subtype of the ordinary `(Fin m)²` square or any type with
an injective rank map into it. The constructor transports the permutation by conjugation
on **all** slots, leaves the point data unchanged and preserves ordinary rank distances,
slot counts, and every positive return time. No geometric sorting is done here.
-/

open Finset Function
open scoped Classical

namespace Erdos104.Stationary

namespace Torus

abbrev Square (m : ℕ) := Fin m × Fin m

def rankVec {m : ℕ} (v : Square m) : Grid := (v.1.val, v.2.val)

def squareEquiv (m : ℕ) [NeZero m] : Square m ≃ Torus m where
  toFun v := ((v.1.val : ZMod m),(v.2.val : ZMod m))
  invFun t := (⟨t.1.val,t.1.val_lt⟩,⟨t.2.val,t.2.val_lt⟩)
  left_inv v := Prod.ext (Fin.ext (ZMod.val_natCast_of_lt v.1.isLt)) (Fin.ext (ZMod.val_natCast_of_lt v.2.isLt))
  right_inv t := Prod.ext (ZMod.natCast_zmod_val t.1) (ZMod.natCast_zmod_val t.2)

@[simp] theorem rep_squareEquiv {m : ℕ} [NeZero m] (v : Square m) : rep (squareEquiv m v) = rankVec v := by
  simp only [squareEquiv, Equiv.coe_fn_mk, rep, rankVec, ZMod.val_natCast_of_lt v.1.isLt, ZMod.val_natCast_of_lt v.2.isLt]

end Torus

/-- Ordinary finite data on sites indexed by `I`, already ranked. -/
structure RankedSites (I : Type*) (m : ℕ) where
  rank : I ↪ Torus.Square m
  center : I → ℝ × ℝ
  label : I × Role → ℝ × ℝ
  perm : Equiv.Perm (I × Role)
  label_perm : ∀ s, label (perm s) = label s

namespace RankedSites

variable {I : Type*} {m : ℕ}

/-- Ready-made input for a subset of the ordinary square. -/
def onFinset (U : Finset (Torus.Square m)) (q : ↥U → ℝ × ℝ) (p : ↥U × Role → ℝ × ℝ)
    (e : Equiv.Perm (↥U × Role)) (he : ∀ s, p (e s) = p s) : RankedSites ↥U m :=
  ⟨Embedding.subtype _, q, p, e, he⟩

variable [NeZero m] [Fintype I] (B : RankedSites I m)

def torusRank : I ↪ Torus m := B.rank.trans (Torus.squareEquiv m).toEmbedding

def roots : Finset (Torus m) := univ.map B.torusRank

noncomputable def siteEquiv : I ≃ ↥B.roots :=
  (Equiv.subtypeUnivEquiv (fun i : I => mem_univ i)).symm.trans (Finset.equivMap B.torusRank univ)

@[simp] theorem siteEquiv_val (i : I) : (B.siteEquiv i).val = Torus.squareEquiv m (B.rank i) := rfl

noncomputable def slotEquiv : (I × Role) ≃ (↥B.roots × Role) := B.siteEquiv.prodCongr (Equiv.refl Role)

@[simp] theorem slotEquiv_mk (u : I) (i : Role) : B.slotEquiv (u,i) = (B.siteEquiv u,i) := rfl

@[simp] theorem slotEquiv_fst (a : I × Role) : (B.slotEquiv a).1 = B.siteEquiv a.1 := rfl

@[simp] theorem slotEquiv_snd (a : I × Role) : (B.slotEquiv a).2 = a.2 := rfl

end RankedSites

namespace FiniteArray

open Torus
variable {I : Type*} {m : ℕ} [NeZero m] [Fintype I] (B : RankedSites I m)

/-- Bridge to the stationary encoder. `B.rank` is the only grid-specific input. -/
noncomputable def ofRank : FiniteArray m where
  occupied := B.roots
  center := B.center ∘ B.siteEquiv.symm
  label := B.label ∘ B.slotEquiv.symm
  perm := B.slotEquiv.permCongr B.perm
  label_perm s := by simp [B.label_perm]

@[simp] theorem ofRank_card : (ofRank B).occupied.card = Fintype.card I := by simp [ofRank,RankedSites.roots]

@[simp] theorem ofRank_center (u : I) : (ofRank B).center (B.siteEquiv u) = B.center u := by simp [ofRank]

@[simp] theorem ofRank_label (s : I × Role) : (ofRank B).label (B.slotEquiv s) = B.label s := by simp [ofRank]

@[simp] theorem ofRank_perm (s : I × Role) : (ofRank B).perm (B.slotEquiv s) = B.slotEquiv (B.perm s) := by
  change B.slotEquiv (B.perm (B.slotEquiv.symm (B.slotEquiv s))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem ofRank_pow (n : ℕ) (s : I × Role) :
    ((ofRank B).perm^n) (B.slotEquiv s) = B.slotEquiv ((B.perm^n) s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ']
    change (ofRank B).perm (((ofRank B).perm^n) (B.slotEquiv s)) = B.slotEquiv (B.perm ((B.perm^n) s))
    rw [ih, ofRank_perm]

@[simp] theorem ofRank_jump (s : I × Role) : (ofRank B).jump (B.slotEquiv s) =
    rankVec (B.rank (B.perm s).1) - rankVec (B.rank s.1) := by simp [jump]

/-- An ordinary positive return in `[1,k]`, not merely coincidence of point labels. -/
theorem ofRank_returnsWithin (k : ℕ) (s : I × Role) : (ofRank B).ReturnsWithin k (B.slotEquiv s) ↔
    ∃ t ∈ Finset.Icc 1 k, (B.perm^t) s = s := by
  simp only [ReturnsWithin,ofRank_pow]
  exact exists_congr fun _ => and_congr_right fun _ => B.slotEquiv.apply_eq_iff_eq

theorem ofRank_shortSlots_card (k : ℕ) : ((ofRank B).shortSlots k).card =
    (univ.filter fun s : I × Role => ∃ t ∈ Finset.Icc 1 k, (B.perm ^ t) s = s).card := by
  symm
  apply card_bij (fun s _ => B.slotEquiv s)
  · intro s hs
    simp only [mem_filter,mem_univ,true_and] at hs
    exact ((ofRank B).mem_shortSlots ..).2 ((ofRank_returnsWithin ..).2 hs)
  · intro _ _ _ _ he; exact B.slotEquiv.injective he
  · intro s hs
    obtain ⟨a,rfl⟩ := B.slotEquiv.surjective s
    refine ⟨a,?_,rfl⟩
    simp only [mem_filter,mem_univ,true_and]
    exact (ofRank_returnsWithin ..).1 (((ofRank B).mem_shortSlots ..).1 hs)

/-- Reindex any jump sum directly on the input site type, with no boundary correction. -/
theorem ofRank_sum_jump {M : Type*} [AddCommMonoid M] (w : Grid → M) :
    ∑ s : (ofRank B).FSlot, w ((ofRank B).jump s) =
      ∑ a : I × Role, w (rankVec (B.rank (B.perm a).1) - rankVec (B.rank a.1)) := by
  symm
  exact Fintype.sum_equiv B.slotEquiv _ _ (fun s => by simp)

theorem natAbs_rank_sub (a b : ℕ) : ((b : ℤ) - (a : ℤ)).natAbs = Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h, ← Int.ofNat_sub h, Int.natAbs_natCast]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, ← Int.natAbs_neg, neg_sub, ← Int.ofNat_sub h, Int.natAbs_natCast]

/-- L¹ cost in precisely the two ordinary `Nat.dist` rank coordinates. -/
theorem ofRank_manhattan :
    ∑ s : (ofRank B).FSlot, (((ofRank B).jump s).1.natAbs + ((ofRank B).jump s).2.natAbs) =
    ∑ a : I × Role, (Nat.dist (B.rank a.1).1.val (B.rank (B.perm a).1).1.val +
      Nat.dist (B.rank a.1).2.val (B.rank (B.perm a).1).2.val) := by
  rw [ofRank_sum_jump B (fun d => d.1.natAbs + d.2.natAbs)]
  simp [rankVec,natAbs_rank_sub]

end FiniteArray
end Erdos104.Stationary
