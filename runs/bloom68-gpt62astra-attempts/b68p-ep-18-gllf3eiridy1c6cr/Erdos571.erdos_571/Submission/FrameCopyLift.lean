import Submission.Net

/-! # Lifting a copy on the branch sets to a copy of the span

The branch graph is itself a net, with one edge index per frame edge. The
realization in the host separates the anchors, branches and private interiors.
A copy on the branch graph which respects colors up to a global swap can then
use each selected frame route in forward or reverse order.
-/
namespace E571.Net.FrameCopy
open SimpleGraph Finset

variable {W : Type} {G : SimpleGraph W} {k l : ℕ}

abbrev Branch (F : Frame G k) := ↥F.left ⊕ ↥F.right

def branchNet (F : Frame G k) : Net (Branch F) ↥F.edges where
  col := Sum.elim (fun _ => false) (fun _ => true)
  src e := .inl ⟨e.val.1, (F.ends _ e.property).1⟩
  dst e := .inr ⟨e.val.2, (F.ends _ e.property).2⟩
  color_src _ := rfl
  color_dst _ := rfl
  unique := by
    intro e d h
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (Sum.inl.inj (congrArg Prod.fst h)))
      (congrArg Subtype.val (Sum.inr.inj (congrArg Prod.snd h)))

private def branchVal (F : Frame G k) : Branch F → W := Sum.elim Subtype.val Subtype.val

open scoped Classical in
private theorem branch_mem (F : Frame G k) (v : Branch F) : branchVal F v ∈ F.left ∪ F.right := by
  rcases v with x | y
  · exact mem_union_left _ x.property
  · exact mem_union_right _ y.property

private theorem branch_inj (F : Frame G k) : Function.Injective (branchVal F) := by
  refine Sum.elim_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective, ?_⟩
  intro x y h
  exact disjoint_left.mp F.disj x.property (h ▸ y.property)

private def anchorVal (F : Frame G k) : Bool → W
  | false => F.a
  | true => F.b

private theorem anchor_inj (F : Frame G k) : Function.Injective (anchorVal F) := by
  rintro (_ | _) (_ | _) h <;> first | rfl | exact (F.ab h).elim | exact (F.ab h.symm).elim

private theorem star (F : Frame G k) (v : Branch F) :
    G.Adj (anchorVal F ((branchNet F).col v)) (branchVal F v) := by
  rcases v with x | y
  · exact F.starL _ x.property
  · exact F.starR _ y.property

private def interior (F : Frame G (l+1)) (p : ↥F.edges × Fin l) : W :=
  F.route p.1 p.2.castSucc.succ

open scoped Classical in
private theorem interior_out (F : Frame G (l+1)) (p : ↥F.edges × Fin l) :
    interior F p ∉ insert F.a (insert F.b (F.left ∪ F.right)) :=
  F.outside p.1 _ (Nat.zero_lt_succ _) (Nat.succ_lt_succ p.2.isLt)

private theorem interior_inj (F : Frame G (l+1)) : Function.Injective (interior F) := by
  rintro ⟨e,i⟩ ⟨d,j⟩ h
  obtain ⟨he,hij⟩ := F.distinct e d i.castSucc.succ j.castSucc.succ
    (Nat.zero_lt_succ _) (Nat.succ_lt_succ i.isLt) (Nat.zero_lt_succ _)
    (Nat.succ_lt_succ j.isLt) h
  exact Prod.ext he (Fin.castSucc_inj.mp (Fin.succ_inj.mp hij))

private def realize (F : Frame G (l+1)) : SpanV (Branch F) ↥F.edges l → W :=
  Sum.elim (anchorVal F) (Sum.elim (branchVal F) (interior F))

private theorem realize_inj (F : Frame G (l+1)) : Function.Injective (realize F) := by
  classical
  refine Sum.elim_injective.mpr ⟨anchor_inj F,
    Sum.elim_injective.mpr ⟨branch_inj F, interior_inj F, ?_⟩, ?_⟩
  · intro v p h
    apply interior_out F p
    rw [← h]
    exact mem_insert_of_mem (mem_insert_of_mem (branch_mem F v))
  · rintro b (v | p) h
    · have hm := branch_mem F v
      change anchorVal F b = branchVal F v at h
      rw [← h] at hm
      cases b
      · exact F.aout hm
      · exact F.bout hm
    · apply interior_out F p
      change anchorVal F b = interior F p at h
      rw [← h]
      cases b <;> simp [anchorVal]

/-- Reindex the two anchors; `true` means the two sides are exchanged. -/
def switch (sw c : Bool) : Bool := if sw then !c else c

private def pos (sw : Bool) {n : ℕ} (i : Fin n) : Fin n := if sw then i.rev else i

variable {V E : Type} {N : Net V E} {F : Frame G (l+1)}

/-- Select the edge of the frame joining the images of the two endpoints. -/
private noncomputable def edgeOf (f : Copy N.graph (branchNet F).graph) (e : E) : ↥F.edges :=
  Classical.choose (f.toHom.map_adj (N.edge_adj e))

private theorem edge_spec (f : Copy N.graph (branchNet F).graph) (e : E) :
    s((branchNet F).src (edgeOf f e), (branchNet F).dst (edgeOf f e)) =
      s(f (N.src e), f (N.dst e)) :=
  Classical.choose_spec (f.toHom.map_adj (N.edge_adj e))

private theorem edge_injective (f : Copy N.graph (branchNet F).graph) :
    Function.Injective (edgeOf f) := by
  intro e d h
  apply N.edge_inj
  apply Sym2.map.injective (f := ⇑f) f.injective
  exact (edge_spec f e).symm.trans ((h ▸ edge_spec f d) :
    s((branchNet F).src (edgeOf f e), (branchNet F).dst (edgeOf f e)) = _)

/-- The edge index is unordered in `graph`, but the colors determine which
of its two ordered endpoint pairs occurs. -/
private theorem edge_ends (f : Copy N.graph (branchNet F).graph) (sw : Bool)
    (hcol : ∀ v, (branchNet F).col (f v) = switch sw (N.col v)) (e : E) :
    (f (N.src e), f (N.dst e)) = if sw then
      ((branchNet F).dst (edgeOf f e), (branchNet F).src (edgeOf f e)) else
      ((branchNet F).src (edgeOf f e), (branchNet F).dst (edgeOf f e)) := by
  have hc := hcol (N.src e)
  rw [N.color_src] at hc
  rcases Sym2.eq_iff.mp (edge_spec f e) with ⟨hs,hd⟩ | ⟨hd,hs⟩
  · rw [← hs, (branchNet F).color_src] at hc
    cases sw
    · exact Prod.ext hs.symm hd.symm
    · cases hc
  · rw [← hs, (branchNet F).color_dst] at hc
    cases sw
    · cases hc
    · exact Prod.ext hs.symm hd.symm

private noncomputable def liftMap (f : Copy N.graph (branchNet F).graph) (sw : Bool) :
    SpanV V E l → W :=
  realize F ∘ Sum.map (switch sw) (Sum.map f (Prod.map (edgeOf f) (pos sw)))

private theorem liftMap_inj (f : Copy N.graph (branchNet F).graph) (sw : Bool) :
    Function.Injective (liftMap f sw) := by
  have hc : Function.Injective (switch sw) := by cases sw <;> decide
  have hp : Function.Injective (pos sw (n := l)) := by
    cases sw
    · exact Function.injective_id
    · exact Fin.rev_injective
  exact (realize_inj F).comp (hc.sumMap (f.injective.sumMap ((edge_injective f).prodMap hp)))

private theorem lift_point (f : Copy N.graph (branchNet F).graph) (sw : Bool)
    (hcol : ∀ v, (branchNet F).col (f v) = switch sw (N.col v)) (e : E) (i : Fin (l+2)) :
    liftMap f sw (N.point l e i) = F.route (edgeOf f e) (pos sw i) := by
  have h := edge_ends f sw hcol e
  refine Fin.cases ?_ (Fin.lastCases ?_ (fun j => ?_)) i
  · change branchVal F (f (N.src e)) = F.route (edgeOf f e) (pos sw 0)
    have hs := congrArg Prod.fst h
    cases sw <;> simp [pos, F.start, F.stop] at hs ⊢ <;> rw [hs] <;> rfl
  · change liftMap f sw (N.point l e (Fin.last (l+1))) = _
    rw [point, along_last]
    change branchVal F (f (N.dst e)) = F.route (edgeOf f e) (pos sw (Fin.last (l+1)))
    have hd := congrArg Prod.snd h
    cases sw <;> simp [pos, F.start, F.stop] at hd ⊢ <;> rw [hd] <;> rfl
  · rw [point, along_mid]
    change F.route (edgeOf f e) (pos sw j).castSucc.succ = F.route (edgeOf f e) (pos sw j.castSucc.succ)
    cases sw <;> simp [pos, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]

/-- A branch copy that respects sides up to a global swap lifts to a copy
using the corresponding anchors and the (possibly reversed) frame routes. -/
noncomputable def liftCopy (f : Copy N.graph (branchNet F).graph) (sw : Bool)
    (hcol : ∀ v, (branchNet F).col (f v) = switch sw (N.col v)) : Copy (N.span l) G := by
  refine ⟨⟨liftMap f sw, ?_⟩, liftMap_inj f sw⟩
  have hstar (v : V) : G.Adj (liftMap f sw (.inl (N.col v))) (liftMap f sw (.inr (.inl v))) := by
    change G.Adj (anchorVal F (switch sw (N.col v))) (branchVal F (f v))
    rw [← hcol v]
    exact star F (f v)
  have hstep (e : E) (i : Fin (l+1)) :
      G.Adj (liftMap f sw (N.point l e i.castSucc)) (liftMap f sw (N.point l e i.succ)) := by
    rw [lift_point f sw hcol, lift_point f sw hcol]
    cases sw
    · exact F.walk (edgeOf f e) i
    · simpa [pos, Fin.rev_castSucc, Fin.rev_succ] using (F.walk (edgeOf f e) i.rev).symm
  rintro x y ⟨_, (⟨v,rfl,rfl⟩ | ⟨e,i,rfl,rfl⟩) | (⟨v,rfl,rfl⟩ | ⟨e,i,rfl,rfl⟩)⟩
  · exact hstar v
  · exact hstep e i
  · exact (hstar v).symm
  · exact (hstep e i).symm

end E571.Net.FrameCopy
