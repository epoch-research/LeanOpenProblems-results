import Submission.UpperInterface
import Submission.RoutesContain

namespace Erdos571.Lift
open Finset SimpleGraph Fintype

private lemma walk_const {V B : Type} {G : SimpleGraph V} {m : V → B}
    (hc : ∀ {u v}, G.Adj u v → m u = m v) {u v : V} (p : G.Walk u v) : m u = m v := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (hc e).trans ih

/-- On a connected graph, two Boolean proper colorings differ by one global permutation. -/
private lemma align_color {W : Type} (G : SimpleGraph W) (hc : G.Connected)
    (r s : W → Bool) (hr : ∀ {u v}, G.Adj u v → r u ≠ r v)
    (hs : ∀ {u v}, G.Adj u v → s u ≠ s v) : ∃ c : Bool ↪ Bool, ∀ w, c (r w) = s w := by
  obtain ⟨w₀⟩ := hc.nonempty
  let diff (v : W) := (r v).xor (s v)
  have hd {u v} (h : G.Adj u v) : diff u = diff v := by
    have step (a b c d : Bool) : a ≠ b → c ≠ d → a.xor c = b.xor d := by decide +revert
    exact step _ _ _ _ (hr h) (hs h)
  have hw (w : W) : diff w₀ = diff w := by
    obtain ⟨p⟩ := hc.preconnected w₀ w
    exact walk_const hd p
  let c : Bool ↪ Bool := ⟨fun b => b.xor (diff w₀), by
    intro a b
    exact (show ∀ x a b : Bool, a.xor x = b.xor x → a = b by decide) _ _ _⟩
  refine ⟨c, fun w => ?_⟩
  change (r w).xor (diff w₀) = s w
  rw [hw w]
  exact (show ∀ a b : Bool, a.xor (a.xor b) = b by decide) _ _

namespace Cloud
variable {V W E : Type} {G : SimpleGraph V} {k : ℕ}
open Classical in
private abbrev CV (Z : Cloud G k) := ↥(Z.X ∪ Z.Y)

open Classical in
private def aux (Z : Cloud G k) : SimpleGraph (CV Z) where
  Adj x y := (x.val,y.val) ∈ Z.edges ∨ (y.val,x.val) ∈ Z.edges
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> exact disjoint_left.mp Z.xy (Z.ends _ h).1 (Z.ends _ h).2⟩

open Classical in
private theorem edgeCount (Z : Cloud G k) : Z.edges.card ≤ (aux Z).edgeFinset.card := by
  let left (e : ↥Z.edges) : CV Z := ⟨e.val.1,mem_union_left _ (Z.ends _ e.property).1⟩
  let right (e : ↥Z.edges) : CV Z := ⟨e.val.2,mem_union_right _ (Z.ends _ e.property).2⟩
  let f (e : ↥Z.edges) : ↥(aux Z).edgeFinset := ⟨s(left e,right e), mem_edgeFinset.mpr
    (((aux Z).mem_edgeSet).mpr (Or.inl e.property))⟩
  have hf : Function.Injective f := by
    intro e e' heq
    have hh : s(left e,right e) = s(left e',right e') := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hh with ⟨h₁,h₂⟩ | ⟨hs,_⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
    · have hh : e.val.1 = e'.val.2 := congrArg Subtype.val hs
      exact (disjoint_left.mp Z.xy (Z.ends _ e.property).1 (hh ▸ (Z.ends _ e'.property).2)).elim
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hf

open Classical in
private noncomputable def side' (Z : Cloud G k) (u : CV Z) : Bool := decide (u.val ∈ Z.Y)

open Classical in
private theorem sideX (Z : Cloud G k) {x : CV Z} (hx : x.val ∈ Z.X) : side' Z x = false :=
  decide_eq_false (fun h => disjoint_left.mp Z.xy hx h)

open Classical in
private theorem sideY (Z : Cloud G k) {x : CV Z} (hx : x.val ∈ Z.Y) : side' Z x = true :=
  decide_eq_true hx

open Classical in
private def revRow (p : Row V k) : Row V k := fun i => p i.rev

open Classical in
private theorem path_revRow {p : Row V k} (hp : Row.isPath G p) : Row.isPath G (revRow p) :=
  ⟨fun i => by simpa [revRow, Fin.rev_castSucc,Fin.rev_succ] using (hp.1 i.rev).symm,
   hp.2.comp Fin.rev_injective⟩

open Classical in
private theorem inner_revRow (p : Row V k) : (revRow p).inner = p.inner := by
  have sub (p : Row V k) : (revRow p).inner ⊆ p.inner := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨i.rev,mem_filter.mpr ⟨mem_univ _, by
      simp only [Fin.val_rev]; omega⟩,rfl⟩
  refine Subset.antisymm (sub p) ?_
  have hr : revRow (revRow p) = p := by funext i; exact congrArg p (Fin.rev_rev i)
  simpa only [hr] using sub (revRow p)

open Classical in
private theorem baseDiff (l r : E → W) (side : W → Bool)
    (hl : ∀ e, side (l e) = false) (hr : ∀ e, side (r e) = true) :
    ∀ {u v}, (base l r).Adj u v → side u ≠ side v := by
  intro u v h
  obtain ⟨⟨e, he⟩, _⟩ := (fromEdgeSet_adj _).mp h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hl, hr]

open Classical in
private theorem copy_routes (Z : Cloud G k) (l r : E → W) (side : W → Bool)
    (hl : ∀ e, side (l e) = false) (hr : ∀ e, side (r e) = true)
    (hinj : Function.Injective (fun e => s(l e,r e))) (hconn : (base l r).Connected)
    (f : Copy (base l r) (aux Z)) : Nonempty (Routes G l r side k) := by
  let b : W ↪ V := f.toEmbedding.trans (.subtype _)
  let col (w : W) := side' Z (f w)
  have hcol {w z : W} (h : (base l r).Adj w z) : col w ≠ col z := by
    rcases f.toHom.map_rel' h with h | h
    · rw [show col w = false from sideX Z (Z.ends _ h).1,
        show col z = true from sideY Z (Z.ends _ h).2]; decide
    · rw [show col z = false from sideX Z (Z.ends _ h).1,
        show col w = true from sideY Z (Z.ends _ h).2]; decide
  obtain ⟨c,hc⟩ := align_color (base l r) hconn side col (baseDiff l r side hl hr) hcol
  let a := c.trans Z.a
  have hab (d : Bool) (w : W) : a d ≠ b w := by
    intro he
    have hw : b w ∈ Z.X ∪ Z.Y := (f w).property
    rcases mem_union.mp hw with h | h
    · exact Z.ax (c d) (he ▸ h)
    · exact Z.ay (c d) (he ▸ h)
  have hsp (w : W) : G.Adj (a (side w)) (b w) := by
    change G.Adj (Z.a (c (side w))) (b w)
    rw [hc w]
    rcases mem_union.mp (f w).property with h | h
    · rw [show col w = false from sideX Z h]; exact Z.sx _ h
    · rw [show col w = true from sideY Z h]; exact Z.sy _ h
  have hadj (e : E) : (base l r).Adj (l e) (r e) :=
    (fromEdgeSet_adj _).mpr ⟨⟨e,rfl⟩,by intro he; simpa [he,hr] using hl e⟩
  have parts (e : E) : ∃ (q : ↥Z.edges) (p : Row V k),
      s(q.val.1,q.val.2) = s(b (l e),b (r e)) ∧ Row.isPath G p ∧
      p.first = b (l e) ∧ p.last = b (r e) ∧ p.inner = (Z.p q).inner := by
    rcases f.toHom.map_rel' (hadj e) with h | h
    · let q : ↥Z.edges := ⟨_, h⟩
      exact ⟨q,Z.p q,rfl,Z.walk q,Z.left q,Z.right q,rfl⟩
    · let q : ↥Z.edges := ⟨_, h⟩
      exact ⟨q,revRow (Z.p q),Sym2.eq_swap,path_revRow (Z.walk q),
        by change Z.p q (Fin.rev 0) = q.val.2; rw [Fin.rev_zero]; exact Z.right q,
        by change Z.p q (Fin.last k).rev = q.val.1; rw [Fin.rev_last]; exact Z.left q,inner_revRow _⟩
  choose q p hpair hwalk hleft hright hin using parts
  have hq : Function.Injective q := by
    intro e e' he
    apply hinj
    have h := (hpair e).symm.trans ((congrArg (fun z : ↥Z.edges => s(z.val.1,z.val.2)) he).trans (hpair e'))
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Sym2.eq_iff.mpr (.inl ⟨b.injective h₁,b.injective h₂⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨b.injective h₁,b.injective h₂⟩)
  refine ⟨⟨a,b,hab,hsp,p,hwalk,hleft,hright,?_,?_,?_⟩⟩
  · intro e d; rw [hin]; exact Z.ia _ _
  · intro e w; rw [hin]
    rcases mem_union.mp (f w).property with h | h
    · exact disjoint_left.mp (Z.ix _) h
    · exact disjoint_left.mp (Z.iy _) h
  · intro e e' h; rw [hin,hin]; exact Z.ii _ _ (fun he => h (hq he))

open Classical in
/-- In the absence of routes, the endpoint graph of the cloud is base-free. -/
theorem bound (Z : Cloud G k) (l r : E → W) (side : W → Bool)
    (hl : ∀ e, side (l e) = false) (hr : ∀ e, side (r e) = true)
    (hinj : Function.Injective (fun e => s(l e,r e))) (hconn : (base l r).Connected)
    (hn : ¬ Nonempty (Routes G l r side k)) :
    Z.edges.card ≤ extremalNumber (Z.X.card + Z.Y.card) (base l r) := by
  have hf : (base l r).Free (aux Z) := fun ⟨f⟩ => hn (copy_routes Z l r side hl hr hinj hconn f)
  simpa only [CV, Fintype.card_coe,card_union_of_disjoint Z.xy] using
    (edgeCount Z).trans (card_edgeFinset_le_extremalNumber hf)

end Cloud
end Erdos571.Lift
