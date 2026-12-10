import Submission.TransformPattern
import Submission.TransformWeb

/-! # Lifting a placed pattern along a web

Only the private vertices need a specified side for the new hub edges. Every
old vertex (even an isolated root) must avoid the hubs and all path interiors;
placing all of them at terminals guarantees this. Use `Web.flip` to lift a
placement in the opposite orientation. -/
namespace Erdos571.Work
open SimpleGraph Function Finset Pattern.Stretch
variable {U : Type} {G : SimpleGraph U} {k : ℕ}

namespace Web

/-- An oriented terminal embedding, with a weaker side requirement for roots. -/
structure Placement (w : Web G k) (P : Pattern) (t : ℕ) where
  vertex : P.V t ↪ U
  mem_terminals : ∀ v, vertex v ∈ w.terminals
  private_side : ∀ (j : Fin t) (a : P.A), vertex (.inr (j,a)) ∈ w.side (P.color (.inr a))
  edge_mem : ∀ (j : Fin t) (i : P.E), (vertex (P.loc j (P.x i)), vertex (P.loc j (P.y i))) ∈ w.pairs

namespace Placement
variable {w : Web G k} {P : Pattern} {t : ℕ} (f : w.Placement P t)

/-- Distinct located old edges demand distinct representative paths. -/
def pair (z : Fin t × P.E) : ↥w.pairs :=
  ⟨(f.vertex (P.loc z.1 (P.x z.2)), f.vertex (P.loc z.1 (P.y z.2))), f.edge_mem ..⟩

theorem pair_injective : Injective f.pair := by
  intro z z' h
  apply P.locEdge_injective t
  exact Prod.ext (f.vertex.injective (congrArg (fun a : ↥w.pairs => a.val.1) h))
    (f.vertex.injective (congrArg (fun a : ↥w.pairs => a.val.2) h))

def interior (z : (Fin t × P.E) × Fin k) := (w.paths (f.pair z.1)).mid z.2

private lemma interior_inj : Injective f.interior := by
  intro z z' h
  have he : (f.pair z.1,z.2) = (f.pair z'.1,z'.2) := w.privateMid h
  have hm := congrArg Prod.snd he
  exact Prod.ext (f.pair_injective (congrArg Prod.fst he)) hm

/-- Images of the old vertices, hubs, and private interiors. -/
def liftVertex : (P.transform k).V t → U :=
  Sum.elim f.vertex (Sum.elim w.atHub f.interior) ∘ layout P t k

theorem liftVertex_injective : Injective f.liftVertex := by
  apply Injective.comp _ (layout P t k).injective
  refine f.vertex.injective.sumElim (w.atHub_injective.sumElim f.interior_inj ?_) ?_
  · intro b z; exact (w.mid_ne_hub _ _ b).symm
  · rintro a (b|z)
    · exact w.terminal_ne_hub (f.mem_terminals a) b
    · exact (w.mid_ne_terminal _ _ (f.mem_terminals a)).symm

@[simp] theorem liftVertex_old (v : P.V t) : f.liftVertex (oldVertex P v) = f.vertex v := by
  cases v <;> rfl

/-- The located subdivision is mapped point-for-point onto its own chain. -/
theorem liftVertex_node (j : Fin t) (i : P.E) (p : Fin (k+2)) :
    f.liftVertex ((P.transform k).loc j (node i p)) = (w.paths (f.pair (j,i))).pt p := by
  rcases point_cases p with rfl | rfl | ⟨m,rfl⟩
  · rw [node_zero,loc_old,liftVertex_old]; exact (w.paths (f.pair (j,i))).first.symm
  · rw [node_last,loc_old,liftVertex_old]; exact (w.paths (f.pair (j,i))).last.symm
  · rw [node_mid]; rfl

private lemma liftVertex_edge (j : Fin t) (e : Pattern.Stretch.E P k) :
    G.Adj (f.liftVertex ((P.transform k).loc j (start e))) (f.liftVertex ((P.transform k).loc j (stop e))) := by
  rcases e with ⟨i,d⟩ | a
  · simp only [start,stop,liftVertex_node]; exact (w.paths _).adj d
  · exact w.adj_of_mem_side (f.private_side j a)

/-- **Web lifting.** Also applies with `w.flip` in place of `w` (consistent reversal). -/
def lift : Copy ((P.transform k).graph t) G where
  toHom := ⟨f.liftVertex, by
    intro a b h
    obtain ⟨j,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := P.transform_adj_iff.mp h
    · exact f.liftVertex_edge j e
    · exact (f.liftVertex_edge j e).symm⟩
  injective' := f.liftVertex_injective

end Placement

/-- Lift from the raw orientation hypotheses. `swap = true` means the old
false side is placed on the second projection of `w.pairs`; the chain and
both hub assignments are then reversed. This form asks for side membership
even at unused vertices. `Placement.lift` only needs it at private vertices. -/
def liftOfOriented (w : Web G k) {P : Pattern} {t : ℕ} (swap : Bool) (f : P.V t → U)
    (hf : Injective f)
    (hs : ∀ z, f z ∈ w.side (if swap then !(P.col z) else P.col z))
    (he : ∀ (j : Fin t) (i : P.E),
      (if swap then (f (P.loc j (P.y i)),f (P.loc j (P.x i)))
       else (f (P.loc j (P.x i)),f (P.loc j (P.y i)))) ∈ w.pairs) :
    Copy ((P.transform k).graph t) G := by
  cases swap
  · let g : w.Placement P t := ⟨⟨f,hf⟩,fun z => w.side_subset_terminals _ (hs z),fun j a => hs (.inr (j,a)),he⟩
    exact g.lift
  · let g : w.flip.Placement P t := {
      vertex := ⟨f,hf⟩
      mem_terminals z := w.terminals_flip ▸ w.side_subset_terminals _ (hs z)
      private_side j a := w.side_flip _ ▸ hs (.inr (j,a))
      edge_mem j i := w.mem_flip_pairs.mpr (he j i) }
    exact g.lift

end Web

namespace Pattern
variable (P : Pattern) (t : ℕ)

/-- A convenient positive side size for the full-web alternative. -/
def fullSize := Fintype.card (P.V t) + 1

theorem fullSize_pos : 0 < P.fullSize t := Nat.succ_pos _

/-- A full web admits a placement for an arbitrary pattern, without connectivity
or support hypotheses. Both full sides are nonempty, even for an empty pattern. -/
theorem placement_of_full (w : Web G k) (hw : w.Full (P.fullSize t)) : Nonempty (w.Placement P t) := by
  classical
  obtain ⟨X,Y,hX,hY,hXY⟩ := hw
  obtain ⟨eX⟩ := Embedding.nonempty_of_card_le (α := P.V t) (β := ↥X) (by rw [Fintype.card_coe,hX]; exact Nat.le_succ _)
  obtain ⟨eY⟩ := Embedding.nonempty_of_card_le (α := P.V t) (β := ↥Y) (by rw [Fintype.card_coe,hY]; exact Nat.le_succ _)
  obtain ⟨x,hx⟩ := card_pos.mp (hX ▸ P.fullSize_pos t)
  obtain ⟨y,hy⟩ := card_pos.mp (hY ▸ P.fullSize_pos t)
  have hL (z : P.V t) : (eX z).val ∈ w.side false := w.mem_side_false.mpr ⟨y,hXY (mem_product.mpr ⟨(eX z).prop,hy⟩)⟩
  have hR (z : P.V t) : (eY z).val ∈ w.side true := w.mem_side_true.mpr ⟨x,hXY (mem_product.mpr ⟨hx,(eY z).prop⟩)⟩
  let f (z : P.V t) := if P.col z then (eY z).val else (eX z).val
  have hf (z) : f z ∈ w.side (P.col z) := by
    cases h : P.col z <;> simpa only [f,h,Bool.false_eq_true,↓reduceIte] using (by first | exact hL z | exact hR z)
  have sep (a b : P.V t) : (eX a).val ≠ (eY b).val := fun he =>
    Finset.disjoint_left.mp w.sides_disjoint (hL a) (he ▸ hR b)
  refine ⟨⟨⟨f,?_⟩,fun z => w.side_subset_terminals _ (hf z),fun j a => hf (.inr (j,a)),?_⟩⟩
  · intro a b h
    cases ha : P.col a <;> cases hb : P.col b <;> simp only [f,ha,hb,Bool.false_eq_true,↓reduceIte] at h
    · exact eX.injective (Subtype.ext h)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · exact eY.injective (Subtype.ext h)
  · intro j i
    change (f (P.loc j (P.x i)), f (P.loc j (P.y i))) ∈ w.pairs
    simp only [f,col_loc,P.hx,P.hy,Bool.false_eq_true,↓reduceIte]
    exact hXY (mem_product.mpr ⟨(eX _).prop,(eY _).prop⟩)

theorem transform_isContained_of_full (w : Web G k) (hw : w.Full (P.fullSize t)) :
    (P.transform k).graph t ⊑ G := (P.placement_of_full t w hw).map Web.Placement.lift

end Pattern
end Erdos571.Work
