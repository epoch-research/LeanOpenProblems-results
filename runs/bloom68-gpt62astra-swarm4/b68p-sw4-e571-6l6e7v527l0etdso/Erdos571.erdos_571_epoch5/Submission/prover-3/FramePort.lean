import Submission.Frame

/-! # Lifting a copy in a port relation to an anchored subdivision

The induced orientation on the old bipartition is unique up to one global flip:
each branch is connected, and the branches share a root. A labeled old edge
selects one edge of the relation, possibly reversed. Its private interior
vertices in the transformed frame can thus be sent injectively to private
interiors of the corresponding port path.
-/

namespace Erdos571.Frame
open SimpleGraph Function
variable {R U E I : Type} {P : Frame R U E}
variable {A B V : Type*} {r : A → B → Prop} {G : SimpleGraph V}

private theorem xor_invariant {a b x y : Bool} (hab : a ≠ b) (hxy : x ≠ y) :
    (a ^^ x) = (b ^^ y) := by cases a <;> cases b <;> cases x <;> cases y <;> simp_all

private theorem rel_adj_sides {x y : A ⊕ B} (h : (relGraph r).Adj x y) :
    x.isRight ≠ y.isRight := by cases x <;> cases y <;> simp_all [relGraph]

/-- Every branch in a copy of a good frame has the same orientation relative to the port graph. -/
private theorem copy_sides (hP : P.Good) (c : (P.power I).Copy (relGraph r)) :
    ∃ b : Bool, ∀ i v, (c (lift i v)).isRight = (P.side v ^^ b) := by
  obtain ⟨z⟩ := hP.roots
  let b := (c (.inl z)).isRight ^^ P.side (.inl z)
  refine ⟨b, fun i v ↦ ?_⟩
  let φ (x : R ⊕ U) := (c (lift i x)).isRight ^^ P.side x
  have hφ (e : E) : φ (P.src e) = φ (P.dst e) :=
    xor_invariant (rel_adj_sides (c.toHom.map_rel (P.lift_adj hP i e))) (hP.proper e)
  have h := hP.conn φ hφ v (.inl z)
  change ((c (lift i v)).isRight ^^ P.side v) = b at h
  rw [← h, Bool.xor_comm, Bool.xor_assoc]
  simp

private theorem lift_edge_injective (hP : P.Good) : Injective (fun ie : I × E ↦
    s(lift ie.1 (P.src ie.2),lift ie.1 (P.dst ie.2))) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have hh := congrArg (Sym2.map forget) h
  simp only [Sym2.map_mk,forget_lift] at hh
  obtain rfl := hP.simple hh
  have ind {x y : R ⊕ U} (hx : x.isRight) (heq : lift i x = lift j y) : i = j := by
    cases x <;> cases y <;> simp_all only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true,
      lift_root, lift_inner, Sum.inr_ne_inl, Sum.inr.injEq, Prod.mk.injEq]
  have hij : i = j := by
    rcases hP.nonroot_edge e with hx|hy <;> rcases Sym2.eq_iff.mp h with h|h
    · exact ind hx h.1
    · exact ind hx h.1
    · exact ind hy h.2
    · exact ind hy h.2
  subst j; rfl

/-- Source and destination of the directed traversal of a port edge. -/
private def srcD (p : PortEdge r) (d : Bool) : A ⊕ B := if d then .inr p.val.2 else .inl p.val.1
private def dstD (p : PortEdge r) (d : Bool) : A ⊕ B := if d then .inl p.val.1 else .inr p.val.2

private theorem directed (x y : A ⊕ B) (h : (relGraph r).Adj x y) :
    ∃ (p : PortEdge r) (d : Bool), x = srcD p d ∧ y = dstD p d := by
  rcases x with x|x <;> rcases y with y|y
  · exact False.elim h
  · exact ⟨⟨(x,y),h⟩,false,rfl,rfl⟩
  · exact ⟨⟨(y,x),h⟩,true,rfl,rfl⟩
  · exact False.elim h

private theorem undirected (p : PortEdge r) (d : Bool) :
    s(srcD p d,dstD p d) = s(Sum.inl p.val.1,Sum.inr p.val.2) := by
  cases d
  · rfl
  · exact Sym2.eq_swap

private def idx {n : ℕ} (d : Bool) (i : Fin n) := if d then i.rev else i

private theorem idx_injective {n : ℕ} (d : Bool) : Injective (idx (n:=n) d) := by
  cases d
  · exact injective_id
  · exact Fin.rev_injective

private def reorder {l : ℕ} : Sites (NewR R) (NewU U E l) I ≃
    Bool ⊕ (Sites R U I ⊕ (I × E) × Fin l) where
  toFun
    | .inl (.inl b) => .inl b
    | .inl (.inr z) => .inr (.inl (.inl z))
    | .inr (i,.inl u) => .inr (.inl (.inr (i,u)))
    | .inr (i,.inr (e,j)) => .inr (.inr ((i,e),j))
  invFun
    | .inl b => .inl (.inl b)
    | .inr (.inl (.inl z)) => .inl (.inr z)
    | .inr (.inl (.inr (i,u))) => .inr (i,.inl u)
    | .inr (.inr ((i,e),j)) => .inr (i,.inr (e,j))
  left_inv := by rintro ((_|_)|⟨_,_|⟨_,_⟩⟩) <;> rfl
  right_inv := by rintro (_|(_|⟨_,_⟩)|⟨⟨_,_⟩,_⟩) <;> rfl

private def portMap {l : ℕ} (c : (P.power I).Copy (relGraph r)) (b : Bool)
    (edge : I × E ↪ PortEdge r) (d : I × E → Bool) :
    Sites (NewR R) (NewU U E l) I ↪ PortSites r l :=
  reorder.toEmbedding.trans ((⟨(· ^^ b),fun _ _ h ↦ Bool.xor_left_inj.mp h⟩ : Bool ↪ Bool).sumMap
    ((⟨c,c.injective⟩ : Sites R U I ↪ A ⊕ B).sumMap
      ⟨fun pj ↦ (edge pj.1, idx (d pj.1) pj.2),by
        rintro ⟨p,j⟩ ⟨q,k⟩ h
        obtain rfl := edge.injective (congrArg Prod.fst h)
        obtain rfl := idx_injective (d p) (congrArg Prod.snd h)
        rfl⟩))

private theorem portMap_old (l : ℕ) (c : (P.power I).Copy (relGraph r)) (b : Bool)
    (ed : I × E ↪ PortEdge r) (d : I × E → Bool) (i : I) (v : R ⊕ U) :
    portMap c b ed d (lift i (old E l v)) = .inr (.inl (c (lift i v))) := by
  cases v <;> rfl

private theorem portMap_chain (l : ℕ) (c : (P.power I).Copy (relGraph r)) (b : Bool)
    (ed : I × E ↪ PortEdge r) (d : I × E → Bool)
    (hs : ∀ p : I × E, c (lift p.1 (P.src p.2)) = srcD (ed p) (d p))
    (ht : ∀ p : I × E, c (lift p.1 (P.dst p.2)) = dstD (ed p) (d p))
    (i : I) (e : E) (j : Fin (l+2)) :
    portMap c b ed d (lift i (P.chain l e j)) = portRoute l (ed (i,e)) (idx (d (i,e)) j) := by
  have h1 := hs (i,e); have h2 := ht (i,e)
  dsimp only at h1 h2
  refine Fin.cases ?_ (fun k ↦ Fin.lastCases ?_ (fun q ↦ ?_) k) j
  · simp only [chain, stretched_zero, portMap_old, h1]
    cases d (i,e) <;> simp [srcD, idx, portRoute]
  · change portMap _ _ _ _ (lift i (P.chain l e (Fin.last (l+1)))) = _
    simp only [chain, stretched_last, portMap_old, h2]
    cases d (i,e) <;> simp [dstD, idx, portRoute]
  · simp only [chain, stretched_inner]
    change Sum.inr (Sum.inr (ed (i,e),idx (d (i,e)) q)) = _
    cases d (i,e) <;> simp [idx, portRoute, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]

private theorem port_adj {l : ℕ} (M : PortModel G r l) (p : PortEdge r) (d : Bool) (j : Fin (l+1)) :
    G.Adj (M.pt (portRoute l p (idx d j.castSucc))) (M.pt (portRoute l p (idx d j.succ))) := by
  cases d
  · exact M.edge p j
  · simpa [idx,Fin.rev_succ,Fin.rev_castSucc] using (M.edge p j.rev).symm

private theorem port_anchor (l : ℕ) (M : PortModel G r l) (x : A ⊕ B) :
    G.Adj (M.pt (.inl x.isRight)) (M.pt (.inr (.inl x))) := by
  cases x with
  | inl a => exact M.left a
  | inr a => exact M.right a

/-- A port model of a relation containing the old power contains the corresponding new power. -/
theorem Good.subdiv_contained (hP : P.Good) {l : ℕ} (M : PortModel G r l)
    (hc : P.power I ⊑ relGraph r) : (P.subdiv l).power I ⊑ G := by
  classical
  obtain ⟨c⟩ := hc
  obtain ⟨b,hb⟩ := copy_sides hP c
  have pres (p : I × E) := directed _ _ (c.toHom.map_rel (P.lift_adj hP p.1 p.2))
  choose ed d hs ht using pres
  have him (p : I × E) : Sym2.map c s(lift p.1 (P.src p.2),lift p.1 (P.dst p.2)) =
      s(Sum.inl (ed p).val.1,Sum.inr (ed p).val.2) := by
    rw [Sym2.map_mk,show c (lift p.1 (P.src p.2)) = _ from hs p,
      show c (lift p.1 (P.dst p.2)) = _ from ht p,undirected]
  let emb : I × E ↪ PortEdge r := ⟨ed,by
    intro p q hh
    apply lift_edge_injective hP
    apply Sym2.map.injective (show Injective c from c.injective)
    rw [him p,him q,hh]⟩
  let f := portMap (l:=l) c b emb d
  refine ⟨(P.subdiv l).copyPower (f.trans M.pt) (fun i a ↦ ?_)⟩
  rcases a with u | ⟨e,j⟩
  · change G.Adj (M.pt (.inl (P.side (.inr u) ^^ b))) (M.pt (.inr (.inl (c (lift i (.inr u))))))
    rw [← hb]
    exact port_anchor l M _
  · change G.Adj (M.pt (portMap c b emb d (lift i (P.chain l e j.castSucc))))
      (M.pt (portMap c b emb d (lift i (P.chain l e j.succ))))
    rw [portMap_chain l c b emb d hs ht, portMap_chain l c b emb d hs ht]
    exact port_adj M _ _ j

end Erdos571.Frame
