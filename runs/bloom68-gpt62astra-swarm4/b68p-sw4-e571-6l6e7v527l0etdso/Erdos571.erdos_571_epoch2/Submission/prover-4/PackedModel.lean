import Submission.AnchoredDefs
import Submission.LightAux

/-! # Anchored models from packed routes

The inverse of the route-edge bijection assigns a route to each old edge. A route
is read backwards when the image of the edge's left endpoint is a target. In
contrast to this edge-by-edge reversal, assigning the two anchors requires a
*single* choice on the whole old graph, obtained by preconnectedness.
-/

open SimpleGraph

namespace Erdos571.Anchor

variable {U E V : Type} {h k : ℕ} {G : SimpleGraph V} {z w : V}

/-- Position in the full route of a vertex of the middle segment. -/
private def slot (i : Fin (k+1)) : Fin (k+2+1) := ⟨i.val+1, by have := i.isLt; omega⟩

/-- Position of a private interior, before any possible reversal. -/
private def midSlot (j : Fin h) : Fin ((h+1)+2+1) := slot (k := h+1) j.castSucc.succ

private lemma midSlot_lo (j : Fin h) : 2 ≤ (midSlot j).val := by change 2 ≤ j.val+1+1; omega
private lemma midSlot_hi (j : Fin h) : (midSlot j).val ≤ h+1 := by
  change j.val+1+1 ≤ h+1; have := j.isLt; omega

private lemma midSlot_inj : Function.Injective (midSlot (h := h)) := by
  intro i j eq
  apply Fin.ext
  have e : i.val+1+1 = j.val+1+1 := congrArg Fin.val eq
  omega

private def orient {n : ℕ} (b : Bool) (i : Fin n) : Fin n := if b then i.rev else i

private lemma orient_inj {n : ℕ} (b : Bool) : Function.Injective (orient (n := n) b) := by
  cases b
  · exact Function.injective_id
  · exact Fin.rev_injective

private lemma orient_mid (b : Bool) (j : Fin h) :
    orient b j.castSucc.succ = (orient b j).castSucc.succ := by
  cases b
  · rfl
  · change j.castSucc.succ.rev = j.rev.castSucc.succ
    rw [Fin.rev_succ, Fin.rev_castSucc]; rfl

private def traceRoute (p : Seq V (k+2)) (b : Bool) : Seq V k := fun i => p (slot (orient b i))

private lemma trace_walking {p : Seq V (k+2)} (hp : Walking G p) (b : Bool) :
    Walking G (traceRoute p b) := by
  intro i
  let step (j : Fin k) : Fin (k+2) := ⟨j.val+1, by have := j.isLt; omega⟩
  cases b with
  | false => exact hp (step i)
  | true =>
    change G.Adj (p (slot i.castSucc.rev)) (p (slot i.succ.rev))
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact (hp (step i.rev)).symm

private lemma trace_ends {P : Finset (Seq V ((h+1)+2))} (hp : PackedRoutes G (h+1) z w P)
    (p : P) {x y : AuxVertex P} (he : (routeEdge P p).val = s(x,y)) :
    traceRoute p.val x.isRight 0 = hp.auxEmbedding (by omega) x ∧
      traceRoute p.val x.isRight (Fin.last (h+1)) = hp.auxEmbedding (by omega) y := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · simp only [traceRoute, Sum.isRight, orient, if_true, Fin.rev_zero, Fin.rev_last,
      PackedRoutes.auxEmbedding_inr, PackedRoutes.auxEmbedding_inl]
    exact ⟨rfl,rfl⟩

private def anchor (z w : V) : Bool → V
  | false => z
  | true => w

private lemma anchor_inj (hne : z ≠ w) : Function.Injective (anchor z w) := by
  rintro (_|_) (_|_) hh
  · rfl
  · exact (hne hh).elim
  · exact (hne hh.symm).elim
  · rfl

private lemma ne_anchor {x : V} (hx : x ≠ z ∧ x ≠ w) (s : Bool) : x ≠ anchor z w s := by
  cases s <;> first | exact hx.1 | exact hx.2

/-- Raw host-label map: tagged endpoints, anchors, and each packed route's interior. -/
private def unpack {P : Finset (Seq V ((h+1)+2))} (hp : PackedRoutes G (h+1) z w P) :
    ModelV (AuxVertex P) (↥P) h → V :=
  Sum.elim (hp.auxEmbedding (by omega))
    (Sum.elim (anchor z w) (fun ij : ↥P × Fin h => ij.1.val (midSlot ij.2)))

private lemma unpack_inj {P : Finset (Seq V ((h+1)+2))} (hp : PackedRoutes G (h+1) z w P)
    (hne : P.Nonempty) : Function.Injective (unpack hp) := by
  apply (hp.auxEmbedding (by omega)).injective.sumElim
  · apply (anchor_inj (hp.anchors_ne hne)).sumElim
    · rintro ⟨p,i⟩ ⟨q,j⟩ eq
      obtain ⟨hpq,hij⟩ := (hp.interior_eq_iff p.property q.property (midSlot_lo i) (midSlot_hi i)).mp eq
      exact Prod.ext (Subtype.ext hpq) (midSlot_inj hij)
    · rintro s ⟨p,j⟩
      have lo := midSlot_lo j
      have hi := midSlot_hi j
      apply Ne.symm
      apply ne_anchor _ s
      exact hp.ne_anchors p.property (Fin.ne_of_val_ne (by change (midSlot j).val ≠ 0; omega))
        (Fin.ne_of_val_ne (by change (midSlot j).val ≠ h+1+2; omega))
  · rintro u (s|⟨p,j⟩)
    · exact ne_anchor (hp.auxEmbedding_ne_anchors (by omega) u) s
    · have lo := midSlot_lo j
      have hi := midSlot_hi j
      rcases u with a|b
      · intro eq
        change a.val = p.val (midSlot j) at eq
        exact hp.notMem_srcs_of_ne_leftIx p.property
          (Fin.ne_of_val_ne (by change (midSlot j).val ≠ 1; omega)) (eq ▸ a.property)
      · intro eq
        change b.val = p.val (midSlot j) at eq
        exact hp.notMem_tgts_of_ne_rightIx p.property
          (Fin.ne_of_val_ne (by change (midSlot j).val ≠ h+1+1; omega)) (eq ▸ b.property)

/-- Two proper Boolean colorings of a preconnected graph differ by a fixed XOR bit. -/
private lemma color_switch {Q : SimpleGraph U} (u₀ : U) (hc : Q.Preconnected) (a b : U → Bool)
    (ha : ∀ {x y}, Q.Adj x y → a x ≠ a y) (hb : ∀ {x y}, Q.Adj x y → b x ≠ b y) :
    ∃ s : Bool, ∀ x, (a x ^^ s) = b x := by
  let d (x : U) := a x ^^ b x
  have bit_step (v v' w w' : Bool) (hv : v ≠ v') (hw : w ≠ w') : (v ^^ w) = (v' ^^ w') := by
    cases v <;> cases v' <;> cases w <;> cases w' <;> simp_all
  have const (u v : U) : d u = d v := by
    obtain ⟨p⟩ := hc u v
    induction p with
    | nil => rfl
    | cons hadj p ih => exact (bit_step _ _ _ _ (ha hadj) (hb hadj)).trans ih
  refine ⟨d u₀, fun u => ?_⟩
  rw [← const u u₀]
  change (a u ^^ (a u ^^ b u)) = b u
  cases a u <;> cases b u <;> rfl

private lemma walking_nodes {l r : E → U} (f : ModelV U E h → V) (e : E) (q : Seq V (h+1))
    (hw : Walking G q) (hl : f (.inl (l e)) = q 0) (hr : f (.inl (r e)) = q (Fin.last (h+1)))
    (hm : ∀ j : Fin h, f (.inr (.inr (e,j))) = q j.castSucc.succ) :
    Walking G (l := h+1) (f ∘ mNode l r e) := by
  suffices eq : f ∘ mNode l r e = q by rwa [eq]
  funext i
  induction i using Fin.cases with
  | zero => exact hl
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [Function.comp_apply, mNode, along, Fin.cases_succ, Fin.lastCases_last]
      rw [Fin.succ_last]; exact hr
    | cast j => simpa only [Function.comp_apply, mNode, along, Fin.cases_succ, Fin.lastCases_castSucc] using hm j

/-- A copy of a nonempty preconnected 2-colored graph in the auxiliary graph yields
an anchored model for any injectively enumerated set of its edges. -/
theorem packed_model_of_copy {Q : SimpleGraph U} {l r : E → U} {side : U → Bool}
    (u₀ : U) (hconn : Q.Preconnected) (hcolor : ∀ {x y}, Q.Adj x y → side x ≠ side y)
    (hadj : ∀ e, Q.Adj (l e) (r e)) (hdist : Function.Injective (fun e => s(l e,r e)))
    {P : Finset (Seq V ((h+1)+2))} (hp : PackedRoutes G (h+1) z w P) (hc : Q ⊑ auxGraph P) :
    Model G h l r side := by
  obtain ⟨φ⟩ := hc
  have hne : P.Nonempty := by
    rcases φ u₀ with a|b
    · obtain ⟨p,hp,_⟩ := mem_srcs.mp a.property; exact ⟨p,hp⟩
    · obtain ⟨p,hp,_⟩ := mem_tgts.mp b.property; exact ⟨p,hp⟩
  have diff (x y : AuxVertex P) (hxy : (auxGraph P).Adj x y) : x.isRight ≠ y.isRight := by
    cases x <;> cases y <;> simp_all
  obtain ⟨s,hs⟩ := color_switch u₀ hconn side (fun u => (φ u).isRight) hcolor
    (fun hxy => diff _ _ (φ.toHom.map_rel' hxy))
  let edge (e : E) : (auxGraph P).edgeSet := ⟨s(φ (l e),φ (r e)),φ.toHom.map_rel' (hadj e)⟩
  have einj : Function.Injective edge := fun i j eq => hdist (Sym2.map.injective φ.injective (congrArg Subtype.val eq))
  let p (e : E) : P := hp.routeEdgeEquiv.symm (edge e)
  have pinj : Function.Injective p := hp.routeEdgeEquiv.symm.injective.comp einj
  have he (e : E) : (routeEdge P (p e)).val = s(φ (l e),φ (r e)) :=
    congrArg Subtype.val (hp.routeEdgeEquiv.apply_symm_apply (edge e))
  let flag (e : E) := (φ (l e)).isRight
  let mid (x : E × Fin h) : ↥P × Fin h := (p x.1, orient (flag x.1) x.2)
  have minj : Function.Injective mid := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := pinj (congrArg Prod.fst eq)
    subst j
    exact Prod.ext rfl (orient_inj (flag i) (congrArg Prod.snd eq))
  let g : ModelV U E h → ModelV (AuxVertex P) (↥P) h := Sum.map φ (Sum.map (· ^^ s) mid)
  have sinj : Function.Injective (fun b => b ^^ s) := fun _ _ eq => Bool.xor_left_inj.mp eq
  have ginj : Function.Injective g := φ.injective.sumMap (sinj.sumMap minj)
  let f : ModelV U E h ↪ V := ⟨unpack hp ∘ g, (unpack_inj hp hne).comp ginj⟩
  refine ⟨f, ?_, ?_⟩
  · intro u
    change G.Adj (anchor z w (side u ^^ s)) (hp.auxEmbedding (by omega) (φ u))
    rw [hs u]
    rcases φ u with a|b
    · exact hp.adj_srcs a.property
    · exact hp.adj_tgts b.property
  · intro e
    obtain ⟨hle,hre⟩ := trace_ends hp (p e) (he e)
    apply walking_nodes f e (traceRoute (p e).val (flag e))
      (trace_walking (hp.walking _ (p e).property) _) hle.symm hre.symm
    intro j
    change (p e).val (midSlot (orient (flag e) j)) = (p e).val (slot (orient (flag e) j.castSucc.succ))
    rw [orient_mid]; rfl

private lemma side_petal {R A T : Type} (side : R ⊕ A → Bool) (i : T) (u : R ⊕ A) :
    pSide side (Lower.Pattern.petal i u) = side u := by cases u <;> rfl

/-- A good pattern colors each of its powers properly (including the zeroth power). -/
theorem Good.pSide_adj {R A B : Type} {D : Lower.Pattern R A B} (γ : Good D) {t : ℕ}
    {x y : Lower.Pattern.V R A (Fin t)} (hxy : (D.power t).Adj x y) :
    pSide γ.side x ≠ pSide γ.side y := by
  obtain ⟨⟨i,b⟩,eq⟩ := ((fromEdgeSet_adj _).mp hxy).1
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [side_petal] using γ.color_edge b
  · simpa only [side_petal] using (γ.color_edge b).symm

/-- Bipartiteness of the old power, in the form used by the heavy-to-auxiliary-graph step. -/
theorem Good.power_isBipartite {R A B : Type} {D : Lower.Pattern R A B} (γ : Good D) (t : ℕ) :
    (D.power t).IsBipartite :=
  ⟨Coloring.mk (fun u => finTwoEquiv.symm (pSide γ.side u))
    (fun hxy => finTwoEquiv.symm.injective.ne (γ.pSide_adj hxy))⟩

/-- A positive clean power contained in the auxiliary graph of packed `(h+1)`-routes
has an anchored model in the original graph. -/
theorem packed_model {R A B : Type} {D : Lower.Pattern R A B} (γ : Good D) (h t : ℕ) (ht : 0 < t)
    {P : Finset (Seq V ((h+1)+2))} (hp : PackedRoutes G (h+1) z w P) (hc : D.power t ⊑ auxGraph P) :
    Model G h (pLeft D (T := Fin t)) (pRight D (T := Fin t)) (pSide (T := Fin t) γ.side) := by
  obtain ⟨a,_⟩ := γ.both false
  exact packed_model_of_copy (Q := D.power t) (.inr (⟨0,ht⟩,a)) (γ.connected t ht) γ.pSide_adj
    (fun e => D.power_adj t e.1 e.2) D.petalsEdge_inj hp hc

end Erdos571.Anchor
