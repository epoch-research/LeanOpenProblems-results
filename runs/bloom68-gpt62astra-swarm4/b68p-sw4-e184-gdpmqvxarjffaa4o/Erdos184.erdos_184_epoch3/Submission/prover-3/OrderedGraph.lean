import Submission.Winding
/-! # Ordered transitions in finite simple graphs -/

namespace Erdos184.OrderedTransitions
open Equiv Equiv.Perm Finset SimpleGraph

/-- Number the two ports of each pair consecutively. -/
def portNumber (n : ℕ) : Fin n × Bool ≃ Fin (n+n) where
  toFun p := ⟨2*p.1.val + p.2.toNat, by have h := p.1.isLt; cases b : p.2 <;> simp <;> omega⟩
  invFun j := (⟨j.val/2, by have := j.isLt; omega⟩,decide (j.val%2=1))
  left_inv := by
    rintro ⟨⟨i,hi⟩,b⟩
    cases b <;> simp; omega
  right_inv := by
    rintro ⟨i,hi⟩
    apply Fin.ext
    change 2 * (i / 2) + (decide (i%2 = 1)).toNat = i
    by_cases h : i%2 = 1 <;> simp [h] <;> omega

theorem portNumber_lt {n : ℕ} {a b : Fin n} (hab : a < b) (i j : Bool) :
    portNumber n (a,i) < portNumber n (b,j) := by
  change 2*a.val+i.toNat < 2*b.val+j.toNat
  change a.val < b.val at hab
  cases i <;> cases j <;> simp <;> omega

/-- A choice of one orientation of each edge. -/
structure ArcSystem {V : Type*} (G : SimpleGraph V) where
  head : G.edgeSet → V
  tail : G.edgeSet → V
  edge_eq : ∀ e, s(head e, tail e) = e.val

open scoped Classical in
/-- Construct an oriented permutation of the edge set with at most one two-step
descent per vertex. The orientation comes from an auxiliary system pairing consecutive
ports. We then match the incoming port of pair `k` to the outgoing port of `k+1`. -/
theorem ordered_start {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : V → ℕ) (hr : Function.Injective r) (he : ∀ v, Even (G.degree v)) :
    ∃ (D : ArcSystem G) (p : Perm G.edgeSet), Valid D.head D.tail p ∧
      cost (fun i j ↦ if r (D.tail j) < r (D.head i) then 1 else 0) p ≤ Fintype.card V := by
  classical
  let : LinearOrder V := LinearOrder.lift' r hr
  choose k hk using he
  let f (v : V) := (G.neighborFinset v).orderIsoOfFin (show _ = k v+k v from hk v)
  let pe : ((v : V) × (Fin (k v) × Bool)) ≃ ((v : V) × G.neighborFinset v) :=
    Equiv.sigmaCongrRight fun v ↦ (portNumber (k v)).trans (f v).toEquiv
  let fd : ((v : V) × G.neighborFinset v) ≃ G.Dart :=
    { toFun z := ⟨(z.1,z.2.val),(G.mem_neighborFinset ..).mp z.2.property⟩
      invFun d := ⟨d.fst, d.snd, (G.mem_neighborFinset ..).mpr d.adj⟩
      left_inv z := by cases z; rfl
      right_inv d := rfl }
  let e : (Block k × Bool) ≃ G.Dart := ((Equiv.sigmaProdDistrib (fun v ↦ Fin (k v)) Bool).trans pe).trans fd
  have e_fst (p : Block k × Bool) : (e p).fst = p.1.1 := rfl
  have e_snd (v i b) : (e (⟨v,i⟩,b)).snd = (f v (portNumber _ (i,b))).val := rfl
  let sym : Perm G.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  let s := e.symm.permCongr sym
  have es (d) : e (s d) = (e d).symm := e.apply_symm_apply _
  have ss : s * s = 1 := by
    apply Equiv.ext
    intro d
    apply e.injective
    change e (s (s d)) = e d
    simp [es]
  have hs (d) : s d ≠ d := by
    intro hd
    exact (e d).symm_ne (by simp only [← es, hd])
  let key (d : Block k × Bool) := r (e d).snd
  have sorted (v : V) (i j : Fin (k v)) (hij : i < j) (b c) :
      key (⟨v,i⟩,b) < key (⟨v,j⟩,c) := by
    change (f v (portNumber _ (i,b))).val < (f v (portNumber _ (j,c))).val
    exact (f v).strictMono (portNumber_lt hij ..)
  obtain ⟨out,p,ho,hv,hc⟩ := low_initial k s ss hs key sorted
  let d (i : Block k) := e (i,out i)
  let g (i : Block k) : G.edgeSet := ⟨(d i).edge, (d i).edge_mem⟩
  have ginj : Function.Injective g := by
    intro x y h
    have eq₁ := congrArg Subtype.val h
    change (d x).edge = (d y).edge at eq₁
    rcases (dart_edge_eq_iff (d x) (d y)).mp eq₁ with hy | hy
    · exact congrArg Prod.fst (e.injective hy)
    · have heq : (x,out x) = s (y,out y) := e.injective (hy.trans (es _).symm)
      have HH := ho (y,out y)
      rw [← heq] at HH
      simp at HH
  have gsur : Function.Surjective g := by
    rintro ⟨z,hz⟩
    obtain ⟨⟨a,b⟩,hh⟩ := Sym2.mk_surjective z
    change s(a,b) = z at hh
    have h : G.Adj a b := by rw [← mem_edgeSet]; exact hh ▸ hz
    let D : G.Dart := ⟨(a,b),h⟩
    let u := e.symm D
    have hu : e u = D := e.apply_symm_apply _
    by_cases hout : u.2 = out u.1
    · refine ⟨u.1,Subtype.ext ?_⟩
      change (e (u.1,out u.1)).edge = z
      rw [← hout, Prod.eta, hu]
      exact hh
    · have hsin : (s u).2 = out (s u).1 := (ho _).mpr hout
      refine ⟨(s u).1,Subtype.ext ?_⟩
      change (e ((s u).1,out (s u).1)).edge = z
      rw [← hsin, Prod.eta, es, Dart.edge_symm, hu]
      exact hh
  let eqv := Equiv.ofBijective g ⟨ginj,gsur⟩
  let sys : ArcSystem G :=
    { head i := (d (eqv.symm i)).fst
      tail i := (d (eqv.symm i)).snd
      edge_eq i := congrArg Subtype.val (eqv.apply_symm_apply i) }
  refine ⟨sys,eqv.permCongr p,?_,?_⟩
  · intro x
    change (d (eqv.symm ((eqv.permCongr p) x))).fst = (d (eqv.symm x)).snd
    rw [permCongr_apply,symm_apply_apply]
    let y := eqv.symm x
    have hfirst := congrArg (fun d : G.Dart ↦ d.fst) (es (y,out y))
    exact (hv y).trans hfirst
  · unfold cost at hc ⊢
    rw [← eqv.sum_comp]
    convert hc using 1
    apply sum_congr rfl
    intro x hx
    have hsnd := congrArg (fun d : G.Dart ↦ d.snd) (es (x,out x))
    simp only [permCongr_apply,sys,eqv.symm_apply_apply,key,hsnd,d]
    rfl

end Erdos184.OrderedTransitions

namespace Erdos184.OrderedTransitions
open Equiv Equiv.Perm Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem ArcSystem.adj (D : ArcSystem G) (e : G.edgeSet) : G.Adj (D.head e) (D.tail e) := by
  rw [← mem_edgeSet, D.edge_eq]
  exact e.property

lemma ArcSystem.nonbacktrack (D : ArcSystem G) (q : Perm G.edgeSet) (hq : Valid D.head D.tail q)
    (e) : D.head (q (q e)) ≠ D.head e := by
  intro h
  have edge : q e = e := Subtype.ext (by rw [← D.edge_eq, ← D.edge_eq e, hq e, ← hq (q e), h, Sym2.eq_swap])
  have hh := hq e
  rw [edge] at hh
  exact (D.adj e).ne hh

open scoped Classical in
/-- The support graphs of simple circuits constitute a decomposition. -/
theorem to_decomposition [Fintype V] (D : ArcSystem G) (q : Perm G.edgeSet)
    (hv : Valid D.head D.tail q) (hs : SimpleOn D.head q) :
    ∃ A : Finset G.Subgraph, (∀ H ∈ A, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition A ∧ A.card ≤ circuits q := by
  classical
  let Q := Quotient (SameCycle.setoid q)
  let cls (x : G.edgeSet) : Q := Quotient.mk _ x
  have eqv {e f} : cls e = cls f ↔ q.SameCycle e f := Quotient.eq
  have step (e) : cls (q e) = cls e := eqv.mpr SameCycle.rfl.apply_left
  have back (e) : cls (q.symm e) = cls e := eqv.mpr SameCycle.rfl.symm_apply_left
  let sg (z : Q) : G.Subgraph := {
    verts := {v | ∃ e, cls e = z ∧ D.head e = v}
    Adj := fun a b ↦ ∃ e, cls e = z ∧ s(a,b) = e.val
    adj_sub := by rintro a b ⟨e,he,hh⟩; rw [← G.mem_edgeSet, hh ]; exact e.property
    edge_vert := by
      rintro a b ⟨e,he,hh⟩
      rw [← D.edge_eq e, Sym2.eq_iff] at hh
      rcases hh with ⟨rfl,-⟩ | ⟨rfl,-⟩
      · exact ⟨e,he,rfl⟩
      · exact ⟨q e,(step e).trans he,hv e⟩
    symm := ⟨fun a b ⟨e,he,hh⟩ ↦ ⟨e,he,Sym2.eq_swap.trans hh⟩⟩ }
  have mem_sg (z x) : x ∈ (sg z).edgeSet ↔ ∃ e, cls e = z ∧ x = e.val := by
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective x
    rfl
  refine ⟨univ.image sg, ?_, ?_, (card_image_le.trans (le_of_eq ?_))⟩
  · intro H hH
    obtain ⟨z,-,rfl⟩ := mem_image.mp hH
    let node (e : G.edgeSet) (h : cls e = z) : (sg z).verts := ⟨D.head e, e,h,rfl⟩
    have node_adj (e : G.edgeSet) (h : cls e = z) :
        (sg z).coe.Adj (node e h) (node (q e) ((step e).trans h)) :=
      ⟨e,h, by change s(D.head e,D.head (q e)) = e.val; rw [hv,D.edge_eq]⟩
    constructor
    · apply (connected_iff_exists_forall_reachable _).mpr
      obtain ⟨e,he : cls e = z⟩ := Quotient.mk_surjective z
      refine ⟨node e he,?_⟩
      rintro ⟨v,⟨f,hf, rfl⟩⟩
      obtain ⟨n,hn⟩ := (eqv.mp (he.trans hf.symm)).exists_nat_pow_eq
      have reach (m : ℕ) : ∃ hm : cls ((q ^ m) e) = z,
          (sg z).coe.Reachable (node e he) (node ((q ^ m) e) hm) := by
        induction m with
        | zero => exact ⟨by simpa using he, by simpa using (SimpleGraph.Reachable.refl (G := (sg z).coe) (node e he))⟩
        | succ m ih =>
          obtain ⟨hm,hr⟩ := ih
          rw [pow_succ', Perm.mul_apply]
          exact ⟨(step _).trans hm, hr.trans (node_adj _ hm).reachable⟩
      obtain ⟨hm,hr⟩ := reach n
      simpa only [hn,node] using hr
    · rintro ⟨v,⟨e,he,rfl⟩⟩
      let next := node (q e) ((step e).trans he)
      let prev := node (q.symm e) ((back e).trans he)
      have hn : next ≠ prev := by
        intro hh
        have := congrArg Subtype.val hh
        change D.head (q e) = D.head (q.symm e) at this
        apply D.nonbacktrack q hv (q.symm e)
        simpa using this
      have hp : (sg z).coe.Adj (node e he) prev := by
        simpa [prev] using (node_adj (q.symm e) ((back e).trans he)).symm
      have n_eq : (sg z).coe.neighborFinset (node e he) = {next,prev} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨f,hf,hfv⟩
          change s(D.head e,v.val) = f.val at hfv
          rw [← D.edge_eq f, Sym2.eq_iff] at hfv
          rcases hfv with ⟨hh,hd⟩ | ⟨hh,hd⟩
          · have ef : e = f := hs (eqv.mp (he.trans hf.symm)) hh
            exact Or.inl (Subtype.ext (hd.trans (ef ▸ (hv f).symm)))
          · have ef : e = q f := hs (eqv.mp (he.trans ((step f).trans hf).symm)) (hh.trans (hv f).symm)
            have ef' : q.symm e = f := by simp [ef]
            exact Or.inr (Subtype.ext (by simpa only [prev,node,ef'] using hd))
        · rintro (rfl|rfl)
          · exact node_adj e he
          · exact hp
      have deg : (sg z).coe.degree (node e he) = 2 := by
        rw [← card_neighborFinset_eq_degree,n_eq,card_pair hn]
      convert deg using 1
      congr!
  · constructor
    · rintro H hH K hK hn
      obtain ⟨z,-,rfl⟩ := mem_image.mp hH
      obtain ⟨t,-,rfl⟩ := mem_image.mp hK
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨e,he,rfl⟩ := (mem_sg _ _).mp hx
      obtain ⟨f,hf,hh⟩ := (mem_sg _ _).mp hy
      exact hn (congrArg sg (he.symm.trans ((congrArg cls (Subtype.ext hh)).trans hf)))
    · ext x
      simp only [Set.mem_iUnion, mem_image,mem_univ,true_and,exists_prop]
      constructor
      · rintro ⟨H,_,hx⟩
        exact H.edgeSet_subset hx
      · intro hx
        let e : G.edgeSet := ⟨x,hx⟩
        exact ⟨sg (cls e), ⟨_,rfl⟩,(mem_sg ..).mpr ⟨e,rfl,rfl⟩⟩
  · simp [Q,circuits,Nat.card_eq_fintype_card]
end Erdos184.OrderedTransitions

namespace Erdos184.OrderedTransitions
open Equiv Equiv.Perm Finset SimpleGraph

open scoped Classical in
/-- Linear decomposition for even bipartite simple graphs. -/
theorem eulerian_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V)
    (he : ∀ v, Even (G.degree v)) (side : V → Bool)
    (hb : ∀ ⦃v w⦄, G.Adj v w → side w = !(side v)) :
    ∃ A : Finset G.Subgraph, (∀ H ∈ A, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition A ∧ A.card ≤ Fintype.card V := by
  classical
  let r (v : V) : ℕ := (Fintype.equivFin V v).val
  have hr : Function.Injective r := Fin.val_injective.comp (Fintype.equivFin V).injective
  obtain ⟨D,p,hp,cp⟩ := ordered_start G r hr he
  let w (e f : G.edgeSet) := if r (D.tail f) < r (D.head e) then 1 else 0
  have sw (a b i j : G.edgeSet) : w i b + w j a ≤ w i a + w j b + 1 :=
    descent_switch ..
  obtain ⟨q,hv,hs,hc⟩ := simple_refinement (K := 1) (head := D.head) (tail := D.tail)
    (fun a b i j _ _ _ ↦ sw a b i j) p hp
  have hv' : ∀ e, D.head (q e) = D.tail e := hv
  have h₂ := two_descents q (r ∘ D.head) (side ∘ D.head)
    (fun e ↦ by simp only [Function.comp_apply, hv', hb (D.adj e)])
    (fun e ↦ hr.ne (D.nonbacktrack q hv e))
  have low : 2*circuits q ≤ cost w q := by simpa only [Function.comp_apply,hv',cost,w] using h₂
  obtain ⟨A,h₁,h₂,h₃⟩ := to_decomposition D q hv hs
  exact ⟨A,h₁,h₂,h₃.trans (by change cost w p ≤ _ at cp; omega)⟩
end Erdos184.OrderedTransitions
