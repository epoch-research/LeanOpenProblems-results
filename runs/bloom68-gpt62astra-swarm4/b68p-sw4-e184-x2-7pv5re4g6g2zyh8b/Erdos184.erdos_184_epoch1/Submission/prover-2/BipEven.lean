import Submission.BipPerm
import Submission.BipSplit
import Submission.WordGraphs

/-! # Linear cycle decomposition for even bipartite graphs -/

namespace Erdos184.Turns

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distinguished incidence of an edge running from the true shore to the false shore. -/
private abbrev BH (G : SimpleGraph V) (b : V → Bool) :=
  {p : V × V // G.Adj p.1 p.2 ∧ b p.1 = true ∧ b p.2 = false}

private theorem even_left (G : SimpleGraph V) (b : V → Bool) (hb : ∀ x y, G.Adj x y → b x ≠ b y)
    (he : ∀ x, Even (G.degree x)) (x : V) :
    Even (Fintype.card {e : BH G b // e.val.1 = x}) := by
  classical
  cases hx : b x with
  | false =>
    have : IsEmpty {e : BH G b // e.val.1 = x} := ⟨fun ⟨⟨_,h⟩,hy⟩ => by
      have := hy ▸ h.2.1
      simp [hx] at this⟩
    simp
  | true =>
    let f : {e : BH G b // e.val.1 = x} ≃ G.neighborSet x := {
      toFun := fun ⟨⟨p,h⟩,hp⟩ => ⟨p.2,hp ▸ h.1⟩
      invFun := fun ⟨y,hy⟩ => ⟨⟨(x,y),hy,hx,by
        have h := hb x y hy
        cases hyc : b y <;> simp_all⟩,rfl⟩
      left_inv := fun ⟨⟨⟨_,_⟩,h⟩,rfl⟩ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr f, G.card_neighborSet_eq_degree]
    convert! he x

private theorem even_right (G : SimpleGraph V) (b : V → Bool) (hb : ∀ x y, G.Adj x y → b x ≠ b y)
    (he : ∀ x, Even (G.degree x)) (x : V) :
    Even (Fintype.card {e : BH G b // e.val.2 = x}) := by
  classical
  cases hx : b x with
  | true =>
    have : IsEmpty {e : BH G b // e.val.2 = x} := ⟨fun ⟨⟨_,h⟩,hy⟩ => by
      have := hy ▸ h.2.2
      simp [hx] at this⟩
    simp
  | false =>
    let f : {e : BH G b // e.val.2 = x} ≃ G.neighborSet x := {
      toFun := fun ⟨⟨p,h⟩,hp⟩ => ⟨p.1,hp ▸ h.1.symm⟩
      invFun := fun ⟨y,hy⟩ => ⟨⟨(y,x),hy.symm,by
        have h := hb x y hy
        cases hyc : b y <;> simp_all,hx⟩,rfl⟩
      left_inv := fun ⟨⟨⟨_,_⟩,h⟩,rfl⟩ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr f, G.card_neighborSet_eq_degree]
    convert! he x

set_option maxHeartbeats 1000000 in
/-- The double winding bound in its subgraph partition form. -/
theorem even_bipartite_decomposition (G : SimpleGraph V) (hbip : G.IsBipartite)
    (he : ∀ x, Even (G.degree x)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ 2 * Fintype.card V := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨col⟩ := hbip
  let b := fun v => finTwoEquiv (col v)
  have hb (x y : V) (h : G.Adj x y) : b x ≠ b y := fun heq => col.valid h (finTwoEquiv.injective heq)
  let E := BH G b
  let U : E → V := fun e => e.val.1
  let D : E → V := fun e => e.val.2
  have hadj (e : E) : G.Adj (U e) (D e) := e.property.1
  have hu (e : E) : b (U e) = true := e.property.2.1
  have hd (e : E) : b (D e) = false := e.property.2.2
  have hUD : Function.Injective fun e => (U e, D e) := fun _ _ h => Subtype.ext h
  let : Fintype E := (inferInstance : Fintype (BH G b))
  have hleft (v : V) : Even (Fintype.card {e : E // U e = v}) := by convert! even_left G b hb he v
  have hright (v : V) : Even (Fintype.card {e : E // D e = v}) := by convert! even_right G b hb he v
  obtain ⟨c, f, ha, hc⟩ := exists_bip_perm U D hUD (by intro v; convert! hleft v) (by intro v; convert! hright v)
  let s (e : E) := if c e then D e else U e
  let t (e : E) := if c e then U e else D e
  have eadj (e : E) : G.Adj (s e) (t e) := by
    cases hk : c e <;> simp [s,t,hk,hadj e,(hadj e).symm]
  have ee (e : E) : s(s e,t e) = s(U e,D e) := by
    cases hk : c e <;> simp [s,t,hk,Sym2.eq_swap]
  have inj : Function.Injective (fun e => s(s e,t e)) := by
    intro x y hxy
    change s(s x,t x) = s(s y,t y) at hxy
    rw [ee,ee,Sym2.eq_iff] at hxy
    rcases hxy with ⟨ha,hb⟩ | ⟨ha,_⟩
    · exact hUD (Prod.ext ha hb)
    · simpa [hu,hd] using congrArg b ha
  have hcross (e : E) : b (s e) ≠ b (t e) := hb _ _ (eadj e)
  have hnoback (x z : E) (ha : t x = s z) (hb : s x = t z) : False := by
    have heq : s(s x, t x) = s(s z, t z) := by rw [ha,hb,Sym2.eq_swap]
    have hxz := inj heq
    subst z
    exact (eadj x).ne hb
  obtain ⟨P, hP, hparts, hnum⟩ := exists_bip_split f s t b hcross hnoback ha hc
  have cover : ∀ e ∈ G.edgeSet, ∃ i, s(s i,t i) = e := by
    intro e; induction e using Sym2.ind with | _ x y =>
    intro hexy
    have hxy := G.mem_edgeSet.mp hexy
    have hbc := hb x y hxy
    cases hx : b x with
    | false =>
      have hy : b y = true := by cases hyc : b y <;> simp_all
      let i : E := ⟨(y,x),hxy.symm,hy,hx⟩
      exact ⟨i, (ee i).trans Sym2.eq_swap⟩
    | true =>
      have hy : b y = false := by cases hyc : b y <;> simp_all
      let i : E := ⟨(x,y),hxy,hx,hy⟩
      exact ⟨i, ee i⟩
  obtain ⟨C,hC,hdec,hcard⟩ := exists_word_decomposition G s t eadj inj cover P hP hparts
  refine ⟨C, ?_, hdec, hcard.trans hnum⟩
  intro H hH
  convert! hC H hH using 3

end Erdos184.Turns
