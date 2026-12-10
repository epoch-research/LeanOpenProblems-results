import Submission.Routing.Links

/-! Lift the shadow walk one step at a time. Transitions can be chosen
independently: the lift is only a walk until its final loop erasure. -/

noncomputable section
open SimpleGraph Finset
namespace EG.Routing.Pool
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ}
    {T : Classes G A m} (P : Pool T)

open Classical in
private lemma lift (hm : 1024 ≤ m) (hn : Fintype.card V ≤ m^1000001) (F : ES V)
    (hf : F.card ≤ m^1007200) {B : Set V} (hB : (P.S : Set V) ⊆ B)
    {i j : Fin T.r} (p : P.Q.Walk i j) : ∀ {x y : V}, Port T i x → Port T j y →
      x ∈ B → y ∈ B → load F x ≤ m^920000 → load F y ≤ m^920000 →
      ∃ w : G.Walk x y, w.length ≤ 4*p.length+2 ∧ Within (Zone G P.S T.W \ F) B w := by
  induction p with
  | nil =>
    intro x y hx hy hxB hyB lx ly
    simpa only [Walk.length_nil, Nat.mul_zero, Nat.zero_add] using P.link hm F hB hx hy hxB hyB lx ly
  | cons hij p ih =>
    intro x y hx hy hxB hyB lx ly
    obtain ⟨t,hv,hs,hd,hl⟩ := P.fresh hm hn hij F hf
    obtain ⟨l,hll,hlIn⟩ := P.link hm F hB hx hv.1 hxB (hB (hs t.src_mem)) lx (hl _ t.src_mem)
    obtain ⟨r,hrl,hrIn⟩ := ih hv.2.1 hy (hB (hs t.dst_mem)) hyB (hl _ t.dst_mem) ly
    have htIn := P.within_hop F hB hv.2.2 hs hd
    refine ⟨l.append ((t.walk hv.2.2).append r), ?_, hlIn.append (htIn.append hrIn)⟩
    have htl := t.walk_length hv.2.2
    simp only [Walk.length_append, Walk.length_cons]; omega

/-- In the connector zone no edge joins two external vertices. This is true
of the loop-erased lift as well, so erasure cannot produce a singleton edge. -/
private lemma external_length {x y : V} (hx : x ∉ P.S) (hy : y ∉ P.S) (hne : x ≠ y)
    (w : G.Walk x y) (he : ∀ e ∈ w.edges, Hits P.S e) : 2 ≤ w.length := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons hab w =>
    cases w with
    | nil =>
      obtain ⟨z,hz,hze⟩ := he _ (List.mem_cons_self ..)
      obtain rfl | rfl := Sym2.mem_iff.mp hze
      · exact (hx hz).elim
      · exact (hy hz).elim
    | cons _ _ => simp

open Classical in
lemma connect (hm : 1024 ≤ m) (hn : Fintype.card V ≤ m^1000001) {x y : V}
    (hx : x ∈ T.D \ P.S) (hy : y ∈ T.D \ P.S) (hne : x ≠ y)
    (hQ : P.Q.Reachable (color T x (mem_sdiff.mp hx).1) (color T y (mem_sdiff.mp hy).1))
    (F : ES V) (hf : F.card ≤ m^1007200) (lx : load F x ≤ m^920000) (ly : load F y ≤ m^920000) :
    ∃ q : G.Walk x y, q.IsPath ∧ 2 ≤ q.length ∧ q.length ≤ 4*T.r ∧
      q.edges.toFinset ⊆ Zone G P.S T.W \ F ∧ (∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ P.S) := by
  obtain ⟨p,hp⟩ := hQ.exists_isPath
  have hlen : p.length < T.r := by simpa only [Fintype.card_fin] using hp.length_lt
  let B := {z | z = x ∨ z = y ∨ z ∈ P.S}
  have hB : (P.S : Set V) ⊆ B := fun _ h => Or.inr (Or.inr h)
  obtain ⟨w,hl,hIn⟩ := P.lift hm hn F hf hB p (port_color T x (mem_sdiff.mp hx).1)
    (port_color T y (mem_sdiff.mp hy).1) (Or.inl rfl) (Or.inr (Or.inl rfl)) lx ly
  have hq := hIn.bypass
  refine ⟨w.bypass,w.bypass_isPath,?_,w.length_bypass_le_length.trans (by omega),
    fun e he => hq.edges e (List.mem_toFinset.mp he),hq.verts⟩
  exact P.external_length (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 hne _ fun e he =>
    (mem_filter.mp (mem_sdiff.mp (hq.edges e he)).1).2.1

end EG.Routing.Pool
