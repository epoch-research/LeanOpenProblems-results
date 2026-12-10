import FormalConjecturesUtil

/-! Tickets encode their entire strict past. An address registered by a ticket number
at an early event is unique along any later transcript. -/
namespace Erdos595.Trace
open SimpleGraph
universe u v w z
structure Event (R : Type v) (T : Type w) (B : Type z) where
  winner : Option R
  assign : R × T ↪ B

structure Ticket (I : Type u) [LT I] (R : Type v) (T : Type w) (B : Type z) where
  time : I
  past : (i : I) → i < time → Event R T B
  index : B

structure Geometry (I : Type u) (R : Type v) (T : Type w) where
  birth : R → I
  scheduled : I → R → Prop
  prefixRole : R → R → Prop
  bit : T → I → Prop

variable {I : Type u} [LinearOrder I] {R : Type v} {T : Type w} {B : Type z}
variable (D : Geometry I R T)

structure Tested (x : Ticket I R T B) (a : R × T) : Prop where
  born : D.birth a.1 ≤ x.time
  scheduled : D.scheduled x.time a.1
  on : D.bit a.2 x.time
  live : ∀ j (_born : D.birth a.1 ≤ j) (hj : j < x.time),
    D.bit a.2 j ↔ (x.past j hj).winner = some a.1

structure EdgeCert (x y : Ticket I R T B) where
  lt : x.time < y.time
  agrees : ∀ j (hj : j < x.time), x.past j hj = y.past j (hj.trans lt)
  addr : R × T
  tested : Tested D y addr
  beforeBirth : x.time < D.birth addr.1
  source : ∃ u, (y.past x.time lt).winner = some u ∧ D.prefixRole u addr.1
  key : (y.past x.time lt).assign addr = x.index

def graph : SimpleGraph (Ticket I R T B) where
  Adj x y := Nonempty (EdgeCert D x y) ∨ Nonempty (EdgeCert D y x)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by rintro x (⟨e⟩ | ⟨e⟩) <;> exact (lt_irrefl _) (Classical.choice e).lt⟩

theorem same_address {x y z : Ticket I R T B} (a : EdgeCert D x y)
    (b : EdgeCert D x z) (c : EdgeCert D y z) : a.addr = b.addr := by
  apply (z.past x.time b.lt).assign.injective
  have k := a.key
  rw [c.agrees x.time a.lt] at k
  exact k.trans b.key.symm

theorem triangle_winner {x y z : Ticket I R T B} (a : EdgeCert D x y)
    (b : EdgeCert D x z) (c : EdgeCert D y z) :
    (z.past y.time c.lt).winner = some b.addr.1 := by
  have aa := same_address D a b c
  have test := a.tested
  rw [aa] at test
  exact (b.tested.live y.time test.born c.lt).mp test.on

private theorem sorted_noFour {x y z q : Ticket I R T B}
    (xy : EdgeCert D x y) (xz : EdgeCert D x z) (xq : EdgeCert D x q)
    (yz : EdgeCert D y z) (yq : EdgeCert D y q) (zq : EdgeCert D z q) : False := by
  have roles := Option.some.inj ((triangle_winner D xz xq zq).symm.trans
    (triangle_winner D yz yq zq))
  have born := xy.tested.born
  rw [same_address D xy xq yq, roles] at born
  exact (not_lt_of_ge born) yq.beforeBirth

private theorem edge_if_lt {x y : Ticket I R T B}
    (e : (graph (B:=B) D).Adj x y) (hlt : x.time < y.time) : Nonempty (EdgeCert D x y) :=
  e.resolve_right fun ⟨b⟩ => (not_lt_of_ge hlt.le) b.lt

private theorem edge_ne {x y : Ticket I R T B}
    (e : (graph (B:=B) D).Adj x y) : x.time ≠ y.time := by
  rcases e with ⟨a⟩ | ⟨a⟩
  · exact (Classical.choice a).lt.ne
  · exact (Classical.choice a).lt.ne.symm

set_option maxHeartbeats 1000000 in
theorem graph_cliqueFree : (graph (B:=B) D).CliqueFree 4 := by
  classical
  by_contra ht
  let f := topEmbeddingOfNotCliqueFree ht
  have adj (i j : Fin 4) (h : i ≠ j) : (graph (B:=B) D).Adj (f i) (f j) :=
    f.map_adj_iff.mpr h
  let rank (i : Fin 4) : I := (f i).time
  have inj : Function.Injective rank := fun i j he =>
    Classical.byContradiction fun ne => (edge_ne D (adj i j ne)) he
  let e : Fin 4 ≃ Fin 4 := Tuple.sort rank
  have hs : StrictMono (rank ∘ e) := ((Tuple.monotone_sort rank).strictMono_of_injective
    (inj.comp e.injective))
  have up (i j : Fin 4) (h : i < j) : EdgeCert D (f (e i)) (f (e j)) :=
    Classical.choice (edge_if_lt D (adj _ _ (e.injective.ne h.ne)) (hs h))
  exact sorted_noFour D (up 0 1 (by decide)) (up 0 2 (by decide)) (up 0 3 (by decide))
    (up 1 2 (by decide)) (up 1 3 (by decide)) (up 2 3 (by decide))

end Erdos595.Trace
