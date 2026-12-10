import Submission.Setup
import Submission.Far
import Submission.Routing
import Submission.Compact
import Submission.Budgets
import Submission.Isolation

/-!
# The linear cycle/edge partition bound

The intermediate result is `Bands.Isolation`: for an absolute cost proportional to the
order, all but a subgraph on at most half the vertices can be paid for. Applying it to
that subgraph, on its own vertex set, gives a geometric series rather than a new
full-order charge in each round.

* `Setup` groups vertices by original degree. Vertices in each band reserve edges to a
  small set of heads. The orientation used to select those edges makes the reservations
  disjoint. Nonreserved edges are classified by their lower endpoint band.
* A band and its nearby bands, together with receivers of many edges from the band,
  form a compact call. The sum of these orders is linear. `Compact` reduces the edge
  count, defers edges internal to a small set of high-degree vertices, and uses reserved
  edges to close paths in the remaining bounded-degree graph.
* For edges to sparse receivers in much higher bands, `Far` extends each edge at its
  receiver to a reserved head. `Routing` partitions the extended graph using `IncBound`,
  a bipartite estimate linear in the number of rows plus a polynomial degree factor
  times the number of heads. This charges no separate order term for those receivers.
* `Budgets` sums the head costs and handles unused reservations. `Isolation` combines
  the disjoint edge certificates; only the compact calls defer edges.
-/
namespace EG
open Finset
universe u

private theorem isolate : ∃ C, Bands.Isolation.{u} C :=
  Bands.exists_isolation_of_parts Bands.exists_setup Bands.exists_compactPay
    (Bands.exists_farPay_of_routeBound Bands.exists_routeBound) Bands.exists_cleanup Bands.exists_totals

private def liftSym {V W : Type*} (f : V ↪ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

private theorem links_map {V W : Type*} (f : V ↪ W) : ∀ l : List V,
    links (l.map f) = (links l).map (liftSym f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => congrArg (List.cons s(f a,f b)) (links_map f (b :: l))

private theorem ed_map {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W) (l : List V) :
    ed (l.map f) = (ed l).map (liftSym f) := by
  ext e; simp [ed, links_map]

theorem Pay.embed {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    {E : Ed V} {k : ℕ} (p : Pay E k) : Pay (E.map (liftSym f)) k := by
  induction p with
  | empty => simpa using (Pay.empty (V := W))
  | one e => simpa using Pay.one (liftSym f e)
  | cycle h =>
    obtain ⟨a,l,hn,hl,rfl⟩ := h
    apply Pay.cycle
    refine ⟨f a,l.map f,hn.map f.injective,by simpa using hl,?_⟩
    rw [← ed_map, List.map_append]; rfl
  | add _ _ hs ih jh =>
    rw [map_union]; apply ih.add jh
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    obtain ⟨b,hb,hab⟩ := mem_map.mp he'
    exact Finset.disjoint_left.mp hs ha ((liftSym f).injective hab ▸ hb)
  | mono _ h ih => exact ih.mono h

private theorem induction_step {C : ℕ} (hc : Bands.Isolation.{u} C) (n : ℕ) :
    ∀ {V : Type u} [DecidableEq V] [Fintype V], Fintype.card V = n →
    ∀ E : Ed V, Simple E → Pay E ((2*C)*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hv E hs
    by_cases h0 : n = 0
    · have := Fintype.card_eq_zero_iff.mp (hv.trans h0)
      have he : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e => isEmptyElim e
      rw [he,h0,Nat.mul_zero]; exact .empty
    obtain ⟨P,F,hF,hon,hpc,paid⟩ := hc E hs
    let f : P ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let F' : Ed P := univ.filter (fun e => liftSym f e ∈ F)
    have eqn : F'.map (liftSym f) = F := by
      ext e; constructor
      · intro he
        obtain ⟨d,hd,rfl⟩ := mem_map.mp he
        exact (mem_filter.mp hd).2
      · induction e using Sym2.ind with | h x y =>
          intro hxy; obtain ⟨hx,hy⟩ := hon _ _ hxy
          let d : Sym2 P := s(⟨x,hx⟩,⟨y,hy⟩)
          exact mem_map.mpr ⟨d, mem_filter.mpr ⟨mem_univ _,hxy⟩, rfl⟩
    have simple' : Simple F' := by
      intro v hd
      exact hs v.val (hF (mem_filter.mp hd).2)
    have psmall : P.card < n := by omega
    have pp : Pay F ((2*C)*P.card) := eqn ▸
      (ih P.card psmall (Fintype.card_coe P) F' simple').embed f
    apply (Pay.union_sdiff hF pp paid).mono
    rw [hv] at hpc ⊢
    have hh := Nat.mul_le_mul_left C hpc
    nlinarith

/-- An absolute linear bound, stated on unordered edge sets. -/
theorem linear_bound : ∃ B : ℕ, ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (E : Ed V), Simple E → Pay E (B * Fintype.card V) := by
  obtain ⟨C,h⟩ := isolate.{u}
  exact ⟨2*C,fun E hs => induction_step h _ rfl E hs⟩

end EG
