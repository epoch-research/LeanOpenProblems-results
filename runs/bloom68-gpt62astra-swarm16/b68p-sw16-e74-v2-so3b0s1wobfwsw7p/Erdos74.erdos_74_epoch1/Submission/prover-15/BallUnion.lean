import FormalConjecturesUtil

/-! # Parity coloring near a finite set of centers

Two centers are connected in the auxiliary graph when they have a walk of length
at most `2*r+1` between them. Thus adjacent vertices in the neighborhood have
centers in the same component, and that component has short diameter. -/

namespace Erdos74
open SimpleGraph

/-- The union of `m` radius-`r` balls is bipartite if the ambient graph
has no odd closed walks of length `≤ (2*m+1)*(2*r+1)`. -/
theorem color_balls_poly {V : Type*} (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ (2*S.card+1)*(2*r+1) → Even p.length) :
    ∃ c : V → Fin 2, ∀ {x y : V}, (∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r) →
      (∃ a ∈ S, ∃ p : G.Walk a y, p.length ≤ r) → G.Adj x y → c x ≠ c y := by
  classical
  let d := 2*r+1
  let H : SimpleGraph (↥S) :=
    { Adj := fun a b => a ≠ b ∧ ∃ p : G.Walk (a : V) b, p.length ≤ d
      symm := ⟨fun _ _ ⟨hn, p, hp⟩ => ⟨hn.symm, p.reverse, by simpa using hp⟩⟩
      loopless := ⟨fun a ⟨hn, _⟩ => hn rfl⟩ }
  have stretch {a b : ↥S} (p : H.Walk a b) :
      ∃ q : G.Walk (a : V) b, q.length ≤ p.length * d := by
    induction p with
    | nil => exact ⟨Walk.nil, by simp⟩
    | cons h p ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨s, hs⟩ := h.2
      refine ⟨s.append q, ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  let D (x : V) := ∃ a : ↥S, ∃ p : G.Walk (a : V) x, p.length ≤ r
  let a (x : V) (hx : D x) : ↥S := hx.choose
  let comp (x : V) (hx : D x) := H.connectedComponentMk (a x hx)
  let root (x : V) (hx : D x) : ↥S := (comp x hx).out
  have hw (x : V) (hx : D x) : ∃ p : G.Walk (root x hx : V) x,
      p.length ≤ S.card * d + r := by
    have hreach : H.Reachable (root x hx) (a x hx) :=
      ConnectedComponent.exact (comp x hx).out_eq
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    have hlen : p.length < S.card := by simpa using hp.length_lt
    obtain ⟨q, hq⟩ := stretch p
    obtain ⟨v, hv⟩ := hx.choose_spec
    refine ⟨q.append v, ?_⟩
    rw [Walk.length_append]
    exact Nat.add_le_add (le_trans hq (Nat.mul_le_mul_right d hlen.le)) hv
  let path (x : V) (hx : D x) := (hw x hx).choose
  let color (x : V) : Fin 2 := if hx : D x then ⟨(path x hx).length % 2, by omega⟩ else 0
  refine ⟨color, ?_⟩
  rintro x y ⟨ax, ha, px, hpx⟩ ⟨ay, hb, py, hpy⟩ hxy hc
  have hx : D x := ⟨⟨ax, ha⟩, px, hpx⟩
  have hy : D y := ⟨⟨ay, hb⟩, py, hpy⟩
  have hcomp : comp x hx = comp y hy := by
    by_cases hsame : a x hx = a y hy
    · exact congrArg H.connectedComponentMk hsame
    · apply ConnectedComponent.connectedComponentMk_eq_of_adj
      obtain ⟨px, hpx⟩ := hx.choose_spec
      obtain ⟨py, hpy⟩ := hy.choose_spec
      refine ⟨hsame, px.append (.cons hxy py.reverse), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse]
      dsimp [d]
      omega
  have hroot : root x hx = root y hy := congrArg Quot.out hcomp
  let px := path x hx
  let py := path y hy
  let q : G.Walk (root x hx : V) (root x hx) := px.append (.cons hxy
    (py.reverse.copy rfl (congrArg Subtype.val hroot.symm)))
  have hq : q.length = px.length + (py.length + 1) := by simp [q]
  have hpx := (hw x hx).choose_spec
  change px.length ≤ S.card*d+r at hpx
  have hpy := (hw y hy).choose_spec
  change py.length ≤ S.card*d+r at hpy
  have hbound : q.length ≤ (2*S.card+1)*(2*r+1) := by
    rw [hq]
    dsimp [d] at hpx hpy
    nlinarith
  obtain ⟨m, hm⟩ := h _ q hbound
  have hc' := congrArg Fin.val hc
  simp only [color, dif_pos hx, dif_pos hy] at hc'
  change px.length % 2 = py.length % 2 at hc'
  omega

end Erdos74
