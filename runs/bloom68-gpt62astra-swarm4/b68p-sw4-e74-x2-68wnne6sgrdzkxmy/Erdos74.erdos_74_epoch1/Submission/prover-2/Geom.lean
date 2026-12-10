import FormalConjecturesUtil

/-! # Coloring bounded unions of metric balls -/

open SimpleGraph

namespace E74Geom

variable {V : Type*}

/-- The union of the closed `r`-balls around a finite collection of centers. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (x : V) : Prop :=
  ∃ s ∈ S, ∃ p : G.Walk s x, p.length ≤ r

variable {G H : SimpleGraph V} {S T : Finset V} {r r' : ℕ} {x y : V}

theorem near_self (hx : x ∈ S) : Near G S r x :=
  ⟨x, hx, .nil, Nat.zero_le _⟩

theorem Near.mono (hx : Near G S r x) (hS : S ⊆ T) (hr : r ≤ r') : Near G T r' x := by
  obtain ⟨a, ha, p, hp⟩ := hx
  exact ⟨a, hS ha, p, hp.trans hr⟩

theorem Near.adj (hx : Near G S r x) (h : G.Adj x y) : Near G S (r+1) y := by
  obtain ⟨a, ha, p, hp⟩ := hx
  exact ⟨a, ha, p.concat h, by simpa using Nat.succ_le_succ hp⟩

private theorem near_of_walk_to_center
    (hbad : ∀ {a b}, G.Adj a b → ¬ H.Adj a b → b ∈ S)
    {x s : V} (p : G.Walk x s) (hs : s ∈ S) : Near H S p.length x := by
  induction p with
  | nil => exact near_self hs
  | @cons a b c h p ih =>
    by_cases h' : H.Adj a b
    · exact (ih hs).adj h'.symm
    · exact near_self (hbad h.symm (fun hab => h' hab.symm))

private theorem expand_walk {A : Type*} (C : SimpleGraph A) (φ : A → V) (d : ℕ)
    (hφ : ∀ {a b}, C.Adj a b → ∃ p : H.Walk (φ a) (φ b), p.length ≤ d)
    {a b} (p : C.Walk a b) : ∃ q : H.Walk (φ a) (φ b), q.length ≤ d * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons h p ih =>
    obtain ⟨q, hq⟩ := hφ h
    obtain ⟨t, ht⟩ := ih
    exact ⟨q.append t, by simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add hq ht⟩

/-- On a bounded-radius component in a graph with no short odd closed walks, distances to
any origin have opposite parities across edges. -/
private theorem root_parity {R d : ℕ}
    (hshort : ∀ a (w : H.Walk a a), w.length ≤ R → Even w.length)
    (hR : 2*d+1 ≤ R) {u x y : V}
    (hx : ∃ p : H.Walk u x, p.length ≤ d) (hy : ∃ p : H.Walk u y, p.length ≤ d)
    (h : H.Adj x y) : H.dist u x % 2 ≠ H.dist u y % 2 := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  obtain ⟨px, hpx⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨py, hpy⟩ := q.reachable.exists_walk_length_eq_dist
  let w := (px.concat h).append py.reverse
  have hw : w.length = H.dist u x + 1 + H.dist u y := by simp [w,hpx,hpy]
  have dx := (dist_le p).trans hp
  have dy := (dist_le q).trans hq
  have he := Nat.even_iff.mp (hshort u w (by omega))
  omega

/-- A union of balls around few centers is locally 2-colorable after the short odd walks
have been hit.  Edges removed in passing from `G` to `H` have their endpoints among the
centers, so they do not disrupt coverage of the balls. -/
theorem color_near (S : Finset V) (r R : ℕ)
    (hbad : ∀ {a b}, G.Adj a b → ¬ H.Adj a b → b ∈ S)
    (hshort : ∀ a (w : H.Walk a a), w.length ≤ R → Even w.length)
    (hbound : 2 * ((2*r+1)*S.card + r) + 1 ≤ R) :
    ∃ c : V → Fin 2, ∀ {x y}, Near G S r x → Near G S r y → H.Adj x y → c x ≠ c y := by
  classical
  let U := {x : V // Near G S r x}
  have hcenter (x : U) : ∃ a : S, ∃ p : H.Walk (a : V) (x : V), p.length ≤ r := by
    obtain ⟨s, hs, p, hp⟩ := x.property
    obtain ⟨a, ha, q, hq⟩ := near_of_walk_to_center hbad p.reverse hs
    exact ⟨⟨a,ha⟩, q, hq.trans (by simpa using hp)⟩
  choose a p hp using hcenter
  let C : SimpleGraph S := {
    Adj s t := s ≠ t ∧ ∃ q : H.Walk (s:V) (t:V), q.length ≤ 2*r+1
    symm := ⟨by rintro s t ⟨hst, q, hq⟩; exact ⟨hst.symm, q.reverse, by simpa using hq⟩⟩
    loopless := ⟨by simp⟩ }
  let comp (x : U) := C.connectedComponentMk (a x)
  let rep (z : C.ConnectedComponent) : S := z.nonempty_supp.choose
  have rep_spec (z : C.ConnectedComponent) : C.connectedComponentMk (rep z) = z :=
    z.nonempty_supp.choose_spec
  have root_close (x : U) : ∃ q : H.Walk (rep (comp x) : V) (x : V),
      q.length ≤ (2*r+1)*S.card + r := by
    have hr : C.Reachable (rep (comp x)) (a x) := ConnectedComponent.exact (rep_spec (comp x))
    obtain ⟨w, hw⟩ := hr.exists_isPath
    have hl : w.length ≤ S.card := by simpa using hw.length_lt.le
    obtain ⟨t, ht⟩ := expand_walk C (fun c => (c : V)) (2*r+1) (fun h => h.2) w
    exact ⟨t.append (p x), by simpa using Nat.add_le_add (ht.trans (Nat.mul_le_mul_left _ hl)) (hp x)⟩
  have same_comp (x y : U) (hxy : H.Adj (x:V) y) : comp x = comp y := by
    by_cases he : a x = a y
    · simp [comp,he]
    · apply ConnectedComponent.connectedComponentMk_eq_of_adj
      exact ⟨he, ((p x).concat hxy).append (p y).reverse, by
        have := hp x
        have := hp y
        simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]; omega⟩
  let cU (x : U) : Fin 2 := ⟨H.dist (rep (comp x)) x.val % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨fun x => if h : Near G S r x then cU ⟨x,h⟩ else 0, ?_⟩
  intro x y hx hy hxy
  simp only [dif_pos hx, dif_pos hy]
  let xu : U := ⟨x,hx⟩
  let yu : U := ⟨y,hy⟩
  change cU xu ≠ cU yu
  apply Fin.ne_of_val_ne
  change H.dist _ _ % 2 ≠ H.dist _ _ % 2
  have he := same_comp xu yu hxy
  rw [he]
  have hxq := root_close xu
  rw [he] at hxq
  exact root_parity hshort hbound hxq (root_close yu) hxy

end E74Geom
