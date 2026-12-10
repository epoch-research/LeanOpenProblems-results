import FormalConjecturesUtil

/-! # Coloring a graph in finitely many bounded ambient balls -/
open SimpleGraph
namespace Erdos74.Disproof
universe u v
variable {V : Type u} {W : Type v}

/-- If the image of each connected component fits in an ambient walk ball,
and the ambient graph has no odd closed walk up to twice the radius plus one,
then the graph is bipartite. -/
theorem bip_of_bounded_roots {J : SimpleGraph W} {H : SimpleGraph V} (φ : J →g H) {d L : ℕ}
    (hroot : ∀ c : J.ConnectedComponent, ∃ r : V, ∀ y : c, ∃ p : H.Walk r (φ y.1), p.length ≤ d)
    (hbound : 2*d+1 ≤ L)
    (heven : ∀ x (p : H.Walk x x), p.length ≤ L → Even p.length) : J.IsBipartite := by
  classical
  apply colorable_iff_forall_connectedComponent.2
  intro c
  obtain ⟨r, h⟩ := hroot c
  choose p hp using h
  use fun y ↦ (⟨(p y).length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  intro y z hyz hEq
  have ha : H.Adj (φ y.1) (φ z.1) := φ.map_rel hyz
  let loop := ((p y).concat ha).append (p z).reverse
  have hlen : loop.length = (p y).length + 1 + (p z).length := by
    simp [loop]
  have hle : loop.length ≤ L := by have := hp y; have := hp z; omega
  have := heven r loop hle
  have hmod := congrArg Fin.val hEq
  change (p y).length % 2 = (p z).length % 2 at hmod
  rcases this with ⟨b,hb⟩
  omega

/-- Induced-set version using ambient paths for pairs of reachable layer vertices. -/
theorem bip_of_ambient_diameter {G H : SimpleGraph V} {S : Set V} {d L : ℕ}
    (hle : ∀ {x y : S}, (G.induce S).Adj x y → H.Adj x.1 y.1)
    (hdiam : ∀ x y : S, (G.induce S).Reachable x y → ∃ p : H.Walk x.1 y.1, p.length ≤ d)
    (hbound : 2*d+1 ≤ L) (heven : ∀ x (p : H.Walk x x), p.length ≤ L → Even p.length) :
    (G.induce S).IsBipartite := by
  let φ : G.induce S →g H := ⟨Subtype.val, hle⟩
  apply bip_of_bounded_roots φ _ hbound heven
  intro c
  obtain ⟨x, hx⟩ := c.nonempty_supp
  refine ⟨x.1, fun y ↦ hdiam x y.1 ?_⟩
  apply ConnectedComponent.eq.mp
  exact hx.trans y.property.symm

/-- Reachability maps forward under a vertex map; an edge collapsed to a point
causes no difficulty. -/
private theorem map_reach31 {U : Type*} {J : SimpleGraph W} (a : W → U) {x y : W}
    (p : J.Walk x y) : (J.map a).Reachable (a x) (a y) := by
  induction p with
  | nil => rfl
  | @cons x y z h _ ih =>
    apply Reachable.trans _ ih
    by_cases he : a x = a y
    · rw [he]
    · exact (map_adj_apply' h he).reachable

/-- Substitute an ambient walk for each edge of a walk in a finite quotient graph. -/
private theorem lift_walk31 {U : Type*} {K : SimpleGraph U} {H : SimpleGraph V}
    (b : U → V) (s : ℕ) (hshort : ∀ {a a'}, K.Adj a a' → ∃ p : H.Walk (b a) (b a'), p.length ≤ s)
    {z z' : U} (p : K.Walk z z') : ∃ q : H.Walk (b z) (b z'), q.length ≤ s*p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons ha p ih =>
    obtain ⟨p₀, h₀⟩ := hshort ha
    obtain ⟨p₁, h₁⟩ := ih
    exact ⟨p₀.append p₁, by simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add h₀ h₁⟩

/-- A finite bounded-radius cover of all vertices' images bounds the ambient
radius of each connected component by the number of centers times the hop scale. -/
theorem bip_of_ball_cover31 {J : SimpleGraph W} {H : SimpleGraph V} (φ : J →g H)
    (F : Finset V) {r L : ℕ}
    (hcover : ∀ x : W, ∃ t : F, ∃ p : H.Walk t.val (φ x), p.length ≤ r)
    (hbound : (2*r+1)*(2*F.card+1) ≤ L)
    (heven : ∀ z (p : H.Walk z z), p.length ≤ L → Even p.length) : J.IsBipartite := by
  classical
  choose a p hp using hcover
  let b : F → V := Subtype.val
  have hshort : ∀ {t t' : F}, (J.map a).Adj t t' → ∃ q : H.Walk (b t) (b t'), q.length ≤ 2*r+1 := by
    rintro t t' ⟨_, x, y, hxy, rfl, rfl⟩
    refine ⟨((p x).concat (φ.map_rel hxy)).append (p y).reverse, ?_⟩
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have := hp x; have := hp y; omega
  apply bip_of_bounded_roots φ (d := (2*r+1)*F.card+r) _ _ heven
  · intro c
    obtain ⟨x, hx⟩ := c.nonempty_supp
    refine ⟨b (a x), fun y ↦ ?_⟩
    have hr : J.Reachable x y.1 := ConnectedComponent.eq.mp (hx.trans y.property.symm)
    obtain ⟨w, hw⟩ := (map_reach31 a hr.some).exists_isPath
    obtain ⟨q, hq⟩ := lift_walk31 b _ hshort w
    have hlen : w.length ≤ F.card := by simpa using hw.length_lt.le
    refine ⟨q.append (p y.1), ?_⟩
    rw [Walk.length_append]
    exact Nat.add_le_add (hq.trans <| Nat.mul_le_mul_left _ hlen) (hp y.1)
  · convert hbound using 1; ring

end Erdos74.Disproof
