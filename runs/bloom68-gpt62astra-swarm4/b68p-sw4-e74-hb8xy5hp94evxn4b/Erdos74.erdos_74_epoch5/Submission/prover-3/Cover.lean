import FormalConjecturesUtil

/-! Bipartition of a union of a bounded number of balls in a graph
without short closed walks of odd length. -/

open SimpleGraph

namespace Erdos74

variable {V : Type*}

/-- A walk to one of the centers can be cut at the first deleted edge.
Its initial part is still a walk to a center if the centers contain the
endpoints of all deleted edges. -/
theorem truncate_covered_walk (G : SimpleGraph V) (E : Finset (Sym2 V)) (T : Finset V)
    (hends : ∀ {a b}, s(a,b) ∈ E → a ∈ T) {x t : V} (p : G.Walk x t) (ht : t ∈ T) :
    ∃ y ∈ T, ∃ q : (G.deleteEdges (↑E : Set (Sym2 V))).Walk x y, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, ht, .nil, le_rfl⟩
  | @cons a b c hab p ih =>
    by_cases he : s(a,b) ∈ E
    · exact ⟨a, hends he, .nil, Nat.zero_le _⟩
    · obtain ⟨y, hy, q, hq⟩ := ih ht
      exact ⟨y, hy, .cons (deleteEdges_adj.mpr ⟨hab, he⟩) q, by simpa using hq⟩

/-- If two centers are near enough, allow a step between them. -/
private def centerGraph (H : SimpleGraph V) (T : Finset V) (k : ℕ) : SimpleGraph T where
  Adj a b := a ≠ b ∧ ∃ p : H.Walk a.1 b.1, p.length ≤ k
  symm := by
    constructor
    rintro a b ⟨hn, p, hp⟩
    exact ⟨hn.symm, p.reverse, by simpa using hp⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Lift steps on the center graph to short walks in the original graph. -/
private theorem lift_center_walk (H : SimpleGraph V) (T : Finset V) (k : ℕ) {a b : T}
    (p : (centerGraph H T k).Walk a b) : ∃ q : H.Walk a.1 b.1, q.length ≤ k * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons he p ih =>
    obtain ⟨q, hq⟩ := he.2
    obtain ⟨r, hr⟩ := ih
    refine ⟨q.append r, ?_⟩
    simp only [Walk.length_append, Walk.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- A set covered by `T.card` radius-`d` balls is bipartite if all sufficiently
short closed walks have even length. In a connected cluster of the balls one
can go to a chosen center in at most `(2*d+1)*T.card + d` steps. -/
theorem covered_bipartite (H : SimpleGraph V) (A : Set V) (T : Finset V) (d L : ℕ)
    (hcover : ∀ x ∈ A, ∃ t ∈ T, ∃ p : H.Walk x t, p.length ≤ d)
    (hsize : 2 * ((2*d+1)*T.card + d) + 1 ≤ L)
    (hpar : ∀ x (p : H.Walk x x), p.length ≤ L → Even p.length) :
    (H.induce A).IsBipartite := by
  classical
  let J := centerGraph H T (2 * d + 1)
  have hcov (x : A) : ∃ t : T, ∃ p : H.Walk x.1 t.1, p.length ≤ d := by
    obtain ⟨t, ht, p, hp⟩ := hcover x x.2
    exact ⟨⟨t,ht⟩, p, hp⟩
  choose center spoke spoke_len using hcov
  have hrep (C : J.ConnectedComponent) : ∃ t : T, J.connectedComponentMk t = C :=
    C.ind (fun v => ⟨v, rfl⟩)
  choose rep rep_mem using hrep
  let root (x : A) := rep (J.connectedComponentMk (center x))
  have root_eq {a b : A} (hab : H.Adj a.1 b.1) : root a = root b := by
    apply congrArg rep
    apply ConnectedComponent.sound
    by_cases heq : center a = center b
    · rw [heq]
    · apply Adj.reachable
      refine ⟨heq, ((spoke a).reverse.concat hab).append (spoke b), ?_⟩
      simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have := spoke_len a
      have := spoke_len b
      omega
  have short_root (x : A) : ∃ q : H.Walk (root x).1 x.1,
      q.length ≤ (2 * d + 1) * T.card + d := by
    have hr : J.Reachable (root x) (center x) := ConnectedComponent.exact (rep_mem _)
    obtain ⟨p, hp⟩ := hr.exists_isPath
    obtain ⟨r, hr⟩ := lift_center_walk H T _ p
    have hp' : p.length ≤ T.card := by simpa using hp.length_lt.le
    refine ⟨r.append (spoke x).reverse, ?_⟩
    simp only [Walk.length_append, Walk.length_reverse]
    exact Nat.add_le_add (hr.trans (Nat.mul_le_mul_left _ hp')) (spoke_len x)
  choose path bound using short_root
  refine ⟨Coloring.mk (fun x => (⟨(path x).length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro a b hab hcol
  have hmod : (path a).length % 2 = (path b).length % 2 := congrArg Fin.val hcol
  change H.Adj a.1 b.1 at hab
  have he := root_eq hab
  let p := (((path a).concat hab).append (path b).reverse).copy rfl (congrArg Subtype.val he.symm)
  have hlen : p.length = (path a).length + 1 + (path b).length := by simp [p, Walk.length_concat]
  have pa := hpar _ p (by rw [hlen]; have := bound a; have := bound b; omega)
  rw [Nat.even_iff, hlen] at pa
  omega

end Erdos74
