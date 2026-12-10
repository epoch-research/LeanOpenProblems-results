import Submission.GraphCore

/-!
# Capped distance to a finite set

`radial G S cap v` is the length of a shortest walk from `v` to `S`, capped at
`cap`. In particular, vertices not connected to `S` have radial value `cap`.
It is one-Lipschitz along edges and along walks, without connectivity assumptions.

For a finite vertex type, `radialBall G S cap r` is its sublevel set at `r`.
When `r < cap`, every vertex of this ball has a walk of length at most `r` to
`S` entirely inside the ball. The theorem `radialBall_cover` gives the radius
cover of the nonisolated vertices needed for localized coloring arguments.
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u
variable {V : Type u}

noncomputable section

/-- Distance to `S`, with both long distances and unreachable vertices assigned `cap`. -/
def radial (G : SimpleGraph V) (S : Finset V) (cap : ℕ) (v : V) : ℕ := by
  classical
  exact Nat.find (show ∃ n : ℕ, Near G S n v ∨ n = cap from ⟨cap, Or.inr rfl⟩)

/-- The capped distance never exceeds its cap. -/
theorem radial_le_cap (G : SimpleGraph V) (S : Finset V) (cap : ℕ) (v : V) :
    radial G S cap v ≤ cap := by
  classical
  unfold radial
  exact Nat.find_min' _ (Or.inr rfl)

/-- Any walk witnessing nearness gives an upper bound, even above the cap. -/
theorem radial_le_of_near {G : SimpleGraph V} {S : Finset V} {cap r : ℕ} {v : V}
    (h : Near G S r v) : radial G S cap v ≤ r := by
  classical
  unfold radial
  exact Nat.find_min' _ (Or.inl h)

/-- Below the cap the radial value is witnessed by a walk to `S`. -/
theorem radial_spec (G : SimpleGraph V) (S : Finset V) (cap : ℕ) (v : V) :
    Near G S (radial G S cap v) v ∨ radial G S cap v = cap := by
  classical
  exact Nat.find_spec (show ∃ n : ℕ, Near G S n v ∨ n = cap from ⟨cap, Or.inr rfl⟩)

theorem near_of_radial_lt_cap {G : SimpleGraph V} {S : Finset V} {cap : ℕ} {v : V}
    (h : radial G S cap v < cap) : Near G S (radial G S cap v) v := by
  rcases radial_spec G S cap v with hn | heq
  · exact hn
  · omega

/-- Strictly below the cap, radial sublevel sets are exactly graph-distance balls. -/
theorem radial_le_iff_near {G : SimpleGraph V} {S : Finset V} {cap r : ℕ} {v : V}
    (hr : r < cap) : radial G S cap v ≤ r ↔ Near G S r v := by
  constructor
  · intro hv
    obtain ⟨s, hs, p, hp⟩ := near_of_radial_lt_cap (hv.trans_lt hr)
    exact ⟨s, hs, p, hp.trans hv⟩
  · exact radial_le_of_near

@[simp] theorem radial_eq_zero_of_mem (G : SimpleGraph V) (S : Finset V) (cap : ℕ)
    {v : V} (hv : v ∈ S) : radial G S cap v = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact radial_le_of_near ⟨v, hv, .nil, by simp⟩

@[simp] theorem radial_zero_cap (G : SimpleGraph V) (S : Finset V) (v : V) :
    radial G S 0 v = 0 :=
  Nat.eq_zero_of_le_zero (radial_le_cap G S 0 v)

@[simp] theorem radial_empty (G : SimpleGraph V) (cap : ℕ) (v : V) :
    radial G ∅ cap v = cap := by
  rcases radial_spec G ∅ cap v with ⟨s, hs, _⟩ | h
  · simp at hs
  · exact h

/-- With positive cap, only the centers have radial value zero. -/
theorem radial_eq_zero_iff {G : SimpleGraph V} {S : Finset V} {cap : ℕ} {v : V}
    (hcap : 0 < cap) : radial G S cap v = 0 ↔ v ∈ S := by
  constructor
  · intro hv
    obtain ⟨s, hs, p, hp⟩ := (radial_le_iff_near hcap).1 (Nat.le_of_eq hv)
    have hvs : v = s := p.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
    exact hvs ▸ hs
  · exact radial_eq_zero_of_mem G S cap

/-- The negated nearness condition is a strict lower bound on the radial value. -/
theorem lt_radial_iff_not_near {G : SimpleGraph V} {S : Finset V} {cap r : ℕ} {v : V}
    (hr : r < cap) : r < radial G S cap v ↔ ¬ Near G S r v := by
  rw [← not_le, radial_le_iff_near hr]

theorem lt_radial_of_not_near {G : SimpleGraph V} {S : Finset V} {cap r : ℕ} {v : V}
    (hr : r < cap) (hv : ¬ Near G S r v) : r < radial G S cap v :=
  (lt_radial_iff_not_near hr).2 hv

/-- In particular, a vertex outside radius `r` has value exactly `r + 1`
when the cap is `r + 1`. -/
theorem radial_succ_eq_of_not_near {G : SimpleGraph V} {S : Finset V} {r : ℕ} {v : V}
    (hv : ¬ Near G S r v) : radial G S (r + 1) v = r + 1 := by
  have hlt : r < radial G S (r + 1) v :=
    lt_radial_of_not_near (Nat.lt_succ_self r) hv
  have hle := radial_le_cap G S (r + 1) v
  omega

theorem lt_radial_succ_of_not_near {G : SimpleGraph V} {S : Finset V} {r : ℕ} {v : V}
    (hv : ¬ Near G S r v) : r < radial G S (r + 1) v :=
  lt_radial_of_not_near (Nat.lt_succ_self r) hv

/-- Capped distance changes by at most one along an edge, in either direction. -/
theorem radial_adj_le (G : SimpleGraph V) (S : Finset V) (cap : ℕ) {v w : V}
    (h : G.Adj v w) : radial G S cap v ≤ radial G S cap w + 1 := by
  by_cases hw : radial G S cap w < cap
  · obtain ⟨s, hs, p, hp⟩ := near_of_radial_lt_cap hw
    apply radial_le_of_near
    exact ⟨s, hs, .cons h p, by simpa using Nat.add_le_add_right hp 1⟩
  · have hv := radial_le_cap G S cap v
    omega

/-- The paired edge bounds, in the form used by palette splicing. -/
theorem radial_adj_bounds (G : SimpleGraph V) (S : Finset V) (cap : ℕ) {v w : V}
    (h : G.Adj v w) :
    radial G S cap v ≤ radial G S cap w + 1 ∧
      radial G S cap w ≤ radial G S cap v + 1 :=
  ⟨radial_adj_le G S cap h, radial_adj_le G S cap h.symm⟩

theorem radial_adj_dist_le (G : SimpleGraph V) (S : Finset V) (cap : ℕ) {v w : V}
    (h : G.Adj v w) : Nat.dist (radial G S cap v) (radial G S cap w) ≤ 1 := by
  have := radial_adj_bounds G S cap h
  simp only [Nat.dist]
  omega

/-- The difference of radial values is bounded by the length of any walk. -/
theorem radial_walk_dist_le (G : SimpleGraph V) (S : Finset V) (cap : ℕ) {v w : V}
    (p : G.Walk v w) : Nat.dist (radial G S cap v) (radial G S cap w) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
      calc
        Nat.dist (radial G S cap a) (radial G S cap c) ≤
            Nat.dist (radial G S cap a) (radial G S cap b) +
              Nat.dist (radial G S cap b) (radial G S cap c) :=
          Nat.dist.triangle_inequality _ _ _
        _ ≤ 1 + p.length := Nat.add_le_add (radial_adj_dist_le G S cap hab) ih
        _ = (Walk.cons hab p).length := by simp [Nat.add_comm]

/-- The same bound for a walk in any subgraph of `G`. -/
theorem radial_walk_dist_le_of_le {G H : SimpleGraph V} (hHG : H ≤ G)
    (S : Finset V) (cap : ℕ) {v w : V} (p : H.Walk v w) :
    Nat.dist (radial G S cap v) (radial G S cap w) ≤ p.length := by
  simpa using radial_walk_dist_le G S cap (p.mapLe hHG)

/-- Radial separation from all centers rules out a short walk to them,
including when the walk is required to lie in a smaller graph. -/
theorem not_near_of_radial_dist_of_le {G H : SimpleGraph V} (hHG : H ≤ G)
    (S T : Finset V) (cap r : ℕ) {v : V}
    (hfar : ∀ s ∈ T, r < Nat.dist (radial G S cap v) (radial G S cap s)) :
    ¬ Near H T r v := by
  rintro ⟨s, hs, p, hp⟩
  exact (not_le_of_gt (hfar s hs)) ((radial_walk_dist_le_of_le hHG S cap p).trans hp)

/-- A useful way to turn radial annulus separation into non-nearness. -/
theorem not_near_of_radial_dist (G : SimpleGraph V) (S T : Finset V) (cap r : ℕ)
    {v : V} (hfar : ∀ s ∈ T, r < Nat.dist (radial G S cap v) (radial G S cap s)) :
    ¬ Near G T r v :=
  not_near_of_radial_dist_of_le le_rfl S T cap r hfar

/-- A walk ending in `S` bounds the radial value of its initial vertex. -/
theorem radial_le_walk_length (G : SimpleGraph V) (S : Finset V) (cap : ℕ)
    {v s : V} (p : G.Walk v s) (hs : s ∈ S) : radial G S cap v ≤ p.length :=
  radial_le_of_near ⟨s, hs, p, le_rfl⟩

/-- Every vertex on a walk to `S` has radial value at most the walk's length:
use the suffix of the walk beginning at that vertex. -/
theorem radial_support_le_walk_length (G : SimpleGraph V) (S : Finset V) (cap : ℕ)
    {v s : V} (p : G.Walk v s) (hs : s ∈ S) {x : V} (hx : x ∈ p.support) :
    radial G S cap x ≤ p.length := by
  classical
  exact (radial_le_walk_length G S cap (p.dropUntil x hx) hs).trans
    (p.length_dropUntil_le_length hx)

/-- Below the cap there is a shortest walk to `S`, entirely within the
sublevel set of its initial radial value. -/
theorem radial_exists_walk_of_lt (G : SimpleGraph V) (S : Finset V) (cap : ℕ)
    {v : V} (hv : radial G S cap v < cap) :
    ∃ s ∈ S, ∃ p : G.Walk v s, p.length = radial G S cap v ∧
      ∀ x ∈ p.support, radial G S cap x ≤ radial G S cap v := by
  obtain ⟨s, hs, p, hp⟩ := near_of_radial_lt_cap hv
  refine ⟨s, hs, p, le_antisymm hp (radial_le_walk_length G S cap p hs), ?_⟩
  intro x hx
  exact (radial_support_le_walk_length G S cap p hs hx).trans hp

/-- A radial bound strictly below the cap has a witnessing walk whose entire
support satisfies the same bound. -/
theorem exists_walk_of_radial_le {G : SimpleGraph V} {S : Finset V} {cap r : ℕ}
    {v : V} (hr : r < cap) (hv : radial G S cap v ≤ r) :
    ∃ s ∈ S, ∃ p : G.Walk v s, p.length ≤ r ∧
      ∀ x ∈ p.support, radial G S cap x ≤ r := by
  obtain ⟨s, hs, p, hp, hsupport⟩ := radial_exists_walk_of_lt G S cap (hv.trans_lt hr)
  exact ⟨s, hs, p, hp.le.trans hv, fun x hx => (hsupport x hx).trans hv⟩

/-- The finite sublevel set of the capped distance function. -/
def radialBall [Fintype V] (G : SimpleGraph V) (S : Finset V) (cap r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => radial G S cap v ≤ r)

@[simp] theorem mem_radialBall [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (cap r : ℕ) (v : V) : v ∈ radialBall G S cap r ↔ radial G S cap v ≤ r := by
  classical
  simp [radialBall]

/-- All centers belong to every radial ball, even when the cap or radius is zero. -/
theorem subset_radialBall [Fintype V] (G : SimpleGraph V) (S : Finset V) (cap r : ℕ) :
    S ⊆ radialBall G S cap r := by
  intro v hv
  simp [radial_eq_zero_of_mem G S cap hv]

theorem radialBall_mono [Fintype V] (G : SimpleGraph V) (S : Finset V) (cap : ℕ)
    {r t : ℕ} (hrt : r ≤ t) : radialBall G S cap r ⊆ radialBall G S cap t := by
  intro v hv
  exact (mem_radialBall G S cap t v).2 (((mem_radialBall G S cap r v).1 hv).trans hrt)

theorem mem_radialBall_iff_near [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {cap r : ℕ} {v : V} (hr : r < cap) :
    v ∈ radialBall G S cap r ↔ Near G S r v := by
  rw [mem_radialBall, radial_le_iff_near hr]

/-- Below the cap, a vertex in the ball is near `S` in the restricted graph,
not just in the ambient graph. -/
theorem near_onSet_radialBall_of_mem [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (cap r : ℕ) (hr : r < cap) {v : V} (hv : v ∈ radialBall G S cap r) :
    Near (onSet G (radialBall G S cap r)) S r v := by
  obtain ⟨s, hs, p, hp, hsupport⟩ :=
    exists_walk_of_radial_le hr ((mem_radialBall G S cap r v).1 hv)
  have hedges : ∀ e, e ∈ p.edges → e ∈ (onSet G (radialBall G S cap r)).edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | hf a b =>
        intro he
        exact ⟨p.adj_of_mem_edges he,
          (mem_radialBall G S cap r a).2 (hsupport a (p.fst_mem_support_of_mem_edges he)),
          (mem_radialBall G S cap r b).2 (hsupport b (p.snd_mem_support_of_mem_edges he))⟩
  exact ⟨s, hs, p.transfer _ hedges, by simpa using hp⟩

theorem near_onSet_radialBall_of_radial_le [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (cap r : ℕ) (hr : r < cap) {v : V} (hv : radial G S cap v ≤ r) :
    Near (onSet G (radialBall G S cap r)) S r v :=
  near_onSet_radialBall_of_mem G S cap r hr ((mem_radialBall G S cap r v).2 hv)

/-- Restricting to the ball does not change nearness at its defining radius. -/
theorem near_onSet_radialBall_iff [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (cap r : ℕ) (hr : r < cap) (v : V) :
    Near (onSet G (radialBall G S cap r)) S r v ↔ Near G S r v := by
  constructor
  · rintro ⟨s, hs, p, hp⟩
    exact ⟨s, hs, p.mapLe (onSet_le G _), by simpa using hp⟩
  · intro hv
    exact near_onSet_radialBall_of_radial_le G S cap r hr (radial_le_of_near hv)

/-- The radius cover needed for the finite obstruction kernel: every nonisolated
vertex of the restricted graph is within radius `r` of `S` in that same graph. -/
theorem radialBall_cover [Fintype V] (G : SimpleGraph V) (S : Finset V) (cap r : ℕ)
    (hr : r < cap) :
    ∀ v, (∃ w, (onSet G (radialBall G S cap r)).Adj v w) →
      Near (onSet G (radialBall G S cap r)) S r v := by
  rintro v ⟨w, hw⟩
  exact near_onSet_radialBall_of_mem G S cap r hr hw.2.1

end
end Erdos74Counterexample
