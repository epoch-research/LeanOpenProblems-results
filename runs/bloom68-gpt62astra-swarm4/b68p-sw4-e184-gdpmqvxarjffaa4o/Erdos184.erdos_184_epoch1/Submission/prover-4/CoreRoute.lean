import Submission.CoreCut

/-!
# Short routes in a cut-dense graph after deletions

Every radius-`t` ball in a `CutDense G t` graph contains strictly more than half
of the vertices. This gives a path of length at most `2*t` in the graph, and at
most `4*t` after a sufficiently small number of edge and vertex deletions.
-/

namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Finite closed walk ball, excluding unreachable vertices. -/
noncomputable def routeBall (G : SimpleGraph V) (x : V) (r : ℕ) : Finset V :=
  Finset.univ.filter fun y => ∃ p : G.Walk x y, p.length ≤ r

theorem mem_routeBall {G : SimpleGraph V} {x y : V} {r : ℕ} :
    y ∈ routeBall G x r ↔ ∃ p : G.Walk x y, p.length ≤ r := by
  simp [routeBall]

theorem routeBall_self (G : SimpleGraph V) (x : V) (r : ℕ) : x ∈ routeBall G x r :=
  mem_routeBall.mpr ⟨.nil, Nat.zero_le _⟩

theorem routeBall_mono (G : SimpleGraph V) (x : V) {i j : ℕ} (hle : i ≤ j) :
    routeBall G x i ⊆ routeBall G x j := by
  intro y hy
  obtain ⟨p, hp⟩ := mem_routeBall.mp hy
  exact mem_routeBall.mpr ⟨p, hp.trans hle⟩

theorem routeBall_step {G : SimpleGraph V} {x v w : V} {r : ℕ}
    (hv : v ∈ routeBall G x r) (hvw : G.Adj v w) : w ∈ routeBall G x (r + 1) := by
  obtain ⟨p, hp⟩ := mem_routeBall.mp hv
  exact mem_routeBall.mpr
    ⟨p.concat hvw, by simpa only [Walk.length_concat] using Nat.succ_le_succ hp⟩

variable [DecidableEq V] {G H : SimpleGraph V} {t d : ℕ}

/-- A nonempty side of a dense cut must send edges to many different targets. -/
theorem CutDense.card_compl_le_mul_boundary (hG : CutDense G t) (S T : Finset V)
    (hS : S.Nonempty) (hbound : ∀ v ∈ S, ∀ w ∉ S, G.Adj v w → w ∈ T) :
    Sᶜ.card ≤ t * T.card := by
  classical
  have hcross : cross G S Sᶜ ≤ S.card * T.card := by
    rw [cross, ← Finset.card_product]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz, hadj⟩ := Finset.mem_filter.mp hz
    obtain ⟨hv, hw⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨hv, hbound _ hv _ (Finset.mem_compl.mp hw) hadj⟩
  apply Nat.le_of_mul_le_mul_left (c := S.card) _ (Finset.card_pos.mpr hS)
  calc
    _ ≤ _ := hG S
    _ ≤ _ := Nat.mul_le_mul_left t hcross
    _ = _ := by ring

/-- One ball step adds at least a `1/t` share of its complement. -/
theorem CutDense.routeBall_gain (hG : CutDense G t) (x : V) (r : ℕ) :
    (routeBall G x r)ᶜ.card ≤ t * (routeBall G x (r + 1) \ routeBall G x r).card := by
  exact hG.card_compl_le_mul_boundary _ _ ⟨x, routeBall_self G x r⟩
    (fun _ hv _ hw hadj => Finset.mem_sdiff.mpr ⟨routeBall_step hv hadj, hw⟩)

/-- If the radius-`t` ball were still small, the gains through its first `t` steps
and the contribution from the center would already exceed half the graph. -/
theorem CutDense.lt_two_mul_routeBall_card (hG : CutDense G t) (ht : 1 ≤ t) (x : V) :
    Fintype.card V < 2 * (routeBall G x t).card := by
  let n := Fintype.card V
  let B := routeBall G x
  have lower (r : ℕ) : 2 * (B r).card ≤ n →
      n * r + 2 * t ≤ 2 * t * (B r).card := by
    induction r with
    | zero =>
      intro _
      have hpos : 1 ≤ (B 0).card := Finset.card_pos.mpr ⟨x, routeBall_self G x 0⟩
      simpa only [Nat.mul_one, Nat.mul_zero, Nat.zero_add] using Nat.mul_le_mul_left (2 * t) hpos
    | succ r ih =>
      intro hsmall
      have hsub : B r ⊆ B (r + 1) := routeBall_mono G x (Nat.le_succ r)
      have hle := Finset.card_le_card hsub
      have hr : 2 * (B r).card ≤ n := by omega
      have hcomp : n ≤ 2 * (B r)ᶜ.card := by
        have heq : (B r).card + (B r)ᶜ.card = n := Finset.card_add_card_compl _
        omega
      have hgain : n ≤ 2 * t * (B (r + 1) \ B r).card := by
        calc
          _ ≤ _ := hcomp
          _ ≤ 2 * (t * (B (r + 1) \ B r).card) := Nat.mul_le_mul_left 2 (hG.routeBall_gain x r)
          _ = _ := by ring
      calc
        _ = (n * r + 2 * t) + n := by ring
        _ ≤ 2 * t * (B r).card + 2 * t * (B (r + 1) \ B r).card := Nat.add_le_add (ih hr) hgain
        _ = _ := by
          rw [← Nat.mul_add, Nat.add_comm (B r).card, Finset.card_sdiff_add_card_eq_card hsub]
  by_contra! hsmall
  change 2 * (B t).card ≤ n at hsmall
  have hlow := lower t hsmall
  have hupp := Nat.mul_le_mul_left t hsmall
  nlinarith only [hlow, hupp, ht]

/-- Two radius-`t` balls meet, yielding a short simple path for any endpoints. -/
theorem CutDense.exists_short_path (hG : CutDense G t) (ht : 1 ≤ t) (x y : V) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 2 * t := by
  classical
  have hcard : (Finset.univ : Finset V).card < (routeBall G x t).card + (routeBall G y t).card := by
    rw [Finset.card_univ]
    have := hG.lt_two_mul_routeBall_card ht x
    have := hG.lt_two_mul_routeBall_card ht y
    omega
  obtain ⟨z, hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ _) (Finset.subset_univ _) hcard
  obtain ⟨p, hp⟩ := mem_routeBall.mp (Finset.mem_inter.mp hz).1
  obtain ⟨q, hq⟩ := mem_routeBall.mp (Finset.mem_inter.mp hz).2
  let w := p.append q.reverse
  refine ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans ?_⟩
  dsimp only [w]
  rw [Walk.length_append, Walk.length_reverse]
  omega

theorem CutDense.ediam_le (hG : CutDense G t) (ht : 1 ≤ t) :
    G.ediam ≤ (2 * t : ℕ) := by
  apply SimpleGraph.ediam_le_of_edist_le
  intro u v
  obtain ⟨p, _, hp⟩ := hG.exists_short_path ht u v
  exact p.edist_le.trans (by exact_mod_cast hp)

omit [Fintype V] in
/-- View a route found in an induced graph as a path in the original graph,
retaining the support invariant. -/
theorem exists_short_path_in_of_cutDense (K : Set V) [Fintype K]
    (hK : CutDense (H.induce K) t) (ht : 1 ≤ t) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ p : H.Walk x y, p.IsPath ∧ p.length ≤ 2 * t ∧ ∀ z ∈ p.support, z ∈ K := by
  let e := SimpleGraph.Embedding.induce (G := H) K
  obtain ⟨p, hp, hlen⟩ := hK.exists_short_path ht ⟨x, hx⟩ ⟨y, hy⟩
  have hsupp (z : V) (hz : z ∈ (p.map e.toHom).support) : z ∈ K := by
    rw [Walk.support_map] at hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact u.property
  exact ⟨p.map e.toHom, Walk.IsPath.map (f := e.toHom) e.injective hp,
    (Walk.length_map e.toHom p).le.trans hlen, hsupp⟩

variable [∀ v, Fintype (G.neighborSet v)] [∀ v, Fintype (H.neighborSet v)]

/-- Short routing after deletions with the sharper budget, measuring loss only at
surviving vertices. -/
theorem CutDense.exists_short_path_avoiding' (hG : CutDense G t) (blocked : Finset V)
    (hloss : ∀ v ∉ blocked, (G.neighborFinset v \ H.neighborFinset v).card ≤ d)
    (ht : 1 ≤ t) (hsize : 4 * t * (d + blocked.card) ≤ Fintype.card V)
    {x y : V} (hx : x ∉ blocked) (hy : y ∉ blocked) :
    ∃ p : H.Walk x y, p.IsPath ∧ p.length ≤ 4 * t ∧ ∀ z ∈ p.support, z ∉ blocked := by
  have hK := hG.induce_compl_of_loss' blocked hloss hsize
  obtain ⟨p, hp, hlen, hsup⟩ := exists_short_path_in_of_cutDense _ hK (by omega)
    (x := x) (y := y) (Finset.mem_compl.mpr hx) (Finset.mem_compl.mpr hy)
  exact ⟨p, hp, by omega, fun z hz => Finset.mem_compl.mp (hsup z hz)⟩

/-- The slack-constant interface for routing while avoiding a blocked set. -/
theorem CutDense.exists_short_path_avoiding (hG : CutDense G t) (blocked : Finset V)
    (hloss : ∀ v, (G.neighborFinset v \ H.neighborFinset v).card ≤ d)
    (ht : 1 ≤ t) (hsize : 20 * t * (d + blocked.card + 1) ≤ Fintype.card V)
    {x y : V} (hx : x ∉ blocked) (hy : y ∉ blocked) :
    ∃ p : H.Walk x y, p.IsPath ∧ p.length ≤ 20 * t ∧ ∀ z ∈ p.support, z ∉ blocked := by
  have hsize' : 4 * t * (d + blocked.card) ≤ Fintype.card V := by
    nlinarith only [hsize, Nat.zero_le (t * (d + blocked.card))]
  obtain ⟨p, hp, hlen, hsup⟩ := hG.exists_short_path_avoiding' blocked
    (fun v _ => hloss v) ht hsize' hx hy
  exact ⟨p, hp, by omega, hsup⟩

end EG184
