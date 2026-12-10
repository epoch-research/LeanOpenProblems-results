import Submission.Budget

/-!
# Bounded-radius edge-deletion certificates

The geometric clustering assertion is an explicit hypothesis.  The proof uses
short odd closed walks and finite unions of witnesses; it does not use minors,
cycle simplification, or a minimum edge-deletion cost.
-/

namespace Erdos74Proof

universe u
variable {V : Type u}

namespace Certificate

/-- A finite extended-distance bound supplies a genuinely short walk. -/
lemma short_walk {H : SimpleGraph V} {x y : V} {R : ℕ}
    (h : H.edist x y ≤ (R : ℕ∞)) :
    ∃ p : H.Walk x y, p.length ≤ R := by
  have hn : H.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top R) h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hn
  exact ⟨p, by exact_mod_cast (hp ▸ h)⟩

/-- The old centre together with all deleted-edge endpoints. -/
noncomputable def centers (c : V) (D : Finset (Sym2 V)) : Finset V := by
  classical
  exact insert c (edgeEndpoints D)

/-- On the way to `c`, stop just before the first deleted edge. -/
lemma near_centers_of_walk (H : SimpleGraph V) (D : Finset (Sym2 V))
    (c : V) {x : V} (p : H.Walk x c) :
    Near (H.deleteEdges (D : Set (Sym2 V)))
      (centers c D) p.length x := by
  classical
  induction p with
  | @nil u => exact ⟨u, by simp [centers], by simp⟩
  | @cons x y c hxy p ih =>
      by_cases hd : s(x, y) ∈ D
      · exact ⟨x, Finset.mem_insert_of_mem (mem_edgeEndpoints hd (by simp)), by simp⟩
      · obtain ⟨z, hz, hzy⟩ := ih
        refine ⟨z, hz, ?_⟩
        have hyx : (H.deleteEdges (D : Set (Sym2 V))).Adj y x :=
          (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hd⟩).symm
        calc
          (H.deleteEdges (D : Set (Sym2 V))).edist z x ≤
              (H.deleteEdges (D : Set (Sym2 V))).edist z y +
                (H.deleteEdges (D : Set (Sym2 V))).edist y x :=
            SimpleGraph.edist_triangle
          _ ≤ (p.length : ℕ∞) + 1 :=
            add_le_add hzy (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hyx))
          _ = ((SimpleGraph.Walk.cons hxy p).length : ℕ∞) := by simp

/-- The residual graph is covered by radius-`R` balls around the old centre and
all endpoints of deleted edges, on every vertex of the original support. -/
lemma residual_near (H : SimpleGraph V) (c : V) (R : ℕ)
    (hR : ∀ x, x ∈ H.support → H.edist c x ≤ (R : ℕ∞))
    (D : Finset (Sym2 V)) {x : V} (hx : x ∈ H.support) :
    Near (H.deleteEdges (D : Set (Sym2 V)))
      (centers c D) R x := by
  obtain ⟨p, hp⟩ := short_walk (H := H) (x := x) (y := c) (by rw [H.edist_comm]; exact hR x hx)
  obtain ⟨z, hz, hzx⟩ := near_centers_of_walk H D c p
  exact ⟨z, hz, hzx.trans (by exact_mod_cast hp)⟩

/-- Labels constant on edges, with uniformly short routes to their vertices,
force a short odd closed walk whenever the graph is not two-colorable. -/
lemma short_odd_walk (J : SimpleGraph V) (label : V → V) (d : ℕ)
    (hbound : ∀ x, x ∈ J.support → J.edist (label x) x ≤ (d : ℕ∞))
    (hlabel : ∀ x y, J.Adj x y → label x = label y)
    (hnot : ¬ J.Colorable 2) :
    ∃ z : V, ∃ p : J.Walk z z, Odd p.length ∧ p.length ≤ 2 * d + 1 := by
  classical
  let color : V → Fin 2 := fun x => ⟨J.dist (label x) x % 2, Nat.mod_lt _ (by decide)⟩
  have hbad : ∃ x y, J.Adj x y ∧ color x = color y := by
    by_contra! h
    exact hnot ⟨SimpleGraph.Coloring.mk color (fun {x y} => h x y)⟩
  obtain ⟨x, y, hxy, hcolor⟩ := hbad
  have hx := hbound x hxy.mem_support_left
  have hy := hbound y hxy.mem_support_right
  have hrx : J.Reachable (label x) x := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hx)
  have hry : J.Reachable (label y) y := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hy)
  obtain ⟨p, hp⟩ := hrx.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hry.exists_walk_length_eq_dist
  have hpd : p.length ≤ d := by
    have hc := hrx.coe_dist_eq_edist
    rw [← hc] at hx
    exact hp ▸ (by exact_mod_cast hx)
  have hqd : q.length ≤ d := by
    have hc := hry.coe_dist_eq_edist
    rw [← hc] at hy
    exact hq ▸ (by exact_mod_cast hy)
  have hpar : p.length % 2 = q.length % 2 := by
    simpa only [color, hp, hq] using congrArg Fin.val hcolor
  let q' : J.Walk (label x) y := q.copy (hlabel x y hxy).symm rfl
  have hql : q'.length = q.length := by simp [q']
  refine ⟨label x, (p.concat hxy).append q'.reverse, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse, hql]
    rw [Nat.odd_iff]
    omega
  · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse, hql]
    omega

/-- The actual edge set of an odd closed walk is not two-colorable. -/
lemma odd_walk_edges (J : SimpleGraph V) {z : V} (p : J.Walk z z)
    (hodd : Odd p.length) :
    ∃ E : Finset (Sym2 V), E.card ≤ p.length ∧
      (E : Set (Sym2 V)) ⊆ J.edgeSet ∧
      ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Colorable 2 := by
  classical
  let E := p.edges.toFinset
  have hsub : (E : Set (Sym2 V)) ⊆ J.edgeSet := by
    intro e he
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)
  refine ⟨E, ?_, hsub, ?_⟩
  · exact (List.toFinset_card_le _).trans_eq p.length_edges
  · intro hc
    have htrans : ∀ e, e ∈ p.edges →
        e ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet := by
      intro e he
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨List.mem_toFinset.mpr he, J.not_isDiag_of_mem_edgeSet (hsub (List.mem_toFinset.mpr he))⟩
    have heven := SimpleGraph.two_colorable_iff_forall_loop_even.mp hc z
      (p.transfer _ htrans)
    have : Even p.length := by simpa only [SimpleGraph.Walk.length_transfer] using heven
    exact (Nat.not_even_iff_odd.mpr hodd) this

/-- A generous uniform bound on the length of a residual odd closed walk. -/
def walkBound (R k : ℕ) : ℕ := 2 * ((2 * R + 1) * (2 * k + 1)) + 1

/-- Every deletion of at most `k` edges admits a bounded actual non-bipartite
edge witness disjoint from the deleted edges. -/
lemma residual_witness (H : SimpleGraph V) (c : V) (R k : ℕ)
    (clusters : ∀ (J : SimpleGraph V) (S : Finset V) (r : ℕ),
      ∃ label : V → V,
        (∀ x, Near J S r x → label x ∈ S ∧
          J.edist (label x) x ≤ (((2 * r + 1) * S.card : ℕ) : ℕ∞)) ∧
        (∀ x y, J.Adj x y → Near J S r x → Near J S r y → label x = label y))
    (hR : ∀ x, x ∈ H.support → H.edist c x ≤ (R : ℕ∞))
    (hnot : ¬ EdgeBudget H k)
    (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
    ∃ E : Finset (Sym2 V), E.card ≤ walkBound R k ∧
      (E : Set (Sym2 V)) ⊆ (H.deleteEdges (D : Set (Sym2 V))).edgeSet ∧
      ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Colorable 2 := by
  classical
  let J := H.deleteEdges (D : Set (Sym2 V))
  let S := centers c D
  have hS : S.card ≤ 2 * k + 1 := by
    calc
      S.card ≤ (edgeEndpoints D).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 * D.card + 1 := Nat.add_le_add_right (card_edgeEndpoints_le D) 1
      _ ≤ 2 * k + 1 := by omega
  have hnear (x : V) (hx : x ∈ J.support) : Near J S R x := by
    apply residual_near H c R hR D
    obtain ⟨y, hxy⟩ := J.mem_support.mp hx
    exact ((H.deleteEdges_le _) hxy).mem_support_left
  obtain ⟨label, hbound, hlabel⟩ := clusters J S R
  have hdb : ∀ x, x ∈ J.support →
      J.edist (label x) x ≤ (((2 * R + 1) * (2 * k + 1) : ℕ) : ℕ∞) := by
    intro x hx
    exact ((hbound x (hnear x hx)).2).trans (by
      exact_mod_cast Nat.mul_le_mul_left (2 * R + 1) hS)
  have hl : ∀ x y, J.Adj x y → label x = label y := by
    intro x y hxy
    exact hlabel x y hxy (hnear x hxy.mem_support_left) (hnear y hxy.mem_support_right)
  have hn : ¬ J.Colorable 2 := fun hc => hnot ⟨D, hD, hc⟩
  obtain ⟨z, p, hodd, hlen⟩ := short_odd_walk J label ((2 * R + 1) * (2 * k + 1)) hdb hl hn
  obtain ⟨E, hE, hsub, hnc⟩ := odd_walk_edges J p hodd
  exact ⟨E, hE.trans hlen, hsub, hnc⟩

/-- An explicit upper bound for the number of edges after `n` rounds. -/
def edgeBound (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => edgeBound L n + L * 2 ^ edgeBound L n

/-- The recurrence is monotone in its per-round witness bound. -/
lemma edgeBound_mono_left {L L' : ℕ} (h : L ≤ L') (n : ℕ) :
    edgeBound L n ≤ edgeBound L' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact Nat.add_le_add ih
        (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) ih))

/-- Adding rounds never decreases the recurrence. -/
lemma edgeBound_mono_right (L : ℕ) : Monotone (edgeBound L) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Nat.le_add_right _ _

/-- Robustness against every deletion set with fewer than `n` edges. -/
def Robust (E : Finset (Sym2 V)) (n : ℕ) : Prop :=
  ∀ D : Finset (Sym2 V), D.card < n →
    ¬ ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).deleteEdges
      (D : Set (Sym2 V))).Colorable 2

/-- Finite-union amplification of short non-bipartite witnesses.  At each round
we add a witness for each subset of the current edge set. -/
lemma robust_edges (H : SimpleGraph V) (L k : ℕ)
    (hw : ∀ D : Finset (Sym2 V), D.card ≤ k →
      ∃ F : Finset (Sym2 V), F.card ≤ L ∧
        (F : Set (Sym2 V)) ⊆ (H.deleteEdges (D : Set (Sym2 V))).edgeSet ∧
        ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Colorable 2) :
    ∀ n : ℕ, n ≤ k + 1 →
      ∃ E : Finset (Sym2 V), E.card ≤ edgeBound L n ∧
        (E : Set (Sym2 V)) ⊆ H.edgeSet ∧ Robust E n := by
  classical
  have hchoose : ∀ D : Finset (Sym2 V),
      ∃ F : Finset (Sym2 V), F.card ≤ L ∧
        (F : Set (Sym2 V)) ⊆ H.edgeSet ∧
        (D.card ≤ k → (F : Set (Sym2 V)) ⊆
          (H.deleteEdges (D : Set (Sym2 V))).edgeSet ∧
          ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Colorable 2) := by
    intro D
    by_cases hd : D.card ≤ k
    · obtain ⟨F, hF, hsub, hnc⟩ := hw D hd
      exact ⟨F, hF, hsub.trans (SimpleGraph.edgeSet_mono (H.deleteEdges_le _)),
        fun _ => ⟨hsub, hnc⟩⟩
    · exact ⟨∅, by simp, by simp, fun h => (hd h).elim⟩
  choose W hWcard hWH hWgood using hchoose
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨∅, by simp [edgeBound], by simp, fun D hD => by omega⟩
  | succ n ih =>
      intro hn
      have hnk : n ≤ k := by omega
      obtain ⟨E, hEcard, hEH, hrob⟩ := ih (by omega)
      let E' := E ∪ E.powerset.biUnion W
      have hEE' : E ⊆ E' := Finset.subset_union_left
      have hWsub (D : Finset (Sym2 V)) (hDE : D ⊆ E) : W D ⊆ E' := by
        intro e he
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨D, Finset.mem_powerset.mpr hDE, he⟩)
      refine ⟨E', ?_, ?_, ?_⟩
      · calc
          E'.card ≤ E.card + (E.powerset.biUnion W).card := Finset.card_union_le _ _
          _ ≤ E.card + E.powerset.card * L :=
            Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ L (fun D _ => hWcard D)) _
          _ = E.card + L * 2 ^ E.card := by simp [Nat.mul_comm]
          _ ≤ edgeBound L n + L * 2 ^ edgeBound L n :=
            Nat.add_le_add hEcard
              (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) hEcard))
          _ = edgeBound L (n + 1) := rfl
      · intro e he
        rcases Finset.mem_union.mp he with he | he
        · exact hEH he
        · obtain ⟨D, _, he⟩ := Finset.mem_biUnion.mp he
          exact hWH D he
      · intro D hD hc
        have hDn : D.card ≤ n := by omega
        by_cases hsmall : (D ∩ E).card < n
        · apply hrob (D ∩ E) hsmall
          apply hc.mono_left
          intro x y hxy
          obtain ⟨hxy, hnd⟩ := SimpleGraph.deleteEdges_adj.mp hxy
          obtain ⟨he, hne⟩ := hxy
          apply SimpleGraph.deleteEdges_adj.mpr
          refine ⟨⟨hEE' he, hne⟩, ?_⟩
          intro hd
          exact hnd (Finset.mem_inter.mpr ⟨hd, he⟩)
        · have hEq : D ∩ E = D := Finset.eq_of_subset_of_card_le
            Finset.inter_subset_left (by omega)
          have hDE : D ⊆ E := by
            rw [← hEq]
            exact Finset.inter_subset_right
          obtain ⟨havoid, hnc⟩ := hWgood D (hDn.trans hnk)
          apply hnc
          apply hc.mono_left
          intro x y hxy
          obtain ⟨he, hne⟩ := hxy
          have heJ := havoid he
          rw [SimpleGraph.edgeSet_deleteEdges] at heJ
          exact SimpleGraph.deleteEdges_adj.mpr
            ⟨⟨hWsub D hDE he, hne⟩, heJ.2⟩

end Certificate

/-- A deliberately generous, entirely explicit bounded-radius certificate bound.
Writing `L = 2*((2*R+1)*(2*k+1))+1`, start with `M₀ = 0` and
`Mᵢ₊₁ = Mᵢ + L*2^Mᵢ`; the vertex bound is `2*Mₖ₊₁`. -/
def certificateBound (R k : ℕ) : ℕ :=
  2 * Certificate.edgeBound (Certificate.walkBound R k) (k + 1)

/-- The certificate bound is monotone in both radius and deletion budget. -/
theorem certificateBound_mono {R R' k k' : ℕ} (hR : R ≤ R') (hk : k ≤ k') :
    certificateBound R k ≤ certificateBound R' k' := by
  apply Nat.mul_le_mul_left 2
  have hL : Certificate.walkBound R k ≤ Certificate.walkBound R' k' := by
    dsimp [Certificate.walkBound]
    gcongr
  exact (Certificate.edgeBound_mono_left hL (k + 1)).trans
    (Certificate.edgeBound_mono_right _ (Nat.add_le_add_right hk 1))

/-- A graph of support-radius at most `R` which needs more than `k` edge deletions
has a bounded finite spanning restriction with the same obstruction.  Isolated
vertices outside the ball are harmless.  Clustering is the only geometric input. -/
theorem bounded_radius_certificate (H : SimpleGraph V)
    (c : V) (R k : ℕ)
    (clusters : ∀ (J : SimpleGraph V) (S : Finset V) (r : ℕ),
      ∃ label : V → V,
        (∀ x, Near J S r x → label x ∈ S ∧
          J.edist (label x) x ≤ (((2 * r + 1) * S.card : ℕ) : ℕ∞)) ∧
        (∀ x y, J.Adj x y → Near J S r x → Near J S r y → label x = label y))
    (hR : ∀ x, x ∈ H.support → H.edist c x ≤ (R : ℕ∞))
    (hnot : ¬ EdgeBudget H k) :
    ∃ S : Finset V, S.card ≤ certificateBound R k ∧
      ¬ EdgeBudget (restrict H (S : Set V)) k := by
  classical
  obtain ⟨E, hEcard, hEH, hrob⟩ := Certificate.robust_edges H
    (Certificate.walkBound R k) k
    (Certificate.residual_witness H c R k clusters hR hnot) (k + 1) le_rfl
  let S := edgeEndpoints E
  have hle : SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) ≤ restrict H (S : Set V) := by
    intro x y hxy
    obtain ⟨he, _⟩ := hxy
    exact ⟨H.mem_edgeSet.mp (hEH he), mem_edgeEndpoints he (by simp),
      mem_edgeEndpoints he (by simp)⟩
  refine ⟨S, (card_edgeEndpoints_le E).trans (Nat.mul_le_mul_left 2 hEcard), ?_⟩
  rintro ⟨D, hD, hc⟩
  exact hrob D (by omega) (hc.mono_left (SimpleGraph.deleteEdges_mono hle))

end Erdos74Proof
