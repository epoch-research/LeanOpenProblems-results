import Submission.RichDefs

/-!
# Joining local pool routes through rich cuts

`EG.Rich.oracle_of_clusters` lifts a path in the graph on clusters to a walk in the
original graph, with a short pool route in each visited cluster. Only the two prescribed
terminals are exempt from vertex deletions; there are no exemptions from edge deletions.
-/

namespace EG.Rich
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The at most two orientations of an unordered pair, even if it is diagonal. -/
private def orientations : Sym2 V → Finset (V × V) :=
  Sym2.lift ⟨fun a b ↦ {(a,b), (b,a)}, fun _ _ ↦ pair_comm _ _⟩

private lemma card_orientations_le (e : Sym2 V) : (orientations e).card ≤ 2 :=
  Sym2.ind (fun _ _ ↦ card_le_two) e

/-- In the ordered cut, vertex losses cost at most `2 * |S| * |F|`, and edge losses
at most `2 * |E|`. The shores need not be disjoint, and `F` need not lie in `S`. -/
private lemma crossing_of_cut (G : SimpleGraph V) [DecidableRel G.Adj] {S A D : Finset V}
    (hA : A ⊆ S) (hD : D ⊆ S) (E : Finset (Sym2 V)) (F : Finset V)
    (hrich : 2 * S.card * F.card + 2 * E.card < cut G A D) :
    ∃ a ∈ A, ∃ b ∈ D, a ∉ F ∧ b ∉ F ∧ G.Adj a b ∧ s(a,b) ∉ E := by
  let badV := (F ×ˢ S) ∪ (S ×ˢ F)
  let badE := E.biUnion orientations
  have hv : badV.card ≤ 2 * S.card * F.card := calc
    _ ≤ (F ×ˢ S).card + (S ×ˢ F).card := card_union_le _ _
    _ = _ := by rw [card_product, card_product]; ring
  have he : badE.card ≤ 2 * E.card := calc
    _ ≤ ∑ e ∈ E, (orientations e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := sum_le_sum fun e _ ↦ card_orientations_le e
    _ = _ := by simp [Nat.mul_comm]
  have hbad : (badV ∪ badE).card ≤ 2 * S.card * F.card + 2 * E.card :=
    (card_union_le _ _).trans (Nat.add_le_add hv he)
  obtain ⟨⟨a,b⟩, hab, hn⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hrich)
  obtain ⟨ha, hb, hadj⟩ := Rel.mk_mem_interedges_iff.mp hab
  simp only [badV, mem_union, not_or] at hn
  exact ⟨a, ha, b, hb, fun h ↦ hn.1.1 (mk_mem_product h (hD hb)),
    fun h ↦ hn.1.2 (mk_mem_product (hA ha) h), hadj,
    fun h ↦ hn.2 (mem_biUnion.mpr ⟨s(a,b), h, mem_insert_self _ _⟩)⟩

/-- The restrictions on a walk before shortcutting. An occurrence of either prescribed
endpoint may be repeated at this stage. -/
private structure WalkSafe {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (B F : Finset V) (E : Finset (Sym2 V)) : Prop where
  middle : ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∈ B ∧ v ∉ F
  edges : ∀ e ∈ p.edges, e ∉ E

private lemma safe_walk_of_pool {G : SimpleGraph V} {C B F : Finset V} {E : Finset (Sym2 V)}
    {d : ℝ} {x y : V} (route : HasPoolPath G (fromEdgeSet (E : Set (Sym2 V))) (C ∩ B) F d x y) :
    ∃ p : G.Walk x y, p.length ≤ 2 * ⌈8 / d⌉₊ + 2 ∧ WalkSafe p B F E := by
  obtain ⟨p, _, hl, hv, he⟩ := route
  refine ⟨p, hl, ⟨?_, ?_⟩⟩
  · intro v h h₁ h₂
    obtain ⟨hvB, hvF⟩ := hv v h h₁ h₂
    exact ⟨(mem_inter.mp hvB).2, hvF⟩
  · intro e hep heE
    apply Set.disjoint_left.mp he (Walk.mem_edgeSet.mpr hep)
    rw [edgeSet_fromEdgeSet]
    exact ⟨heE, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet hep)⟩

/-- Splicing two safe walks via a surviving crossing makes the two joining vertices
ordinary safe vertices. No disjointness of the walks is needed. -/
private lemma safe_splice {G : SimpleGraph V} {x a b y : V} {B F : Finset V}
    {E : Finset (Sym2 V)} {p : G.Walk x a} {q : G.Walk b y} (hp : WalkSafe p B F E)
    (hq : WalkSafe q B F E) (ha : a ∈ B ∧ a ∉ F) (hb : b ∈ B ∧ b ∉ F)
    (hab : G.Adj a b) (heab : s(a,b) ∉ E) : WalkSafe (p.append (q.cons hab)) B F E := by
  constructor
  · intro v hv hvx hvy
    rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
    · by_cases hva : v = a
      · subst v; exact ha
      · exact hp.middle v hv hvx hva
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ha
      · by_cases hvb : v = b
        · subst v; exact hb
        · exact hq.middle v hv hvb hvy
  · intro e he
    simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    · exact hp.edges e he
    · exact heab
    · exact hq.edges e he

/-- A cluster walk with `t` crossings needs `t + 1` local routes. -/
private lemma lift_walk {G : SimpleGraph V} {R : SimpleGraph (Finset V)}
    {cs : Finset (Finset V)} {B F : Finset V} {E : Finset (Sym2 V)} {d : ℝ}
    (inside : ∀ C ∈ cs, ∀ x ∈ C ∩ B, ∀ y ∈ C ∩ B,
      HasPoolPath G (fromEdgeSet (E : Set (Sym2 V))) (C ∩ B) F d x y)
    (cross : ∀ ⦃C D⦄, R.Adj C D → ∃ a ∈ C ∩ B, ∃ b ∈ D ∩ B,
      a ∉ F ∧ b ∉ F ∧ G.Adj a b ∧ s(a,b) ∉ E)
    {C D : Finset V} (w : R.Walk C D) (hw : ∀ A ∈ w.support, A ∈ cs)
    (x : V) (hx : x ∈ C ∩ B) (y : V) (hy : y ∈ D ∩ B) :
    ∃ p : G.Walk x y, p.length ≤ w.length + (w.length + 1) * (2 * ⌈8 / d⌉₊ + 2) ∧
      WalkSafe p B F E := by
  induction w generalizing x y with
  | @nil C =>
    simpa only [Walk.length_nil, Nat.zero_add, Nat.one_mul] using
      safe_walk_of_pool (inside C (hw C (by simp)) x hx y hy)
  | @cons C D' D hCD w ih =>
    obtain ⟨a, ha, b, hb, haF, hbF, hab, heab⟩ := cross hCD
    obtain ⟨p, hpl, hp⟩ := safe_walk_of_pool (inside C (hw C (by simp)) x hx a ha)
    obtain ⟨q, hql, hq⟩ := ih (fun A hA ↦ hw A (List.mem_cons_of_mem _ hA)) b hb y hy
    refine ⟨p.append (q.cons hab), ?_,
      safe_splice hp hq ⟨(mem_inter.mp ha).2, haF⟩ ⟨(mem_inter.mp hb).2, hbF⟩ hab heab⟩
    simp only [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul] at hql ⊢
    omega

omit [DecidableEq V] in
private lemma support_in_parts {R : SimpleGraph (Finset V)} {cs : Finset (Finset V)}
    (hR : ∀ ⦃C D⦄, R.Adj C D → C ∈ cs ∧ D ∈ cs) {C D : Finset V}
    (w : R.Walk C D) (hC : C ∈ cs) : ∀ A ∈ w.support, A ∈ cs := by
  induction w with
  | nil => simpa using hC
  | cons h w ih =>
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hC
    · exact ih (hR h).2 A hA

/-- Rich cuts between adjacent clusters and robust routes within each cluster give a
single route oracle between any two pool terminals whose clusters are connected in `R`.
The path uses only the actual graph `G`, including for its crossing edges. -/
theorem oracle_of_clusters (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (B : Finset V) (R : SimpleGraph (Finset V))
    {d : ℝ} {M z0 d0 len : ℕ} (hB : B ⊆ S)
    (hR : ∀ ⦃C D⦄, R.Adj C D → C ∈ P.parts ∧ D ∈ P.parts)
    (_hd : 0 < d) (hlen : (P.parts.card + 1) * (2 * ⌈8 / d⌉₊ + 4) ≤ len)
    (hrich : ∀ ⦃C D⦄, R.Adj C D → 2 * S.card * z0 + 2 * M < cut G (C ∩ B) (D ∩ B))
    (hlocal : ∀ C ∈ P.parts, ∀ (E : Finset (Sym2 V)) (F : Finset V),
      E.card ≤ M → F.card ≤ z0 → (∀ v, RouteBatch.edgeDegree E v ≤ d0) →
      ∀ x ∈ C ∩ B, ∀ y ∈ C ∩ B,
        HasPoolPath G (fromEdgeSet (E : Set (Sym2 V))) (C ∩ B) F d x y) :
    RouteOracle G P B R M z0 d0 len := by
  intro E F hE hF hdeg x hx y hy hxy hreachable
  have cross ⦃C D⦄ (hCD : R.Adj C D) : ∃ a ∈ C ∩ B, ∃ b ∈ D ∩ B,
      a ∉ F ∧ b ∉ F ∧ G.Adj a b ∧ s(a,b) ∉ E := by
    apply crossing_of_cut G (inter_subset_right.trans hB) (inter_subset_right.trans hB) E F
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hF) (Nat.mul_le_mul_left _ hE)).trans_lt (hrich hCD)
  obtain ⟨w, hpath⟩ := hreachable.exists_isPath
  have hw := support_in_parts hR w (P.part_mem.mpr (hB hx))
  have hsize : w.length + 1 ≤ P.parts.card := by
    have hsub : w.support.toFinset ⊆ P.parts := fun _ h ↦ hw _ (List.mem_toFinset.mp h)
    simpa only [List.toFinset_card_of_nodup hpath.support_nodup, Walk.length_support] using card_le_card hsub
  obtain ⟨p, hpl, hp⟩ := lift_walk (fun C hC ↦ hlocal C hC E F hE hF hdeg) cross w hw
    x (mem_inter.mpr ⟨P.mem_part (hB hx), hx⟩) y (mem_inter.mpr ⟨P.mem_part (hB hy), hy⟩)
  have hl : p.length ≤ len := calc
    _ ≤ w.length + (w.length + 1) * (2 * ⌈8 / d⌉₊ + 2) := hpl
    _ ≤ (w.length + 1) * (2 * ⌈8 / d⌉₊ + 4) := by simp only [Nat.mul_add]; omega
    _ ≤ (P.parts.card + 1) * (2 * ⌈8 / d⌉₊ + 4) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ len := hlen
  obtain ⟨t, hs, he, ht⟩ := RouteBatch.middle_of_walk p.bypass hxy p.bypass_isPath
    (p.length_bypass_le_length.trans hl)
  have hin {v : V} (hv : v ∈ t) : v ∈ B ∧ v ∉ F := by
    have h : v ∈ p.bypass.support := hs.symm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hv)
    exact hp.middle v (p.support_bypass_subset_support h) (ht.ne_ends hv).1 (ht.ne_ends hv).2
  refine ⟨t, ht, fun _ hv ↦ (hin hv).1, disjoint_left.mpr (fun _ h ↦ (hin (List.mem_toFinset.mp h)).2),
    disjoint_left.mpr ?_⟩
  intro e hem
  exact hp.edges e (p.edges_bypass_subset_edges (he.symm ▸ List.mem_toFinset.mp hem))

end EG.Rich
