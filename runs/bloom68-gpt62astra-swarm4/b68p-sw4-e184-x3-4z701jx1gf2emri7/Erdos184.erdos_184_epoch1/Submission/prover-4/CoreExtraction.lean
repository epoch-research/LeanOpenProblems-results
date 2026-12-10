import Submission.Base

/-!
# Sparse-cut extraction of disjoint expanding cores

Split a nonexpanding graph across a cut witnessing the failure of expansion, and recurse on
both induced subgraphs. Charging the crossing edges to the smaller side costs at most its
share of one level of the dyadic size potential. The cores with edges are retained, with all
other edges in a single remainder.
-/

namespace E184

private theorem core_mem_cut {q : Edge} {e : Edges} {a b : Nodes} :
    q ∈ cut e a b ↔ q ∈ e ∧ ∃ x ∈ a, ∃ y ∈ b, q = s(x,y) := by
  classical
  exact Finset.mem_filter

private theorem core_mem_induced {x y : ℕ} {e : Edges} {a : Nodes} :
    s(x,y) ∈ cut e a a ↔ s(x,y) ∈ e ∧ x ∈ a ∧ y ∈ a := by
  constructor
  · rintro h
    obtain ⟨he, u, hu, w, hw, hp⟩ := core_mem_cut.mp h
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he, hu, hw⟩
    · exact ⟨he, hw, hu⟩
  · rintro ⟨he, hx, hy⟩
    exact core_mem_cut.mpr ⟨he, x, hx, y, hy, rfl⟩

private theorem core_graph_induced {v : Nodes} {e : Edges} (hg : IsGraph v e) (a : Nodes) :
    IsGraph a (cut e a a) := by
  intro x y hxy
  obtain ⟨he, hx, hy⟩ := core_mem_induced.mp hxy
  exact ⟨hx, hy, (hg he).2.2⟩

private theorem core_induced_self {v : Nodes} {e : Edges} (hg : IsGraph v e) : cut e v v = e := by
  ext q
  induction q using Sym2.inductionOn with
  | _ x y =>
    rw [core_mem_induced]
    exact ⟨And.left, fun h => ⟨h, (hg h).1, (hg h).2.1⟩⟩

private theorem core_induced_induced (e : Edges) {a b : Nodes} (hab : a ⊆ b) :
    cut (cut e b b) a a = cut e a a := by
  ext q
  induction q using Sym2.inductionOn with
  | _ x y =>
    simp only [core_mem_induced]
    exact ⟨fun ⟨⟨he, _⟩, h⟩ => ⟨he, h⟩, fun ⟨he, hx, hy⟩ => ⟨⟨he, hab hx, hab hy⟩, hx, hy⟩⟩

private theorem core_card_two {v : Nodes} {e : Edges} (hg : IsGraph v e) (hne : e.Nonempty) :
    2 ≤ v.card := by
  obtain ⟨q, hq⟩ := hne
  induction q using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx, hy, hxy⟩ := hg hq
    exact Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩

/-- Expansion of the singleton cut gives a lower bound on every vertex degree. -/
theorem expand_minDegree {v : Nodes} {e : Edges} {h x : ℕ}
    (hexp : Expand v e h) (hv : 2 ≤ v.card) (hx : x ∈ v) : h ≤ (nbrs v e x).card := by
  have hsub : {x} ⊆ v := Finset.singleton_subset_iff.mpr hx
  have hside : ({x} : Nodes).card ≤ (v \ {x}).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton]
    omega
  have hcut : h ≤ (cut e {x} (v \ {x})).card := by
    simpa using hexp {x} hsub hside
  have him : cut e {x} (v \ {x}) ⊆ (nbrs v e x).image (fun y => s(x,y)) := by
    intro q hq
    obtain ⟨he, u, hu, y, hy, rfl⟩ := core_mem_cut.mp hq
    obtain rfl := Finset.mem_singleton.mp hu
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, he⟩, rfl⟩
  exact hcut.trans ((Finset.card_le_card him).trans Finset.card_image_le)

/-- In particular the degree bound applies to every expanding loopless graph with an edge. -/
theorem expand_minDegree_of_nonempty {v : Nodes} {e : Edges} {h x : ℕ}
    (hg : IsGraph v e) (hexp : Expand v e h) (hne : e.Nonempty) (hx : x ∈ v) :
    h ≤ (nbrs v e x).card :=
  expand_minDegree hexp (core_card_two hg hne) hx

private theorem core_expand_size {v : Nodes} {e : Edges} {h : ℕ}
    (hg : IsGraph v e) (hexp : Expand v e h) (hne : e.Nonempty) : h + 1 ≤ v.card := by
  have hv := core_card_two hg hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < v.card)
  have hs : nbrs v e x ⊆ v.erase x := by
    intro y hy
    obtain ⟨hyv, hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨(hg hxy).2.2.symm, hyv⟩
  have hle := (expand_minDegree hexp hv hx).trans (Finset.card_le_card hs)
  rw [Finset.card_erase_of_mem hx] at hle
  omega

/-- The three cuts cover all edges, including in the case that a side is empty. -/
private theorem core_cut_cover {v : Nodes} {e : Edges} (hg : IsGraph v e) (a : Nodes) :
    e ⊆ (cut e a a ∪ cut e (v \ a) (v \ a)) ∪ cut e a (v \ a) := by
  intro q
  induction q using Sym2.inductionOn with
  | _ x y =>
    intro he
    obtain ⟨hx, hy, _⟩ := hg he
    simp only [Finset.mem_union]
    by_cases hxa : x ∈ a <;> by_cases hya : y ∈ a
    · exact Or.inl (Or.inl (core_mem_induced.mpr ⟨he, hxa, hya⟩))
    · exact Or.inr (core_mem_cut.mpr ⟨he, x, hxa, y, Finset.mem_sdiff.mpr ⟨hy, hya⟩, rfl⟩)
    · exact Or.inr (core_mem_cut.mpr ⟨he, y, hya, x, Finset.mem_sdiff.mpr ⟨hx, hxa⟩,
        Sym2.eq_swap⟩)
    · exact Or.inl (Or.inr (core_mem_induced.mpr ⟨he, Finset.mem_sdiff.mpr ⟨hx, hxa⟩,
        Finset.mem_sdiff.mpr ⟨hy, hya⟩⟩))

private theorem core_log_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : a.log2 ≤ b.log2 :=
  (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha.ne').trans hab)

/-- The increase in potential on putting two induced subgraphs together pays for the cut. -/
private theorem core_potential {a b n : ℕ} (h : ℕ) (ha : 0 < a) (hab : a ≤ b) (hn : a + b = n) :
    h * a * (a.log2 + 1) + h * b * (b.log2 + 1) + h * a ≤ h * n * (n.log2 + 1) := by
  have hs : a.log2 + 1 ≤ n.log2 := by
    rw [← Nat.log2_two_mul ha.ne']
    exact core_log_mono (by omega) (by omega)
  have hl : b.log2 ≤ n.log2 := core_log_mono (by omega) (by omega)
  calc
    _ ≤ h * a * n.log2 + h * b * (n.log2 + 1) + h * a := by gcongr
    _ = h * n * (n.log2 + 1) := by rw [← hn]; ring

private theorem core_loss_merge {e ea eb cross ua ub : Edges} (hc : e ⊆ (ea ∪ eb) ∪ cross) :
    (e \ (ua ∪ ub)).card ≤ (ea \ ua).card + (eb \ ub).card + cross.card := by
  have hs : e \ (ua ∪ ub) ⊆ ((ea \ ua) ∪ (eb \ ub)) ∪ cross := by
    intro q hq
    have hh := hc (Finset.mem_sdiff.mp hq).1
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hq hh ⊢
    rcases hh with (ha | hb) | hx
    · exact Or.inl (Or.inl ⟨ha, hq.2.1⟩)
    · exact Or.inl (Or.inr ⟨hb, hq.2.2⟩)
    · exact Or.inr hx
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

private theorem core_edges_disjoint {a b : Nodes} {ea eb : Edges}
    (ha : IsGraph a ea) (hb : IsGraph b eb) (hd : Disjoint a b) : Disjoint ea eb := by
  apply Finset.disjoint_left.mpr
  intro q
  induction q using Sym2.inductionOn with
  | _ x y => exact fun he hf => Finset.disjoint_left.mp hd (ha he).1 (hb hf).1

/- The local assertion about one core retains inducedness relative to the current graph. -/
private structure CoreOK (v : Nodes) (e : Edges) (h : ℕ) (z : Nodes × Edges) : Prop where
  sub : z.1 ⊆ v
  graph : IsGraph z.1 z.2
  expands : Expand z.1 z.2 h
  size : h + 1 ≤ z.1.card
  hasEdge : z.2.Nonempty
  induced : z.2 = cut e z.1 z.1

private theorem core_widen {v a : Nodes} {e : Edges} {h : ℕ} {z : Nodes × Edges}
    (ha : a ⊆ v) (hz : CoreOK a (cut e a a) h z) : CoreOK v e h z :=
  ⟨hz.sub.trans ha, hz.graph, hz.expands, hz.size, hz.hasEdge,
    hz.induced.trans (core_induced_induced e hz.sub)⟩

private theorem core_find (h n : ℕ) : ∀ (v : Nodes) (e : Edges), v.card = n → IsGraph v e →
    ∃ c : List (Nodes × Edges), (c.map Prod.fst).Pairwise Disjoint ∧
      (∀ z ∈ c, CoreOK v e h z) ∧
      (e \ Union (c.map Prod.snd)).card ≤ h * v.card * (v.card.log2 + 1) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v e hn hg
    by_cases hempty : e = ∅
    · subst e
      exact ⟨[], by simp, by simp, by simp⟩
    have hne : e.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    by_cases hexp : Expand v e h
    · refine ⟨[(v, e)], by simp, ?_, by simp⟩
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨Finset.Subset.rfl, hg, hexp, core_expand_size hg hexp hne, hne,
        (core_induced_self hg).symm⟩
    simp only [Expand, not_forall, not_le] at hexp
    obtain ⟨a, hav, hab, hsparse⟩ := hexp
    let b : Nodes := v \ a
    change a.card ≤ b.card at hab
    change (cut e a b).card < h * a.card at hsparse
    have ha : 0 < a.card := by
      by_contra! hzero
      have : a.card = 0 := by omega
      simp [this] at hsparse
    have hsum : a.card + b.card = v.card := by
      rw [Nat.add_comm]
      exact Finset.card_sdiff_add_card_eq_card hav
    have hbv : b ⊆ v := Finset.sdiff_subset
    obtain ⟨ca, hpa, hoka, hla⟩ :=
      ih a.card (by omega) a (cut e a a) rfl (core_graph_induced hg a)
    obtain ⟨cb, hpb, hokb, hlb⟩ :=
      ih b.card (by omega) b (cut e b b) rfl (core_graph_induced hg b)
    refine ⟨ca ++ cb, ?_, ?_, ?_⟩
    · rw [List.map_append, List.pairwise_append]
      refine ⟨hpa, hpb, ?_⟩
      intro u hu w hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      have hd : Disjoint a b := Finset.disjoint_sdiff
      exact hd.mono (hoka z hz).sub (hokb t ht).sub
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact core_widen hav (hoka z hz)
      · exact core_widen hbv (hokb z hz)
    · rw [List.map_append, union_append]
      exact (core_loss_merge (core_cut_cover hg a)).trans
        ((Nat.add_le_add (Nat.add_le_add hla hlb) hsparse.le).trans
          (core_potential h ha hab hsum))

/-- Induced, vertex-disjoint expanding cores. Each has an edge, and the remainder has no
edge with both ends in any one core. No positivity assumption on `h` is needed. -/
theorem extractCores_induced (v : Nodes) (e : Edges) (h : ℕ) (hg : IsGraph v e) :
    ∃ (c : List (Nodes × Edges)) (rest : Edges),
      Tiles (rest :: c.map Prod.snd) e ∧ (c.map Prod.fst).Pairwise Disjoint ∧
      (∀ z ∈ c, z.1 ⊆ v ∧ IsGraph z.1 z.2 ∧ Expand z.1 z.2 h ∧ h + 1 ≤ z.1.card ∧
        z.2.Nonempty ∧ z.2 = cut e z.1 z.1 ∧ cut rest z.1 z.1 = ∅) ∧
      IsGraph v rest ∧ rest.card ≤ h * v.card * (Nat.log2 v.card + 1) := by
  obtain ⟨c, hdis, hok, hcard⟩ := core_find h v.card v e rfl hg
  let l := c.map Prod.snd
  let rest := e \ Union l
  have hr : rest ⊆ e := Finset.sdiff_subset
  have hpart {z : Nodes × Edges} (hz : z ∈ c) : z.2 ⊆ Union l := by
    intro q hq
    exact mem_union_iff.mpr ⟨z.2, List.mem_map_of_mem hz, hq⟩
  have hu : Union l ⊆ e := by
    intro q hq
    obtain ⟨f, hf, hq⟩ := mem_union_iff.mp hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hf
    rw [(hok z hz).induced] at hq
    exact (core_mem_cut.mp hq).1
  have hp : l.Pairwise Disjoint := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp hdis).imp_of_mem
    intro z t hz ht hd
    exact core_edges_disjoint (hok z hz).graph (hok t ht).graph hd
  refine ⟨c, rest, ⟨List.pairwise_cons.mpr ⟨?_, hp⟩, Finset.sdiff_union_of_subset hu⟩,
    hdis, ?_, ?_, hcard⟩
  · intro f hf
    apply Finset.disjoint_left.mpr
    intro q hq hqf
    exact (Finset.mem_sdiff.mp hq).2 (mem_union_iff.mpr ⟨f, hf, hqf⟩)
  · intro z hz
    have g := hok z hz
    refine ⟨g.sub, g.graph, g.expands, g.size, g.hasEdge, g.induced, ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hrest, hends⟩ := core_mem_cut.mp hq
    apply (Finset.mem_sdiff.mp hrest).2
    apply hpart hz
    rw [g.induced]
    exact core_mem_cut.mpr ⟨hr hrest, hends⟩
  · intro x y hxy
    exact hg (hr hxy)

/-- Sparse-cut decomposition into expanding cores and a small exceptional edge set. -/
theorem extractCores (v : Nodes) (e : Edges) (h : ℕ) (hg : IsGraph v e) :
    ∃ (c : List (Nodes × Edges)) (rest : Edges),
      Tiles (rest :: c.map Prod.snd) e ∧ (c.map Prod.fst).Pairwise Disjoint ∧
      (∀ z ∈ c, z.1 ⊆ v ∧ IsGraph z.1 z.2 ∧ Expand z.1 z.2 h ∧ h + 1 ≤ z.1.card) ∧
      IsGraph v rest ∧ rest.card ≤ h * v.card * (Nat.log2 v.card + 1) := by
  obtain ⟨c, rest, ht, hd, hc, hr, hs⟩ := extractCores_induced v e h hg
  refine ⟨c, rest, ht, hd, ?_, hr, hs⟩
  intro z hz
  obtain ⟨hv, hg', he, hl, _⟩ := hc z hz
  exact ⟨hv, hg', he, hl⟩

end E184
