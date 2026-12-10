import Submission.Apex
import Submission.PathWords

/-!
# The ordinary link graph of a pinned path family

The two neighbors of the pins give the ends of an ordinary link edge. Its label
is the record itself, so its middle vertices are available when lifting a copy.
The parameter `k` counts middle vertices, including the possibility `k = 0`.
-/

namespace Erdos571
open Function SimpleGraph Finset

namespace Apex.Pattern
variable {V E X R : Type*} (L : Apex.Pattern V E) (M : Apex.Pattern X R)

private theorem left_ne_right (e : E) (q : E) : L.left e ≠ L.right q := by
  intro h
  have h' := congrArg L.cool h
  rw [L.hl, L.hr] at h'
  exact Fin.zero_ne_one h'

private theorem graph_adj_label (e : E) : L.graph.Adj (L.left e) (L.right e) :=
  ⟨left_ne_right L e e, Or.inl ⟨e, rfl, rfl⟩⟩

private theorem cool_ne_of_adj {x y : V} (h : L.graph.Adj x y) : L.cool x ≠ L.cool y := by
  rcases h.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;> simp [L.hl, L.hr]

/-- Forgetting the labels of a pattern yields an ordinary bipartite graph. -/
theorem isBipartite_graph : L.graph.IsBipartite :=
  ⟨Coloring.mk L.cool (fun h ↦ cool_ne_of_adj L h)⟩

/-- Each edge label of a pattern corresponds to exactly one unordered graph edge. -/
noncomputable def labelEquivEdgeSet : E ≃ L.graph.edgeSet := by
  let f (e : E) : L.graph.edgeSet := ⟨s(L.left e, L.right e), graph_adj_label L e⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro e q h
    have hh : s(L.left e, L.right e) = s(L.left q, L.right q) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hh with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact L.sep (Prod.ext h₁ h₂)
    · exact (left_ne_right L e q h₁).elim
  · rintro ⟨z, hz⟩
    induction z using Sym2.inductionOn with | _ x y =>
      change L.graph.Adj x y at hz
      rcases hz.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact ⟨e, rfl⟩
      · exact ⟨e, Subtype.ext Sym2.eq_swap⟩

private def orient {n : ℕ} (b : Bool) (j : Fin n) : Fin n := if b then j.rev else j

private theorem orient_injective {n : ℕ} (b : Bool) : Injective (orient (n := n) b) := by
  cases b
  · exact injective_id
  · exact Fin.rev_involutive.injective

/-- Compare the two proper colorings at one vertex, and transport the comparison
along walks. In particular the choice of reversal does not depend on the edge. -/
private theorem exists_orientation (hconn : L.graph.Connected) (f : Copy L.graph M.graph) :
    ∃ b : Bool, ∀ z, M.cool (f z) = orient b (L.cool z) := by
  let root := hconn.nonempty.some
  have pick : ∀ c d : Fin 2, ∃ b : Bool, d = orient b c := by decide
  have step : ∀ (b : Bool) (c d c' d' : Fin 2), c ≠ d → c' ≠ d' →
      c' = orient b c → d' = orient b d := by decide
  obtain ⟨b, hb⟩ := pick (L.cool root) (M.cool (f root))
  refine ⟨b, fun z ↦ ?_⟩
  have h := (reachable_iff_reflTransGen ..).mp (hconn root z)
  induction h with
  | refl => exact hb
  | tail _ hadj ih =>
    exact step b _ _ _ _ (cool_ne_of_adj L hadj) (cool_ne_of_adj M (f.toHom.map_rel hadj)) ih

private theorem exists_label_map (f : Copy L.graph M.graph) (b : Bool)
    (hc : ∀ z, M.cool (f z) = orient b (L.cool z)) :
    ∃ g : E → R, Injective g ∧
      (∀ e, f (L.left e) = if b then M.right (g e) else M.left (g e)) ∧
      (∀ e, f (L.right e) = if b then M.left (g e) else M.right (g e)) := by
  have lift (e : E) : ∃ q : R,
      f (L.left e) = (if b then M.right q else M.left q) ∧
      f (L.right e) = (if b then M.left q else M.right q) := by
    have h : M.graph.Adj (f (L.left e)) (f (L.right e)) := f.toHom.map_rel (graph_adj_label L e)
    have h₀ := hc (L.left e)
    rw [L.hl] at h₀
    rcases h.2 with ⟨q, hx, hy⟩ | ⟨q, hy, hx⟩
    · rw [hx, M.hl] at h₀
      cases b
      · exact ⟨q, hx, hy⟩
      · exact (Fin.zero_ne_one h₀).elim
    · rw [hx, M.hr] at h₀
      cases b
      · exact (Fin.zero_ne_one h₀.symm).elim
      · exact ⟨q, hx, hy⟩
  choose g hl hr using lift
  refine ⟨g, ?_, hl, hr⟩
  intro e q h
  refine L.sep (Prod.ext (f.injective ?_) (f.injective ?_))
  · change f (L.left e) = f (L.left q)
    rw [hl, hl, h]
  · change f (L.right e) = f (L.right q)
    rw [hr, hr, h]

/-- An ordinary copy of a connected bipartite pattern lifts to a copy between
its two-apex subdivisions. In the swapped case this applies `Fin.rev` both to
the two apices and to the indices along each subdivided edge. -/
theorem subGraph_isContained_of_connected (k : ℕ) (hconn : L.graph.Connected)
    (h : L.graph ⊑ M.graph) : L.subGraph k ⊑ M.subGraph k := by
  obtain ⟨f⟩ := h
  obtain ⟨b, hc⟩ := exists_orientation L M hconn f
  obtain ⟨g, hg, hl, hr⟩ := exists_label_map L M f b hc
  let t : Apex.SubVertex V E k → Apex.SubVertex X R k :=
    Sum.map (Sum.map (orient b) f) (Prod.map g (orient b))
  have ht : Injective t := ((orient_injective b).sumMap f.injective).sumMap
    (hg.prodMap (orient_injective b))
  have hn (e : E) (j : Fin (k + 2)) : t (L.node k e j) = M.node k (g e) (orient b j) := by
    induction j using Fin.cases with
    | zero => cases b <;> simp [orient, t, hl]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        change t (L.node k e (Fin.last (k + 1))) = M.node k (g e) (orient b (Fin.last (k + 1)))
        cases b <;> simp [orient, t, hr]
      | cast i =>
        have hrev : i.castSucc.succ.rev = i.rev.castSucc.succ := by
          rw [Fin.rev_succ, Fin.rev_castSucc]
          rfl
        cases b <;> simp [orient, t, hrev]
  have directed {x y : Apex.SubVertex V E k} (hne : x ≠ y) (h :
      (∃ z, x = .inl (.inl (L.cool z)) ∧ y = .inl (.inr z)) ∨
      (∃ e, ∃ j : Fin (k + 1), x = L.node k e j.castSucc ∧ y = L.node k e j.succ)) :
      (M.subGraph k).Adj (t x) (t y) := by
    refine ⟨ht.ne hne, ?_⟩
    rcases h with ⟨z, rfl, rfl⟩ | ⟨e, j, rfl, rfl⟩
    · exact Or.inl (Or.inl ⟨f z, congrArg (fun c ↦ Sum.inl (Sum.inl c)) (hc z).symm, rfl⟩)
    · rw [hn, hn]
      cases b
      · exact Or.inl (Or.inr ⟨g e, j, rfl, rfl⟩)
      · refine Or.inr (Or.inr ⟨g e, j.rev, ?_, ?_⟩)
        · exact congrArg (M.node k (g e)) (Fin.rev_succ j)
        · exact congrArg (M.node k (g e)) (Fin.rev_castSucc j)
  refine ⟨⟨⟨t, ?_⟩, ht⟩⟩
  intro x y hxy
  rcases hxy.2 with hf | hr
  · exact directed hxy.1 hf
  · exact (directed hxy.1.symm hr).symm

end Apex.Pattern

namespace Routing
variable {V E W : Type*} {k D : ℕ}

private abbrev leftVal (p : Word W (k + 3)) : W := p ⟨1, by omega⟩
private abbrev rightVal (p : Word W (k + 3)) : W := p ⟨k + 2, by omega⟩
private abbrev midVal (p : Word W (k + 3)) (i : Fin k) : W := p ⟨2 + i.val, by omega⟩

open Classical in
/-- The actual host vertices used by the link graph (no isolated padding vertices). -/
noncomputable def recordLinkVertices (A : Finset (Word W (k + 3))) : Finset W :=
  A.image leftVal ∪ A.image rightVal

open Classical in
/-- Position colors separate the two endpoint images, not merely the two ends
of each individual path. -/
theorem disjoint_recordLinkSides (A : Finset (Word W (k + 3))) (χ : W → Fin (k + 4))
    (hχ : ∀ p ∈ A, ∀ i, χ (p i) = i) :
    Disjoint (A.image (fun p ↦ p ⟨1, by omega⟩)) (A.image (fun p ↦ p ⟨k + 2, by omega⟩)) := by
  apply Finset.disjoint_left.mpr
  intro w hw₁ hw₂
  obtain ⟨p, hp, h₁⟩ := mem_image.mp hw₁
  obtain ⟨q, hq, h₂⟩ := mem_image.mp hw₂
  have he : (⟨1, by omega⟩ : Fin (k + 4)) = ⟨k + 2, by omega⟩ :=
    (hχ p hp _).symm.trans ((congrArg χ (h₁.trans h₂.symm)).trans (hχ q hq _))
  have h : (1 : ℕ) = k + 2 := congrArg Fin.val he
  omega

private theorem covered {A : Finset (Word W (k + 3))} (z : recordLinkVertices A) :
    ∃ p : A, z.val = leftVal p.val ∨ z.val = rightVal p.val := by
  classical
  have h := z.property
  change z.val ∈ A.image leftVal ∪ A.image rightVal at h
  rcases mem_union.mp h with h | h <;> obtain ⟨p, hp, he⟩ := mem_image.mp h
  · exact ⟨⟨p, hp⟩, Or.inl he.symm⟩
  · exact ⟨⟨p, hp⟩, Or.inr he.symm⟩

private theorem adj_leftVal {G : SimpleGraph W} {p : Word W (k + 3)} {u v : W}
    (hp : Word.Valid G p) (he : Word.ends p = (u, v)) : G.Adj u (leftVal p) := by
  have hu : p 0 = u := congrArg Prod.fst he
  rw [← hu]
  exact hp.2 0

private theorem adj_rightVal {G : SimpleGraph W} {p : Word W (k + 3)} {u v : W}
    (hp : Word.Valid G p) (he : Word.ends p = (u, v)) : G.Adj v (rightVal p) := by
  have hv : p (Fin.last (k + 3)) = v := congrArg Prod.snd he
  rw [← hv]
  exact (hp.2 (Fin.last (k + 2))).symm

/-- The first link side is contained in `N(u)` and the second in `N(v)`. -/
theorem card_recordLinkVertices_le [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (A : Finset (Word W (k + 3))) (u v : W) (hvalid : ∀ p ∈ A, Word.Valid G p)
    (hends : ∀ p ∈ A, Word.ends p = (u, v)) : (recordLinkVertices A).card ≤ G.degree u + G.degree v := by
  classical
  have h₁ : A.image leftVal ⊆ G.neighborFinset u := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (G.mem_neighborFinset ..).mpr (adj_leftVal (hvalid p hp) (hends p hp))
  have h₂ : A.image rightVal ⊆ G.neighborFinset v := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (G.mem_neighborFinset ..).mpr (adj_rightVal (hvalid p hp) (hends p hp))
  exact (card_union_le ..).trans (Nat.add_le_add (card_le_card h₁) (card_le_card h₂))

private def leftNode (A : Finset (Word W (k + 3))) (p : A) : recordLinkVertices A := by
  classical
  exact ⟨leftVal p.val, mem_union_left _ (mem_image_of_mem _ p.property)⟩

private def rightNode (A : Finset (Word W (k + 3))) (p : A) : recordLinkVertices A := by
  classical
  exact ⟨rightVal p.val, mem_union_right _ (mem_image_of_mem _ p.property)⟩

/-- Join the two distinguished neighbors of each record, as an unordered edge.
The graph itself depends only on `A`, not on the witnesses of any hypotheses. -/
def recordLinkGraph (A : Finset (Word W (k + 3))) : SimpleGraph (recordLinkVertices A) :=
  SimpleGraph.fromRel fun x y ↦ ∃ p : A, x = leftNode A p ∧ y = rightNode A p

/-- Concrete description of adjacency by the two raw path positions. -/
theorem recordLinkGraph_adj_iff (A : Finset (Word W (k + 3))) (x y : recordLinkVertices A) :
    (recordLinkGraph A).Adj x y ↔ x ≠ y ∧ ∃ p ∈ A,
      (x.val = p ⟨1, by omega⟩ ∧ y.val = p ⟨k + 2, by omega⟩) ∨
      (y.val = p ⟨1, by omega⟩ ∧ x.val = p ⟨k + 2, by omega⟩) := by
  constructor
  · rintro ⟨hne, ⟨p, hx, hy⟩ | ⟨p, hy, hx⟩⟩
    · exact ⟨hne, p.val, p.property, Or.inl ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩⟩
    · exact ⟨hne, p.val, p.property, Or.inr ⟨congrArg Subtype.val hy, congrArg Subtype.val hx⟩⟩
  · rintro ⟨hne, p, hp, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact ⟨hne, Or.inl ⟨⟨p, hp⟩, Subtype.ext hx, Subtype.ext hy⟩⟩
    · exact ⟨hne, Or.inr ⟨⟨p, hp⟩, Subtype.ext hy, Subtype.ext hx⟩⟩

open Classical in
/-- The ordered presentation of the link. Its simple graph uses no orientation. -/
private noncomputable def linkPattern (A : Finset (Word W (k + 3))) (χ : W → Fin (k + 4))
    (hχ : ∀ p ∈ A, ∀ i, χ (p i) = i)
    (hpair : Injective (fun p : {p // p ∈ A} ↦ (leftVal p.val, rightVal p.val))) :
    Apex.Pattern (recordLinkVertices A) A where
  left := leftNode A
  right := rightNode A
  cool z := if (χ z.val).val = 1 then 0 else 1
  hl p := if_pos (congrArg Fin.val (hχ p.val p.property ⟨1, by omega⟩))
  hr p := if_neg (by
    have h : (χ (rightVal p.val)).val = k + 2 := congrArg Fin.val (hχ p.val p.property _)
    change (χ (rightVal p.val)).val ≠ 1
    omega)
  sep := by
    intro p q he
    apply hpair
    exact congrArg (Prod.map Subtype.val Subtype.val) he

/-- With at least one record the two pins have different colors. We can realize
*all* the labelled subdivisions simultaneously, using each stored middle once. -/
private theorem realize_linkPattern {G : SimpleGraph W}
    (A : Finset (Word W (k + 3))) (u v : W) (χ : W → Fin (k + 4))
    (hvalid : ∀ p ∈ A, Word.Valid G p) (hends : ∀ p ∈ A, Word.ends p = (u, v))
    (hχ : ∀ p ∈ A, ∀ i, χ (p i) = i)
    (hpair : Injective (fun p : {p // p ∈ A} ↦ (leftVal p.val, rightVal p.val)))
    (hmid : Injective (fun z : {p // p ∈ A} × Fin k ↦ midVal z.1.val z.2))
    (hA : A.Nonempty) : (linkPattern A χ hχ hpair).subGraph k ⊑ G := by
  let M := linkPattern A χ hχ hpair
  let a (c : Fin 2) := if c = 0 then u else v
  let m (z : A × Fin k) := midVal z.1.val z.2
  let role (w : W) := (χ w).val
  have pos (p : A) (i : Fin (k + 4)) : role (p.val i) = i.val :=
    congrArg Fin.val (hχ p.val p.property i)
  obtain ⟨p₀, hp₀⟩ := hA
  have hu : role u = 0 := by
    have he : p₀ 0 = u := congrArg Prod.fst (hends p₀ hp₀)
    rw [← he]; exact pos ⟨p₀, hp₀⟩ 0
  have hv : role v = k + 3 := by
    have he : p₀ (Fin.last (k + 3)) = v := congrArg Prod.snd (hends p₀ hp₀)
    rw [← he]; exact pos ⟨p₀, hp₀⟩ (Fin.last (k + 3))
  have huv : u ≠ v := by intro h; rw [h] at hu; omega
  have ha : Injective a := by
    intro c d he
    fin_cases c <;> fin_cases d <;> first | rfl | exact (huv he).elim | exact (huv he.symm).elim
  have pin (c : Fin 2) : role (a c) = 0 ∨ role (a c) = k + 3 := by
    fin_cases c
    · exact Or.inl hu
    · exact Or.inr hv
  have old (z : recordLinkVertices A) : role z.val = 1 ∨ role z.val = k + 2 := by
    obtain ⟨p, h | h⟩ := covered z
    · rw [h]; exact Or.inl (pos p _)
    · rw [h]; exact Or.inr (pos p _)
  have mid (q : A × Fin k) : role (m q) = 2 + q.2.val := pos q.1 _
  have pinOld (c : Fin 2) (z : recordLinkVertices A) : a c ≠ z.val := by
    intro h; have h₁ := pin c; have h₂ := old z; rw [h] at h₁; omega
  have pinMid (c : Fin 2) (q : A × Fin k) : a c ≠ m q := by
    intro h; have h₁ := pin c; have h₂ := mid q; have := q.2.isLt; rw [h] at h₁; omega
  have oldMid (z : recordLinkVertices A) (q : A × Fin k) : z.val ≠ m q := by
    intro h; have h₁ := old z; have h₂ := mid q; have := q.2.isLt; rw [h] at h₁; omega
  apply M.isContained_of_routes k a Subtype.val m
  · exact (ha.sumElim Subtype.val_injective pinOld).sumElim hmid (by
      rintro (c | z) q
      · exact pinMid c q
      · exact oldMid z q)
  · intro z
    obtain ⟨p, h | h⟩ := covered z
    · have hz : z = M.left p := Subtype.ext h
      rw [hz, M.hl]; exact adj_leftVal (hvalid p.val p.property) (hends p.val p.property)
    · have hz : z = M.right p := Subtype.ext h
      rw [hz, M.hr]; exact adj_rightVal (hvalid p.val p.property) (hends p.val p.property)
  · intro p j
    have eq_seg (t : Fin (k + 2)) : M.route k Subtype.val m p t = Word.seg p.val 1 (k + 1) (by omega) t := by
      induction t using Fin.cases with
      | zero => rfl
      | succ t =>
        induction t using Fin.lastCases with
        | last =>
          simp only [Apex.Pattern.route, Fin.cons_succ, Fin.snoc_last]
          change p.val ⟨k + 2, _⟩ = p.val ⟨1 + (Fin.last k).succ.val, _⟩
          exact congrArg p.val (Fin.ext (by simp; omega))
        | cast i =>
          simp only [Apex.Pattern.route, Fin.cons_succ, Fin.snoc_castSucc]
          change p.val ⟨2 + i.val, _⟩ = p.val ⟨1 + i.castSucc.succ.val, _⟩
          exact congrArg p.val (Fin.ext (by simp; omega))
    rw [eq_seg, eq_seg]
    exact ((hvalid p.val p.property).seg 1 (k + 1) (by omega)).2 j

open Classical in
/-- The link is an ordinary bipartite `L.graph`-free simple graph, with exactly
one edge per record. This statement also handles `A = ∅`: a hypothetical copy
would supply a link vertex, hence a record. -/
theorem recordLinkGraph_spec {G : SimpleGraph W} (L : Apex.Pattern V E)
    (hconn : L.graph.Connected) (hfree : (L.subGraph k).Free G)
    (A : Finset (Word W (k + 3))) (u v : W) (χ : W → Fin (k + 4))
    (hvalid : ∀ p ∈ A, Word.Valid G p) (hends : ∀ p ∈ A, Word.ends p = (u, v))
    (hχ : ∀ p ∈ A, ∀ i, χ (p i) = i)
    (hpair : Injective (fun p : {p // p ∈ A} ↦ (p.val ⟨1, by omega⟩, p.val ⟨k + 2, by omega⟩)))
    (hmid : Injective (fun z : {p // p ∈ A} × Fin k ↦ z.1.val ⟨2 + z.2.val, by omega⟩)) :
    (recordLinkGraph A).IsBipartite ∧ (recordLinkGraph A).edgeFinset.card = A.card ∧
      L.graph.Free (recordLinkGraph A) := by
  let M := linkPattern A χ hχ hpair
  refine ⟨M.isBipartite_graph, ?_, ?_⟩
  · calc
      (recordLinkGraph A).edgeFinset.card = Fintype.card M.graph.edgeSet := M.graph.card_edgeSet.symm
      _ = Fintype.card A := (Fintype.card_congr M.labelEquivEdgeSet).symm
      _ = A.card := Fintype.card_coe A
  · change L.graph.Free M.graph
    intro h
    obtain ⟨z⟩ := hconn.nonempty
    obtain ⟨p, _⟩ := covered (h.some z)
    exact hfree ((L.subGraph_isContained_of_connected M k hconn h).trans
      (realize_linkPattern A u v χ hvalid hends hχ hpair hmid ⟨p.val, p.property⟩))

/-- A pinned family of role-colored simple paths with distinct link pairs and
injectively stored middle vertices is bounded by the ordinary extremal number
on at most twice the maximum degree. No extra orientation constraint is imposed
on copies of the forbidden graph. -/
theorem bound_records_by_extremal [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (L : Apex.Pattern V E) (hconn : L.graph.Connected) (hfree : (L.subGraph k).Free G)
    (hD : ∀ w, G.degree w ≤ D) (A : Finset (Word W (k + 3))) (u v : W) (χ : W → Fin (k + 4))
    (hvalid : ∀ p ∈ A, Word.Valid G p) (hends : ∀ p ∈ A, Word.ends p = (u, v))
    (hχ : ∀ p ∈ A, ∀ i, χ (p i) = i)
    (hpair : Injective (fun p : {p // p ∈ A} ↦ (p.val ⟨1, by omega⟩, p.val ⟨k + 2, by omega⟩)))
    (hmid : Injective (fun z : {p // p ∈ A} × Fin k ↦ z.1.val ⟨2 + z.2.val, by omega⟩)) :
    ∃ h : ℕ, h ≤ 2 * D ∧ A.card ≤ SimpleGraph.extremalNumber h L.graph := by
  classical
  obtain ⟨_, heq, hJ⟩ := recordLinkGraph_spec L hconn hfree A u v χ hvalid hends hχ hpair hmid
  refine ⟨(recordLinkVertices A).card, ?_, ?_⟩
  · exact (card_recordLinkVertices_le A u v hvalid hends).trans
      ((Nat.add_le_add (hD u) (hD v)).trans (by omega))
  · simpa only [Fintype.card_coe, heq] using card_edgeFinset_le_extremalNumber hJ

end Routing
end Erdos571
