import Submission.LeafPeeling
import Submission.SmallSideClassify

/-!
# Structural classification for bipartite graphs with a three-vertex side

All graph copies in this file are non-induced.  The envelope has three left
vertices, two universal right vertices, and `t` copies of each of the three
possible two-element left neighborhoods.  We treat partial bipartitions as
well: any unassigned isolated vertices are placed in the complementary side.

The envelope is defined locally, independently of `Submission.ThreeSideUpper`.
The 2-core used below is the unique maximal induced minimum-degree-two graph
of `Submission.LeafPeeling`.  No declaration from `Submission.Spec` is used.
-/

open SimpleGraph

namespace Erdos713ThreeSideStructure

/-- A right vertex of the envelope is either universal or omits one left label. -/
def rightAdj {t : ℕ} (i : Fin 3) : Fin 2 ⊕ (Fin 3 × Fin t) → Prop
  | .inl _ => True
  | .inr (j, _) => i ≠ j

/-- The explicit three-side envelope, with `5 + 3 * t` vertices. -/
def envelope (t : ℕ) : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin t))) where
  Adj p q := match p, q with
    | .inl i, .inr r => rightAdj i r
    | .inr r, .inl i => rightAdj i r
    | _, _ => False
  symm.symm := by
    intro p q h
    cases p <;> cases q <;> simp_all
  loopless.irrefl := by
    intro p
    cases p <;> simp

instance (t : ℕ) : DecidableRel (envelope t).Adj := by
  intro p q
  cases p with
  | inl i =>
    cases q with
    | inl j => exact isFalse id
    | inr r => cases r <;> dsimp [envelope, rightAdj] <;> infer_instance
  | inr r =>
    cases q with
    | inl i => cases r <;> dsimp [envelope, rightAdj] <;> infer_instance
    | inr r => exact isFalse id

@[simp] theorem envelope_adj_universal (t : ℕ) (i : Fin 3) (q : Fin 2) :
    (envelope t).Adj (Sum.inl i) (Sum.inr (Sum.inl q)) := by
  simp [envelope, rightAdj]

@[simp] theorem envelope_adj_missing (t : ℕ) (i j : Fin 3) (k : Fin t) :
    (envelope t).Adj (Sum.inl i) (Sum.inr (Sum.inr (j, k))) ↔ i ≠ j := Iff.rfl

@[simp] theorem envelope_no_left_edge (t : ℕ) (i j : Fin 3) :
    ¬ (envelope t).Adj (Sum.inl i) (Sum.inl j) := by simp [envelope]

@[simp] theorem envelope_no_right_edge (t : ℕ) (i j : Fin 2 ⊕ (Fin 3 × Fin t)) :
    ¬ (envelope t).Adj (Sum.inr i) (Sum.inr j) := by simp [envelope]

/-- The envelope has exactly three left and `2 + 3t` right vertices. -/
theorem envelope_vertex_card (t : ℕ) :
    Fintype.card (Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin t))) = 5 + 3 * t := by
  simp [Fintype.card_sum, Fintype.card_prod]
  omega

/-- The envelope itself contains no `K₃,₃`: three vertices in one class of a
copy must occupy all the left labels, and then only the two universal right
vertices can be adjacent to all of them. -/
theorem envelope_K33_free (t : ℕ) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free (envelope t) := by
  classical
  let W := Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin t))
  have orient (a b : Fin 3 → W) (ha : Function.Injective a) (hb : Function.Injective b)
      (hab : ∀ i j, (envelope t).Adj (a i) (b j))
      (h0 : ∃ k, a 0 = Sum.inl k) : False := by
    obtain ⟨k₀, hk₀⟩ := h0
    have hbRight (j : Fin 3) : ∃ r, b j = Sum.inr r := by
      have h := hab 0 j
      rw [hk₀] at h
      cases hj : b j with
      | inl k => simp [hj, envelope] at h
      | inr r => exact ⟨r, rfl⟩
    obtain ⟨r₀, hr₀⟩ := hbRight 0
    have haLeft (i : Fin 3) : ∃ k, a i = Sum.inl k := by
      have h := hab i 0
      rw [hr₀] at h
      cases hi : a i with
      | inl k => exact ⟨k, rfl⟩
      | inr r => simp [hi, envelope] at h
    let aL : Fin 3 → Fin 3 := fun i => Classical.choose (haLeft i)
    let bR : Fin 3 → Fin 2 ⊕ (Fin 3 × Fin t) := fun j => Classical.choose (hbRight j)
    have haL (i : Fin 3) : a i = Sum.inl (aL i) := Classical.choose_spec (haLeft i)
    have hbR (j : Fin 3) : b j = Sum.inr (bR j) := Classical.choose_spec (hbRight j)
    have haLinj : Function.Injective aL := by
      intro i j hij
      apply ha
      rw [haL i, haL j, hij]
    have hbRinj : Function.Injective bR := by
      intro i j hij
      apply hb
      rw [hbR i, hbR j, hij]
    have haLsurj : Function.Surjective aL := Finite.injective_iff_surjective.mp haLinj
    have hfull (j : Fin 3) : ∃ q : Fin 2, bR j = Sum.inl q := by
      cases hj : bR j with
      | inl q => exact ⟨q, rfl⟩
      | inr p =>
        obtain ⟨i, hi⟩ := haLsurj p.1
        have hadj := hab i j
        rw [haL i, hbR j, hj] at hadj
        have hne : aL i ≠ p.1 := by
          cases p
          exact hadj
        exact (hne hi).elim
    let bQ : Fin 3 → Fin 2 := fun j => Classical.choose (hfull j)
    have hbQ (j : Fin 3) : bR j = Sum.inl (bQ j) := Classical.choose_spec (hfull j)
    have hbQinj : Function.Injective bQ := by
      intro i j hij
      apply hbRinj
      rw [hbQ i, hbQ j, hij]
    have hc := Fintype.card_le_of_injective bQ hbQinj
    simp only [Fintype.card_fin] at hc
    omega
  intro hcopy
  obtain ⟨f⟩ := hcopy
  let a : Fin 3 → W := fun i => f (Sum.inl i)
  let b : Fin 3 → W := fun j => f (Sum.inr j)
  have ha : Function.Injective a := by
    intro i j hij
    exact Sum.inl_injective (f.injective hij)
  have hb : Function.Injective b := by
    intro i j hij
    exact Sum.inr_injective (f.injective hij)
  have hab (i j : Fin 3) : (envelope t).Adj (a i) (b j) :=
    f.toHom.map_adj (by simp)
  cases h0 : a 0 with
  | inl k => exact orient a b ha hb hab ⟨k, h0⟩
  | inr r =>
    have hb0 : ∃ k, b 0 = Sum.inl k := by
      have h := hab 0 0
      rw [h0] at h
      cases hb0 : b 0 with
      | inl k => exact ⟨k, rfl⟩
      | inr r' => simp [hb0, envelope] at h
    exact orient b a hb ha (fun i j => (hab j i).symm) hb0

/-- A right vertex meets every one of the three left labels.  When fewer than
three left labels are occupied, there are no such vertices. -/
def FullRight {V : Type*} (G : SimpleGraph V) {s : Set V}
    (e : s ↪ Fin 3) (y : V) : Prop :=
  ∀ i : Fin 3, ∃ x : s, e x = i ∧ G.Adj x y

/-- When all three labels are occupied, `FullRight` says exactly that the
right vertex is adjacent to the entire small side. -/
theorem fullRight_iff_complete {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s : Set V} (e : s ↪ Fin 3) (hs : s.ncard = 3) (y : V) :
    FullRight G e y ↔ ∀ x : s, G.Adj x y := by
  classical
  have hcard : Fintype.card s = Fintype.card (Fin 3) := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using hs
  have esurj : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, hcard⟩).2
  constructor
  · intro h x
    obtain ⟨x', hx', hadj⟩ := h (e x)
    have : x' = x := e.injective hx'
    simpa only [this] using hadj
  · intro h i
    obtain ⟨x, rfl⟩ := esurj i
    exact ⟨x, rfl, h x⟩

/-- With at most two occupied left labels, every right vertex can be put in a
pair class using one of the vacant labels, even if it meets all of `s`. -/
theorem not_fullRight_of_side_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s : Set V} (e : s ↪ Fin 3) (hs : s.ncard ≤ 2) (y : V) :
    ¬ FullRight G e y := by
  classical
  intro h
  have esurj : Function.Surjective e := by
    intro i
    obtain ⟨x, hxi, _⟩ := h i
    exact ⟨x, hxi⟩
  have hc := Fintype.card_le_of_surjective e esurj
  simp only [Set.fintypeCard_eq_ncard, Fintype.card_fin] at hc
  omega

open scoped Classical in
/-- In a `K₃,₃`-free graph there are at most two fully adjacent right
vertices, even before assuming that the whole graph is bipartite. -/
theorem fullRight_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s : Set V} (e : s ↪ Fin 3)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) :
    {y : (sᶜ : Set V) | FullRight G e y}.ncard ≤ 2 := by
  classical
  let R : Type _ := (sᶜ : Set V)
  let F : Set R := {y | FullRight G e y}
  change F.ncard ≤ 2
  rw [← Set.fintypeCard_eq_ncard]
  by_contra hn
  have hthree : 3 ≤ Fintype.card F := by omega
  have hnonempty : Nonempty F := Fintype.card_pos_iff.mp (by omega)
  let y₀ : F := Classical.choice hnonempty
  have esurj : Function.Surjective e := by
    intro i
    obtain ⟨x, hxi, _⟩ := y₀.property i
    exact ⟨x, hxi⟩
  have hs3 : s.ncard = 3 := by
    have hc := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective, esurj⟩)
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using hc
  let eF : F ↪ V := ⟨fun y => ((y : R) : V), by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact hab⟩
  let U : Finset V := Finset.univ.map eF
  have hU : 3 ≤ U.card := by simpa [U] using hthree
  obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq hU
  apply hfree
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨s.toFinset, T, ?_, ?_, ?_⟩
  · simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] using hs3
  · simpa only [Fintype.card_fin] using hT
  · intro x hx z hz
    obtain ⟨y, _, hyz⟩ := Finset.mem_map.mp (hTU hz)
    have hx' : x ∈ s := by simpa using hx
    obtain ⟨w, hw, hadj⟩ := y.property (e ⟨x, hx'⟩)
    have hw' : w = ⟨x, hx'⟩ := e.injective hw
    subst w
    change (y : R).val = z at hyz
    simpa only [hyz] using hadj

/-- The side-preserving injection underlying the envelope classification.
The two universal labels are reserved for fully adjacent vertices, while
all other vertices use a missing label and their unique vertex index. -/
theorem exists_envelope_side_maps {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s : Set V} (hs : s.ncard ≤ 3)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) :
    ∃ (eL : s ↪ Fin 3)
      (eR : (sᶜ : Set V) ↪ Fin 2 ⊕ (Fin 3 × Fin (Fintype.card V))),
      (∀ (x : s) (y : (sᶜ : Set V)), G.Adj x y → rightAdj (eL x) (eR y)) ∧
      (∀ y, (∃ q : Fin 2, eR y = Sum.inl q) ↔ FullRight G eL y) := by
  classical
  have hcard : Fintype.card s ≤ Fintype.card (Fin 3) := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using hs
  let eL : s ↪ Fin 3 := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let R : Type _ := (sᶜ : Set V)
  let F : Set R := {y | FullRight G eL y}
  have hfcard : Fintype.card F ≤ Fintype.card (Fin 2) := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using
      fullRight_card_le_two G eL hfree
  let eF : F ↪ Fin 2 := Classical.choice (Function.Embedding.nonempty_of_card_le hfcard)
  let eV : V ↪ Fin (Fintype.card V) := (Fintype.equivFin V).toEmbedding
  have hmissing (y : R) (hy : ¬ FullRight G eL y) :
      ∃ i : Fin 3, ∀ x : s, G.Adj x y → eL x ≠ i := by
    change ¬ (∀ i : Fin 3, ∃ x : s, eL x = i ∧ G.Adj x y) at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, fun x hx heq => hi x heq hx⟩
  let f : R → Fin 2 ⊕ (Fin 3 × Fin (Fintype.card V)) := fun y =>
    if hy : FullRight G eL y then Sum.inl (eF ⟨y, hy⟩)
    else Sum.inr (Classical.choose (hmissing y hy), eV y)
  have hinj : Function.Injective f := by
    intro y z heq
    by_cases hy : FullRight G eL y <;> by_cases hz : FullRight G eL z
    · simp only [f, dif_pos hy, dif_pos hz, Sum.inl.injEq] at heq
      exact congrArg Subtype.val (eF.injective heq)
    · simp [f, hy, hz] at heq
    · simp [f, hy, hz] at heq
    · simp only [f, dif_neg hy, dif_neg hz, Sum.inr.injEq, Prod.mk.injEq] at heq
      apply Subtype.ext
      exact eV.injective heq.2
  let eR : R ↪ Fin 2 ⊕ (Fin 3 × Fin (Fintype.card V)) := ⟨f, hinj⟩
  refine ⟨eL, eR, ?_, ?_⟩
  · intro x y hxy
    by_cases hy : FullRight G eL y
    · simp [eR, f, hy, rightAdj]
    · have h := (Classical.choose_spec (hmissing y hy)) x hxy
      simpa [eR, f, hy, rightAdj] using h
  · intro y
    by_cases hy : FullRight G eL y <;> simp [eR, f, hy]

/-- A finite bipartite graph with one side of size at most three and no
`K₃,₃` embeds (not necessarily induced) in the envelope with parameter
`|V(G)|`.  Vertices outside a partial bipartition are included as well. -/
theorem contained_envelope_of_small_side {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) :
    G ⊑ envelope (Fintype.card V) := by
  classical
  have aux (s t : Set V) (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 3) :
      G ⊑ envelope (Fintype.card V) := by
    have hc := Erdos713SmallSide.bipartiteWith_compl h
    obtain ⟨eL, eR, hadj, _⟩ := exists_envelope_side_maps G hs hfree
    let e : V ↪ Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin (Fintype.card V))) :=
      (Equiv.Set.sumCompl s).symm.toEmbedding |>.trans (eL.sumMap eR)
    let hom : G →g envelope (Fintype.card V) := {
      toFun := e
      map_rel' := by
        intro x y hxy
        rcases hc.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simpa [e, envelope, Equiv.Set.sumCompl_symm_apply_of_mem hx,
            Equiv.Set.sumCompl_symm_apply_of_notMem hy] using hadj ⟨x, hx⟩ ⟨y, hy⟩ hxy
        · simpa [e, envelope, Equiv.Set.sumCompl_symm_apply_of_notMem hx,
            Equiv.Set.sumCompl_symm_apply_of_mem hy] using hadj ⟨y, hy⟩ ⟨x, hx⟩ hxy.symm
    }
    exact ⟨⟨hom, e.injective⟩⟩
  rcases hsmall with hs | ht
  · exact aux s t h hs
  · exact aux t s h.symm ht

/-- Equivalent dichotomy: a three-side graph contains `K₃,₃` or embeds in
its explicit envelope. -/
theorem small_side_K33_or_envelope {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) :
    completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G ∨
      G ⊑ envelope (Fintype.card V) := by
  classical
  by_cases hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G
  · exact Or.inl hK
  · exact Or.inr (contained_envelope_of_small_side G h hsmall hK)

/-- Exact classification: for a graph with a small bipartition side, absence
of `K₃,₃` is equivalent to containment in its order-parameter envelope. -/
theorem contained_envelope_iff_K33_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) :
    G ⊑ envelope (Fintype.card V) ↔
      (completeBipartiteGraph (Fin 3) (Fin 3)).Free G := by
  constructor
  · intro hsub hK
    exact envelope_K33_free _ (hK.trans hsub)
  · exact contained_envelope_of_small_side G h hsmall

/-- In the labeled `Fin q` formulation, the envelope parameter is exactly
`q`, not merely a cardinal expression propositionally equal to `q`. -/
theorem contained_envelope_fin_iff_K33_free (q : ℕ) (G : SimpleGraph (Fin q))
    {s t : Set (Fin q)} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) :
    G ⊑ envelope q ↔ (completeBipartiteGraph (Fin 3) (Fin 3)).Free G := by
  have hc : Fintype.card (Fin q) = q := Fintype.card_fin q
  exact (congrArg (fun n : ℕ => G ⊑ envelope n ↔
      (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) hc).mp
      (contained_envelope_iff_K33_free G h hsmall)

/-- The labeled one-way form of the same structural classification. -/
theorem contained_envelope_fin_of_small_side (q : ℕ) (G : SimpleGraph (Fin q))
    {s t : Set (Fin q)} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) :
    G ⊑ envelope q :=
  (contained_envelope_fin_iff_K33_free q G h hsmall).mpr hfree

/-! ## Four-cycle-free minimum-degree-two graphs and 2-cores -/

/-- In a `C₄`-free graph, if every vertex of the complementary bipartition
side has at least two neighbors, that side has at most one vertex for each
unordered pair of vertices of the first side.  This bound is valid for a
first side of *any* finite size. -/
theorem compl_card_le_choose_two_of_C4_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s : Set V} (h : G.IsBipartiteWith s sᶜ)
    (hfree : (cycleGraph 4).Free G)
    (hdeg : ∀ y ∈ sᶜ, 2 ≤ (G.neighborSet y).ncard) :
    sᶜ.ncard ≤ (s.ncard).choose 2 := by
  classical
  let L : Finset V := s.toFinset
  let R : Type _ := (sᶜ : Set V)
  have hpair (y : R) : ∃ p : Finset V, p ∈ L.powersetCard 2 ∧
      ∀ x ∈ p, G.Adj x y := by
    have hd : 1 < (G.neighborSet (y : V)).ncard := by
      have := hdeg y y.property
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hd
    have has : a ∈ s := h.symm.mem_of_mem_adj y.property ha
    have hbs : b ∈ s := h.symm.mem_of_mem_adj y.property hb
    refine ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨?_, by simp [hab]⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [L] using has
      · simpa [L] using hbs
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha.symm
      · exact hb.symm
  let pair (y : R) : Finset V := Classical.choose (hpair y)
  let f : R → {p : Finset V // p ∈ L.powersetCard 2} :=
    fun y => ⟨pair y, (Classical.choose_spec (hpair y)).1⟩
  have hinj : Function.Injective f := by
    intro y z heq
    by_contra hyz
    have hp : pair y = pair z := congrArg Subtype.val heq
    have hpcard : (pair y).card = 2 :=
      (Finset.mem_powersetCard.mp (Classical.choose_spec (hpair y)).1).2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (pair y).card)
    have hya : G.Adj a y := (Classical.choose_spec (hpair y)).2 a ha
    have hyb : G.Adj b y := (Classical.choose_spec (hpair y)).2 b hb
    have hzadjs : ∀ x ∈ pair z, G.Adj x z := (Classical.choose_spec (hpair z)).2
    have hza : G.Adj a z := hzadjs a (by rw [← hp]; exact ha)
    have hzb : G.Adj b z := hzadjs b (by rw [← hp]; exact hb)
    have hyz' : (y : V) ≠ (z : V) := fun h => hyz (Subtype.ext h)
    have hK : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G := by
      apply completeBipartiteGraph_isContained_iff.mpr
      refine ⟨{a, b}, {(y : V), (z : V)}, ?_, ?_, ?_⟩
      · simp [hab]
      · simp [hyz']
      · intro u hu v hv
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hya
        · exact hza
        · exact hyb
        · exact hzb
    exact hfree (Erdos713C4Upper.K22_iso_cycle4.symm.isContained.trans hK)
  have hc := Fintype.card_le_of_injective f hinj
  have hpairs : Fintype.card {p : Finset V // p ∈ L.powersetCard 2} =
      (s.ncard).choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard]
    simp only [L, Set.toFinset_card, Set.fintypeCard_eq_ncard]
  simpa only [R, Set.fintypeCard_eq_ncard, hpairs] using hc

/-- A `C₄`-free bipartite graph of minimum degree at least two whose
bipartition has a side of size at most three has at most six vertices.
This includes the empty graph and partial, non-covering bipartitions. -/
theorem card_le_six_of_C4_free_min_degree_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (cycleGraph 4).Free G)
    (hdeg : ∀ v, 2 ≤ (G.neighborSet v).ncard) : Fintype.card V ≤ 6 := by
  classical
  have aux (s t : Set V) (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 3) :
      Fintype.card V ≤ 6 := by
    have hc := Erdos713SmallSide.bipartiteWith_compl h
    have hright : sᶜ.ncard ≤ (s.ncard).choose 2 :=
      compl_card_le_choose_two_of_C4_free G hc hfree (fun y _ => hdeg y)
    have hchoose : (s.ncard).choose 2 ≤ 3 := by
      calc
        (s.ncard).choose 2 ≤ (3 : ℕ).choose 2 := Nat.choose_le_choose 2 hs
        _ = 3 := by decide
    have hsum : s.ncard + sᶜ.ncard = Fintype.card V := by
      simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl s
    omega
  rcases hsmall with hs | ht
  · exact aux s t h hs
  · exact aux t s h.symm ht

/-- The same result for a maximal 2-core, where the small bipartition side
is allowed to be small only *inside* the core. -/
theorem two_core_order_le_six_of_core_small_side {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    {s t : Set S} (h : (G.induce S).IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (cycleGraph 4).Free (G.induce S)) : S.ncard ≤ 6 := by
  classical
  have hdeg : ∀ v : S, 2 ≤ ((G.induce S).neighborSet v).ncard := by
    intro v
    have hv := hS.1 v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hv
  have hcard := card_le_six_of_C4_free_min_degree_two (G.induce S) h hsmall hfree hdeg
  simpa only [Set.fintypeCard_eq_ncard] using hcard

/-- In particular, a `C₄`-free core has at most six vertices whenever the
*original* finite graph has a bipartition side of size at most three. -/
theorem two_core_order_le_six_of_original_small_side {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (cycleGraph 4).Free (G.induce S)) : S.ncard ≤ 6 := by
  classical
  have aux (s t : Set V) (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 3) :
      S.ncard ≤ 6 := by
    let A : Set S := {v | (v : V) ∈ s}
    let e : A ↪ s := ⟨fun v => ⟨v.val, v.property⟩, by
      intro x y heq
      have hv : (x.val : V) = (y.val : V) := congrArg (fun z : s => (z : V)) heq
      exact Subtype.ext (Subtype.ext hv)⟩
    have hA : A.ncard ≤ 3 := by
      have hc := Fintype.card_le_of_embedding e
      have hc' : A.ncard ≤ s.ncard := by
        simpa only [Set.fintypeCard_eq_ncard] using hc
      exact hc'.trans hs
    have hc := Erdos713SmallSide.bipartiteWith_compl h
    have hAcomp : (G.induce S).IsBipartiteWith A Aᶜ := by
      refine ⟨disjoint_compl_right, ?_⟩
      intro x y hxy
      have hxy' : G.Adj (x : V) (y : V) := hxy
      simpa only [A, Set.mem_ofPred_eq, Set.mem_compl_iff] using hc.mem_of_adj hxy'
    exact two_core_order_le_six_of_core_small_side G S hS hAcomp (Or.inl hA) hfree
  rcases hsmall with hs | ht
  · exact aux s t h hs
  · exact aux t s h.symm ht

/-- The most direct form assumes that the original graph itself is
`C₄`-free; induced subgraphs inherit this freeness. -/
theorem two_core_order_le_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (cycleGraph 4).Free G) : S.ncard ≤ 6 := by
  have hfreeCore : (cycleGraph 4).Free (G.induce S) := by
    intro hc
    exact hfree (hc.trans (SimpleGraph.Embedding.induce (G := G) S).isContained)
  exact two_core_order_le_six_of_original_small_side G S hS h hsmall hfreeCore

end Erdos713ThreeSideStructure

/-! ## Axiom audit

These checks include transitive dependencies.  Only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` occur; in particular, no
admitted theorem or declaration from the specification is used.
-/

/-- info: 'Erdos713ThreeSideStructure.envelope_K33_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.envelope_K33_free

/-- info: 'Erdos713ThreeSideStructure.fullRight_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.fullRight_card_le_two

/-- info: 'Erdos713ThreeSideStructure.exists_envelope_side_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.exists_envelope_side_maps

/-- info: 'Erdos713ThreeSideStructure.contained_envelope_of_small_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.contained_envelope_of_small_side

/-- info: 'Erdos713ThreeSideStructure.contained_envelope_iff_K33_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.contained_envelope_iff_K33_free

/-- info: 'Erdos713ThreeSideStructure.contained_envelope_fin_iff_K33_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.contained_envelope_fin_iff_K33_free

/-- info: 'Erdos713ThreeSideStructure.contained_envelope_fin_of_small_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.contained_envelope_fin_of_small_side

/-- info: 'Erdos713ThreeSideStructure.compl_card_le_choose_two_of_C4_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.compl_card_le_choose_two_of_C4_free

/-- info: 'Erdos713ThreeSideStructure.card_le_six_of_C4_free_min_degree_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.card_le_six_of_C4_free_min_degree_two

/-- info: 'Erdos713ThreeSideStructure.two_core_order_le_six_of_core_small_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.two_core_order_le_six_of_core_small_side

/-- info: 'Erdos713ThreeSideStructure.two_core_order_le_six_of_original_small_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.two_core_order_le_six_of_original_small_side

/-- info: 'Erdos713ThreeSideStructure.two_core_order_le_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos713ThreeSideStructure.two_core_order_le_six
