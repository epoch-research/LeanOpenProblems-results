import FormalConjecturesUtil

/-! # Heavy vertices in the matching link of an edge

On each shore of the link of `xy`, call a vertex heavy when it has many common
neighbors with the center on the other shore. High codegree permits a system
of distinct partners avoiding all chosen heavy vertices and both centers.
We give bounds both for ordinary two-shore matchings and for books whose
pages are disjoint even when their vertices are viewed in the original graph.
-/

namespace Lac713

open Finset Function SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Heavy vertices on the `x` shore, counted by their codegree with `y`. -/
def heavyLinkSide (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (L : ℕ) : Finset V :=
  (G.neighborFinset x).filter fun z =>
    z ≠ y ∧ L ≤ ((G.neighborFinset y) ∩ (G.neighborFinset z)).card

/-- An indexed matching in the link of `xy`. The left and right shores are
regarded as different copies. Use `LinkBook.Strict` for underlying disjointness. -/
structure LinkBook (G : SimpleGraph V) (x y : V) (r : ℕ) where
  left : Fin r ↪ V
  right : Fin r ↪ V
  adj_left : ∀ i, G.Adj x (left i)
  adj_right : ∀ i, G.Adj y (right i)
  left_ne : ∀ i, left i ≠ y
  right_ne : ∀ i, right i ≠ x
  cross : ∀ i, G.Adj (left i) (right i)

/-- No underlying vertex is used on both shores. -/
def LinkBook.Strict {G : SimpleGraph V} {x y : V} {r : ℕ} (B : LinkBook G x y r) : Prop :=
  ∀ i j, B.left i ≠ B.right j

omit [Fintype V] in
private lemma heavyBook_distinctReps {ι : Type*} [Fintype ι]
    (A : ι → Finset V) (h : ∀ i, Fintype.card ι ≤ (A i).card) :
    ∃ f : ι → V, Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp
  intro I
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · exact I.card_le_univ.trans ((h i).trans (card_le_card (subset_biUnion_of_mem A hi)))

omit [Fintype V] [DecidableEq V] in
private lemma heavyBook_stitch {ι : Type*} (p : ι → Prop) [DecidablePred p] (v w : ι → V)
    (hv : ∀ i j, (p i ↔ p j) → v i = v j → i = j)
    (hw : Injective w) (hd : ∀ i j, w i ≠ v j) :
    Injective (fun i => if p i then v i else w i) := by
  intro i j hij
  by_cases h : p i <;> by_cases h' : p j <;> simp only [h, h', if_true, if_false] at hij
  · exact hv i j (iff_of_true h h') hij
  · exact (hd j i hij.symm).elim
  · exact (hd i j hij).elim
  · exact hw hij

private lemma heavyBook_build (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    {r L : ℕ} (p : Fin r → Prop) [DecidablePred p] (v : Fin r → V)
    (hL : 2 * r + 2 ≤ L)
    (hp : ∀ i, p i → v i ∈ heavyLinkSide G x y L)
    (hn : ∀ i, ¬ p i → v i ∈ heavyLinkSide G y x L)
    (hv : ∀ i j, (p i ↔ p j) → v i = v j → i = j) :
    ∃ B : LinkBook G x y r, Injective v → B.Strict := by
  classical
  let C (i : Fin r) : Finset V :=
    if p i then (G.neighborFinset y) ∩ (G.neighborFinset (v i))
    else (G.neighborFinset x) ∩ (G.neighborFinset (v i))
  let D : Finset V := insert x (insert y (univ.image v))
  have hD : D.card ≤ r + 2 := by
    have hh : (univ.image v).card ≤ r := by simpa using (card_image_le (f := v) (s := univ))
    have h₁ := card_insert_le y (univ.image v)
    have h₂ := card_insert_le x (insert y (univ.image v))
    dsimp [D]; omega
  have hC (i : Fin r) : L ≤ (C i).card := by
    by_cases h : p i
    · simpa only [C, if_pos h] using (mem_filter.mp (hp i h)).2.2
    · simpa only [C, if_neg h] using (mem_filter.mp (hn i h)).2.2
  obtain ⟨w, hw, hwC⟩ := heavyBook_distinctReps (fun i => C i \ D) (by
    intro i
    simp only [Fintype.card_fin]
    have hh := @card_le_card_sdiff_add_card V (C i) D _
    have hh' := hC i
    omega)
  have hwd (i j : Fin r) : w i ≠ v j := by
    intro heq
    apply (mem_sdiff.mp (hwC i)).2
    simp [D, heq]
  have hxc (i : Fin r) : w i ≠ x := by
    intro heq
    apply (mem_sdiff.mp (hwC i)).2
    simp [D, heq]
  have hyc (i : Fin r) : w i ≠ y := by
    intro heq
    apply (mem_sdiff.mp (hwC i)).2
    simp [D, heq]
  have hW (i : Fin r) : G.Adj (if p i then y else x) (w i) ∧ G.Adj (v i) (w i) := by
    have hc := (mem_sdiff.mp (hwC i)).1
    by_cases h : p i
    · simpa [C,h] using hc
    · simpa [C,h] using hc
  have ha₁ (i : Fin r) := (hW i).1
  have ha₂ (i : Fin r) := (hW i).2
  let a (i : Fin r) := if p i then v i else w i
  let b (i : Fin r) := if ¬ p i then v i else w i
  let P : LinkBook G x y r := {
    left := ⟨a, heavyBook_stitch p v w hv hw hwd⟩
    right := ⟨b, heavyBook_stitch (fun i => ¬p i) v w (fun i j hij => hv i j (not_iff_not.mp hij)) hw hwd⟩
    adj_left := by
      intro i
      by_cases h : p i
      · simpa [a,h] using (G.mem_neighborFinset x (v i)).mp (mem_filter.mp (hp i h)).1
      · simpa [a,h] using ha₁ i
    adj_right := by
      intro i
      by_cases h : p i
      · simpa [b,h] using ha₁ i
      · simpa [b,h] using (G.mem_neighborFinset y (v i)).mp (mem_filter.mp (hn i h)).1
    left_ne := by
      intro i
      by_cases h : p i
      · simpa [a,h] using (mem_filter.mp (hp i h)).2.1
      · simpa [a,h] using hyc i
    right_ne := by
      intro i
      by_cases h : p i
      · simpa [b,h] using hxc i
      · simpa [b,h] using (mem_filter.mp (hn i h)).2.1
    cross := by
      intro i
      by_cases h : p i
      · simpa [a,b,h] using ha₂ i
      · simpa [a,b,h] using (ha₂ i).symm }
  refine ⟨P, ?_⟩
  intro hinj i j hij
  change a i = b j at hij
  by_cases h : p i <;> by_cases h' : p j <;> simp only [a,b,h,h',if_true,if_false,not_true_eq_false,not_false_eq_true] at hij
  · exact hwd j i hij.symm
  · exact h' (hinj hij ▸ h)
  · exact h (hw hij ▸ h')
  · exact hwd i j hij

/-- No matching of size `b+1` in the two-shore link bounds the *sum* of
the two heavy counts. This version does not require triangle-freeness. -/
theorem heavyLinkSide_add_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} {b L : ℕ} (hL : 2 * (b + 1) + 2 ≤ L)
    (hbook : ¬ Nonempty (LinkBook G x y (b+1))) :
    (heavyLinkSide G x y L).card + (heavyLinkSide G y x L).card ≤ b := by
  classical
  let A := heavyLinkSide G x y L
  let B := heavyLinkSide G y x L
  by_contra! hc
  obtain ⟨f : Fin (b+1) ↪ (A ⊕ B)⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (b+1)) (β := A ⊕ B) (by simpa [A,B] using hc)
  let p (i : Fin (b+1)) : Prop := (f i).isLeft = true
  let v (i : Fin (b+1)) : V := Sum.elim (fun a : A => a.val) (fun b : B => b.val) (f i)
  obtain ⟨P, _⟩ := heavyBook_build G x y p v hL (by
    intro i hi
    cases hf : f i with
    | inl a => simpa [v,hf] using a.property
    | inr b => simp [p,hf] at hi) (by
    intro i hi
    cases hf : f i with
    | inl a => simp [p,hf] at hi
    | inr b => simpa [v,hf] using b.property) (by
    intro i j heq hv
    apply f.injective
    cases hi : f i with
    | inl a =>
      cases hj : f j with
      | inl a' => exact congrArg Sum.inl (Subtype.ext (by simpa [v,hi,hj] using hv))
      | inr b' => simp [p,hi,hj] at heq
    | inr b =>
      cases hj : f j with
      | inl a' => simp [p,hi,hj] at heq
      | inr b' => exact congrArg Sum.inr (Subtype.ext (by simpa [v,hi,hj] using hv)))
  exact hbook ⟨P⟩

/-- If matchings must be disjoint on the underlying vertices, one obtains
the bound on the union. In particular no overlap correction is needed when
the two shores are disjoint or the edge lies in no triangle. -/
theorem heavyLinkSide_union_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} {b L : ℕ} (hL : 2 * (b + 1) + 2 ≤ L)
    (hbook : ¬ ∃ B : LinkBook G x y (b+1), B.Strict) :
    (heavyLinkSide G x y L ∪ heavyLinkSide G y x L).card ≤ b := by
  classical
  let A := heavyLinkSide G x y L
  let B := heavyLinkSide G y x L
  by_contra! hc
  obtain ⟨f : Fin (b+1) ↪ ↥(A ∪ B)⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (b+1)) (β := ↥(A ∪ B)) (by
      rw [Fintype.card_fin, Fintype.card_coe]; exact Nat.succ_le_of_lt hc)
  let v (i : Fin (b+1)) : V := (f i).val
  have hv : Injective v := Subtype.val_injective.comp f.injective
  let p (i : Fin (b+1)) : Prop := v i ∈ A
  obtain ⟨P, hs⟩ := heavyBook_build G x y p v hL (fun _ hi => hi) (by
    intro i hi
    exact (mem_union.mp (f i).property).resolve_left hi) (fun _ _ _ hij => hv hij)
  exact hbook ⟨P,hs hv⟩

/-- The exact overlap correction in the underlying-disjoint variant. -/
theorem heavyLinkSide_add_le_add_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} {b L : ℕ} (hL : 2 * (b + 1) + 2 ≤ L)
    (hbook : ¬ ∃ B : LinkBook G x y (b+1), B.Strict) :
    (heavyLinkSide G x y L).card + (heavyLinkSide G y x L).card ≤
      b + (heavyLinkSide G x y L ∩ heavyLinkSide G y x L).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (heavyLinkSide_union_le G hL hbook) _

private def emptyLinkBook (G : SimpleGraph V) (x y : V) : LinkBook G x y 0 where
  left := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  right := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  adj_left i := Fin.elim0 i
  adj_right i := Fin.elim0 i
  left_ne i := Fin.elim0 i
  right_ne i := Fin.elim0 i
  cross i := Fin.elim0 i

omit [Fintype V] [DecidableEq V] in
private lemma enlargeStrictLinkBook {G : SimpleGraph V} {x y : V} {r : ℕ}
    (P : LinkBook G x y r) (hp : P.Strict) {u v : V} (hu : G.Adj x u) (hu' : u ≠ y)
    (hv : G.Adj y v) (hv' : v ≠ x) (he : G.Adj u v)
    (hα : ∀ i, P.left i ≠ u ∧ P.left i ≠ v) (hβ : ∀ i, P.right i ≠ u ∧ P.right i ≠ v) :
    ∃ Q : LinkBook G x y (r+1), Q.Strict := by
  let Q : LinkBook G x y (r+1) := {
    left := ⟨Fin.cons u P.left, Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => (hα i).1 hi, P.left.injective⟩⟩
    right := ⟨Fin.cons v P.right, Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => (hβ i).2 hi, P.right.injective⟩⟩
    adj_left := Fin.cases hu P.adj_left
    adj_right := Fin.cases hv P.adj_right
    left_ne := Fin.cases hu' P.left_ne
    right_ne := Fin.cases hv' P.right_ne
    cross := Fin.cases he P.cross }
  refine ⟨Q, ?_⟩
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun m => ?_) j
  · exact he.ne
  · exact ((hβ _).1).symm
  · exact (hα _).2
  · exact hp _ _

/-- Endpoints of a maximal globally disjoint link matching cover the link.
The one set of at most `2*b` vertices suffices for both shores. -/
theorem strictLink_exists_cover (G : SimpleGraph V) {x y : V} {b : ℕ}
    (hbook : ¬ ∃ B : LinkBook G x y (b + 1), B.Strict) :
    ∃ C : Finset V, C.card ≤ 2 * b ∧
      ∀ u v : V, G.Adj x u → u ≠ y → G.Adj y v → v ≠ x → G.Adj u v → u ∈ C ∨ v ∈ C := by
  classical
  by_contra! hbad
  have build (r : ℕ) (hr : r ≤ b+1) : ∃ B : LinkBook G x y r, B.Strict := by
    induction r with
    | zero => exact ⟨emptyLinkBook G x y, fun i => Fin.elim0 i⟩
    | succ r ih =>
      obtain ⟨P, hP⟩ := ih (by omega)
      let C := univ.image P.left ∪ univ.image P.right
      have hc : C.card ≤ 2 * b := by
        have h₁ : (univ.image P.left).card ≤ r := by simpa using (card_image_le (f := P.left) (s := univ))
        have h₂ : (univ.image P.right).card ≤ r := by simpa using (card_image_le (f := P.right) (s := univ))
        have h₃ := card_union_le (univ.image P.left) (univ.image P.right)
        dsimp [C]; omega
      obtain ⟨u,v,hu,hy,hv,hx,he,hnu,hnv⟩ := hbad C hc
      apply enlargeStrictLinkBook P hP hu hy hv hx he
      · intro i
        have hi : P.left i ∈ C := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
        exact ⟨fun h => hnu (h ▸ hi), fun h => hnv (h ▸ hi)⟩
      · intro i
        have hi : P.right i ∈ C := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
        exact ⟨fun h => hnu (h ▸ hi), fun h => hnv (h ▸ hi)⟩
  exact hbook (build _ le_rfl)

/-- Neighbors joined by heavy edges (the edges that will be removed). -/
def heavyEdgeNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (L : ℕ) : Finset V :=
  (G.neighborFinset x).filter fun y => L ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card

/-- Double counting heavy-edge incidences. This charges only `b/L` times the
sum of the degrees, even for books requiring *underlying*-disjoint pages. -/
theorem heavyEdgeNbrs_mass_le (G : SimpleGraph V) [DecidableRel G.Adj] {b L : ℕ}
    (hL : 2 * (b+1) + 2 ≤ L)
    (hbook : ∀ x y : V, G.Adj x y → ¬ ∃ B : LinkBook G x y (b+1), B.Strict) :
    L * (∑ y : V, (heavyEdgeNbrs G y L).card) ≤ b * ∑ y : V, G.degree y := by
  classical
  simp only [mul_sum]
  apply sum_le_sum
  intro y _
  let E := heavyEdgeNbrs G y L
  have hcn (z : V) : ((G.neighborFinset y) ∩ (G.neighborFinset z)).card =
      ∑ x ∈ G.neighborFinset y, (if G.Adj x z then 1 else 0 : ℕ) := by
    rw [sum_boole]
    congr 1
    ext x
    simp [G.adj_comm z x]
  calc
    L * E.card = ∑ _ ∈ E, L := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ E, ((G.neighborFinset y) ∩ (G.neighborFinset z)).card :=
      sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ = ∑ x ∈ G.neighborFinset y, (E.filter fun z => G.Adj x z).card := by
      simp_rw [hcn]; rw [sum_comm]; simp_rw [sum_boole]; simp
    _ ≤ ∑ x ∈ G.neighborFinset y, (heavyLinkSide G x y L).card := by
      apply sum_le_sum
      intro x hx
      apply card_le_card
      intro z hz
      obtain ⟨hzE,hxz⟩ := mem_filter.mp hz
      obtain ⟨hyz,hheavy⟩ := mem_filter.mp hzE
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxz,
        ((G.mem_neighborFinset _ _).mp hyz).ne.symm, hheavy⟩
    _ ≤ ∑ _ ∈ G.neighborFinset y, b := by
      apply sum_le_sum
      intro x hx
      exact (card_le_card (subset_union_left (s₂ := heavyLinkSide G y x L))).trans
        (heavyLinkSide_union_le G hL (hbook _ _ ((G.mem_neighborFinset _ _).mp hx).symm))
    _ = b * G.degree y := by simp [Nat.mul_comm]

/-- Keep exactly the old adjacencies of codegree less than `L`. -/
def trimHeavyEdges (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card < L
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [inter_comm (G.neighborFinset y)] using h.2⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) : DecidableRel (trimHeavyEdges G L).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem trimHeavyEdges_le (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    trimHeavyEdges G L ≤ G := fun _ _ h => h.1

/-- Exact per-vertex loss on removal of heavy edges. -/
theorem degree_trimHeavyEdges_add (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (y : V) :
    (trimHeavyEdges G L).degree y + (heavyEdgeNbrs G y L).card = G.degree y := by
  classical
  have hh : (trimHeavyEdges G L).neighborFinset y =
      (G.neighborFinset y).filter (fun z => ¬L ≤ ((G.neighborFinset y) ∩ (G.neighborFinset z)).card) := by
    ext z; simp only [mem_neighborFinset, mem_filter, not_le]; rfl
  rw [← (trimHeavyEdges G L).card_neighborFinset_eq_degree, hh, heavyEdgeNbrs,
      Nat.add_comm, card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]

private def LinkBook.lift {G J : SimpleGraph V} (h : J ≤ G) {x y : V} {r : ℕ}
    (P : LinkBook J x y r) : LinkBook G x y r where
  left := P.left
  right := P.right
  adj_left i := h (P.adj_left i)
  adj_right i := h (P.adj_right i)
  left_ne := P.left_ne
  right_ne := P.right_ne
  cross i := h (P.cross i)

/-- If `J` is a subgraph of the trimmed graph, heavy adjacency is impossible
also using the *new* (recomputed) codegree. -/
theorem trimmed_subgraph_adj_lt (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    {L : ℕ} (hJG : J ≤ trimHeavyEdges G L) {x y : V} (hx : J.Adj x y) :
    ((J.neighborFinset x) ∩ (J.neighborFinset y)).card < L := by
  have hm : J ≤ G := hJG.trans (trimHeavyEdges_le G L)
  apply lt_of_le_of_lt _ (hJG hx).2
  apply card_le_card
  intro z hz
  simp only [mem_inter, mem_neighborFinset] at hz ⊢
  exact ⟨hm hz.1, hm hz.2⟩

/-- After deleting heavy adjacencies there is no cross-shore heavy-vertex
overlap. Hence globally disjoint books suffice for the full sum bound. -/
theorem trimmed_heavyLinkSide_add_le (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    {b L : ℕ} (hL : 2 * (b+1) + 2 ≤ L) (hJG : J ≤ trimHeavyEdges G L)
    {x y : V} (hbook : ¬ ∃ B : LinkBook G x y (b + 1), B.Strict) :
    (heavyLinkSide J x y L).card + (heavyLinkSide J y x L).card ≤ b := by
  classical
  have hm : J ≤ G := hJG.trans (trimHeavyEdges_le G L)
  have hj : ¬ ∃ B : LinkBook J x y (b + 1), B.Strict := by
    rintro ⟨B,hs⟩; exact hbook ⟨B.lift hm,hs⟩
  have hd : Disjoint (heavyLinkSide J x y L) (heavyLinkSide J y x L) := by
    apply Finset.disjoint_left.mpr
    intro z hzx hzy
    exact (trimmed_subgraph_adj_lt G J hJG ((J.mem_neighborFinset _ _).mp (mem_filter.mp hzx).1)).not_ge
      (mem_filter.mp hzy).2.2
  simpa [Finset.disjoint_iff_inter_eq_empty.mp hd] using heavyLinkSide_add_le_add_inter J hL hj

end Lac713
