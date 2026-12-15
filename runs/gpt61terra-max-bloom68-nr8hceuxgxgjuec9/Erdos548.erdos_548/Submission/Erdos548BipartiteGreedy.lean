import Submission.Erdos548LeafExtension

/-!
A rooted, part-respecting greedy embedding lemma for trees.  The two target
color classes may have different sizes, and each host vertex needs enough
neighbors in the opposite host part to accommodate the corresponding target
color class.  This is a standard greedy invariant, formalized independently.
-/

open SimpleGraph Erdos548LeafExtension

namespace Erdos548BipartiteGreedy

universe u v

/-- Vertices of the chosen Boolean color. -/
def colorPart {V : Type*} [Fintype V] (c : V → Bool) (b : Bool) : Finset V :=
  Finset.univ.filter fun x => c x = b

/-- Deleting a vertex deletes it from each corresponding color class. -/
theorem colorPart_delete_card {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → Bool) (leaf : V) (b : Bool) :
    (colorPart (fun x : {v : V // v ≠ leaf} => c x.1) b).card =
      ((colorPart c b).erase leaf).card := by
  classical
  let emb : {v : V // v ≠ leaf} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (colorPart (fun x : {v : V // v ≠ leaf} => c x.1) b).map emb =
      (colorPart c b).erase leaf := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
      apply Finset.mem_erase.mpr
      exact ⟨y.2, by simpa [colorPart, emb] using hy⟩
    · intro h
      obtain ⟨hx, hc⟩ := Finset.mem_erase.mp h
      exact Finset.mem_map.mpr ⟨⟨x, hx⟩, by simpa [colorPart] using hc, rfl⟩
  have hc := congrArg Finset.card hmap
  simpa using hc

lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Any proper two-coloring of a finite tree can be embedded with an arbitrary
    prescribed root, preserving colors, as soon as every host vertex has at
    least as many neighbors in the opposite part as the size of that target
    color class.  The host itself need not be bipartite away from the two
    disjoint parts. -/
theorem rooted_colored_tree_embedding (n : ℕ) :
    ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W]
      (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
      (c : V → Bool) (parts : Bool → Finset W)
      (hcard : Fintype.card V = n) (hT : T.IsTree)
      (hcolor : ∀ x y, T.Adj x y → c x ≠ c y)
      (hdis : Disjoint (parts false) (parts true))
      (hdeg : ∀ b x, x ∈ parts b →
        (colorPart c (!b)).card ≤ ((parts (!b)).filter (G.Adj x)).card)
      (root : V) (image : W) (hroot : image ∈ parts (c root)),
      ∃ f : T.Copy G, f root = image ∧ ∀ x, f x ∈ parts (c x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V W instV instW instDV instDW T G instT instG c parts hcard hT hcolor hdis hdeg root image hroot
    classical
    have hnpos : 0 < n := by
      have hh : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
      omega
    by_cases hsingle : n ≤ 1
    · haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let f : T.Copy G := {
        toHom := ⟨fun _ => image, by
          intro x y hxy
          exact (hxy.ne (Subsingleton.elim x y)).elim⟩
        injective' := by intro x y h; exact Subsingleton.elim x y }
      refine ⟨f, rfl, ?_⟩
      intro x
      have hx : x = root := Subsingleton.elim _ _
      subst x
      exact hroot
    · haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l₁, l₂, hne, hdeg₁, hdeg₂⟩ := hT.exists_ne_and_degree_eq_one
      have hex : ∃ leaf : V, leaf ≠ root ∧ T.degree leaf = 1 := by
        by_cases hh : l₁ = root
        · exact ⟨l₂, by intro he; apply hne; exact hh.trans he.symm, hdeg₂⟩
        · exact ⟨l₁, hh, hdeg₁⟩
      obtain ⟨leaf, hleafroot, hleaf⟩ := hex
      obtain ⟨parent, hparent, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
      let V' := {x : V // x ≠ leaf}
      let T' : SimpleGraph V' := withoutVertex T leaf
      let c' : V' → Bool := fun x => c x.1
      let root' : V' := ⟨root, hleafroot.symm⟩
      let parent' : V' := ⟨parent, hparent.ne'⟩
      have hT' : T'.IsTree := by
        change (T.induce {leaf}ᶜ).IsTree
        exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hleaf,
          hT.isAcyclic.induce _⟩
      have hV' : Fintype.card V' + 1 = n := by
        dsimp [V']
        rw [Fintype.card_subtype_compl (fun x : V => x = leaf), Fintype.card_subtype_eq]
        omega
      have hcolor' : ∀ x y : V', T'.Adj x y → c' x ≠ c' y := by
        intro x y hxy
        exact hcolor x.1 y.1 hxy
      have hpart (b : Bool) : (colorPart c' b).card ≤ (colorPart c b).card := by
        rw [colorPart_delete_card]
        exact Finset.card_erase_le
      have hstrict : (colorPart c' (c leaf)).card < (colorPart c (c leaf)).card := by
        rw [colorPart_delete_card, Finset.card_erase_of_mem]
        · have hp : 0 < (colorPart c (c leaf)).card :=
            Finset.card_pos.mpr ⟨leaf, by simp [colorPart]⟩
          omega
        · simp [colorPart]
      have hdeg' : ∀ b x, x ∈ parts b →
          (colorPart c' (!b)).card ≤ ((parts (!b)).filter (G.Adj x)).card := by
        intro b x hx
        exact (hpart (!b)).trans (hdeg b x hx)
      obtain ⟨f, hfroot, hfparts⟩ :=
        ih (Fintype.card V') (by omega) T' G c' parts rfl hT' hcolor' hdis hdeg'
          root' image (by simpa [root', c'] using hroot)
      have hdis' (b : Bool) : Disjoint (parts b) (parts (!b)) := by
        cases b
        · simpa using hdis
        · simpa using hdis.symm
      have hcolor_of_image (x : V') (b : Bool) (hx : f x ∈ parts b) : c' x = b := by
        by_contra hn
        have hb : b = !(c' x) := bool_eq_not_of_ne hn
        rw [hb] at hx
        exact (Finset.disjoint_left.mp (hdis' (c' x))) (hfparts x) hx
      have hparentcolor : Bool.not (c parent) = c leaf := by
        have hh := hcolor leaf parent hparent
        exact (bool_eq_not_of_ne hh.symm).symm
      let N : Finset W := (parts (c leaf)).filter (G.Adj (f parent'))
      let used : Finset W := N.filter fun x => ∃ z : V', f z = x
      have hN : (colorPart c (c leaf)).card ≤ N.card := by
        have h := hdeg (c parent) (f parent') (by simpa [parent', c'] using hfparts parent')
        rw [hparentcolor] at h
        simpa only [N] using h
      have husedsub : used ⊆ (colorPart c' (c leaf)).image f := by
        intro x hx
        obtain ⟨hxN, z, hz⟩ := Finset.mem_filter.mp hx
        have hxpart : x ∈ parts (c leaf) := (Finset.mem_filter.mp hxN).1
        have hzpart : f z ∈ parts (c leaf) := by simpa [hz] using hxpart
        have hzcolor := hcolor_of_image z (c leaf) hzpart
        apply Finset.mem_image.mpr
        exact ⟨z, by simp [colorPart, hzcolor], hz⟩
      have hused : used.card ≤ (colorPart c' (c leaf)).card :=
        (Finset.card_le_card husedsub).trans Finset.card_image_le
      have hlt : used.card < N.card := by omega
      obtain ⟨u, huN, huUsed⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have huPart : u ∈ parts (c leaf) := (Finset.mem_filter.mp huN).1
      have huAdj : G.Adj (f parent') u := (Finset.mem_filter.mp huN).2
      have huFree : ∀ z : V', f z ≠ u := by
        intro z hz
        apply huUsed
        exact Finset.mem_filter.mpr ⟨huN, ⟨z, hz⟩⟩
      refine ⟨extendCopy T G leaf parent hparent hunique f u huAdj huFree, ?_, ?_⟩
      · simpa [root', hleafroot.symm] using hfroot
      · intro x
        by_cases hx : x = leaf
        · subst x
          simpa using huPart
        · simpa [hx, c'] using hfparts ⟨x, hx⟩

/-- Boolean color classes partition the target vertex set. -/
theorem colorPart_card_sum {V : Type*} [Fintype V] (c : V → Bool) :
    (colorPart c false).card + (colorPart c true).card = Fintype.card V := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun x => c x = false)
  simpa [colorPart] using h

/-- Flipping the Boolean colors swaps the two parts. -/
theorem colorPart_flip {V : Type*} [Fintype V] (c : V → Bool) (b : Bool) :
    colorPart (fun x => !(c x)) b = colorPart c (!b) := by
  classical
  ext x
  simp only [colorPart, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hx : c x <;> cases b <;> simp_all

/-- A j-edge tree has a two-coloring with the first color class at most d
    and the second at most D, whenever 1≤j≤min(D,2d). -/
theorem tree_has_balanced_coloring (j d D : ℕ) (hj : 1 ≤ j)
    (hsmall : j ≤ 2 * d) (hlarge : j ≤ D)
    (T : SimpleGraph (Fin (j + 1))) (hT : T.IsTree) :
    ∃ c : Fin (j + 1) → Bool,
      (∀ x y, T.Adj x y → c x ≠ c y) ∧
      (colorPart c false).card ≤ d ∧ (colorPart c true).card ≤ D := by
  classical
  obtain ⟨col⟩ := hT.isBipartite
  let c₀ : Fin (j + 1) → Bool := fun x => decide (col x = 0)
  have hc₀ : ∀ x y, T.Adj x y → c₀ x ≠ c₀ y := by
    intro x y hxy
    have hfin : ∀ x y : Fin 2, x ≠ y → decide (x = 0) ≠ decide (y = 0) := by decide
    exact hfin (col x) (col y) (col.valid hxy)
  have hedge : T.edgeFinset.card = j := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [hedge]; omega)
  have hxy : ∃ x y, T.Adj x y := by
    induction e using Sym2.ind with
    | _ x y => exact ⟨x, y, by simpa using he⟩
  obtain ⟨x, y, hxy⟩ := hxy
  have hne : c₀ x ≠ c₀ y := hc₀ x y hxy
  have hfalse : ∃ z, c₀ z = false := by
    cases hx : c₀ x <;> cases hy : c₀ y
    · simp_all
    · exact ⟨x, hx⟩
    · exact ⟨y, hy⟩
    · simp_all
  have htrue : ∃ z, c₀ z = true := by
    cases hx : c₀ x <;> cases hy : c₀ y
    · simp_all
    · exact ⟨y, hy⟩
    · exact ⟨x, hx⟩
    · simp_all
  have hp : 0 < (colorPart c₀ false).card := by
    obtain ⟨z, hz⟩ := hfalse
    exact Finset.card_pos.mpr ⟨z, by simp [colorPart, hz]⟩
  have hq : 0 < (colorPart c₀ true).card := by
    obtain ⟨z, hz⟩ := htrue
    exact Finset.card_pos.mpr ⟨z, by simp [colorPart, hz]⟩
  have hsum : (colorPart c₀ false).card + (colorPart c₀ true).card = j + 1 := by
    simpa using colorPart_card_sum c₀
  by_cases hpSmall : (colorPart c₀ false).card ≤ d
  · refine ⟨c₀, hc₀, hpSmall, ?_⟩
    omega
  · let c : Fin (j + 1) → Bool := fun z => !(c₀ z)
    have hc : ∀ x y, T.Adj x y → c x ≠ c y := by
      intro x y hxy heq
      apply hc₀ x y hxy
      have h := congrArg Bool.not heq
      simpa [c] using h
    refine ⟨c, hc, ?_, ?_⟩
    · dsimp [c]
      rw [colorPart_flip]
      change (colorPart c₀ true).card ≤ d
      omega
    · dsimp [c]
      rw [colorPart_flip]
      change (colorPart c₀ false).card ≤ D
      omega

/-- A bipartite host with sufficient degrees on its two sides contains every
    j-edge tree in the indicated size range. -/
theorem bipartite_degree_tree_contained {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W)
    (hdis : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (j d D : ℕ) (hj : 1 ≤ j) (hsmall : j ≤ 2 * d) (hlarge : j ≤ D)
    (hA : ∀ x ∈ A, D ≤ (B.filter (G.Adj x)).card)
    (hB : ∀ x ∈ B, d ≤ (A.filter (G.Adj x)).card)
    (T : SimpleGraph (Fin (j + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  obtain ⟨c, hc, hp, hq⟩ := tree_has_balanced_coloring j d D hj hsmall hlarge T hT
  let parts : Bool → Finset W := fun b => if b then B else A
  have hparts : Disjoint (parts false) (parts true) := by simpa [parts] using hdis
  have hdeg : ∀ b x, x ∈ parts b →
      (colorPart c (!b)).card ≤ ((parts (!b)).filter (G.Adj x)).card := by
    intro b x hx
    cases b
    · have hxA : x ∈ A := by simpa [parts] using hx
      simpa [parts] using hq.trans (hA x hxA)
    · have hxB : x ∈ B := by simpa [parts] using hx
      simpa [parts] using hp.trans (hB x hxB)
  let root : Fin (j + 1) := ⟨0, by omega⟩
  have hnonempty : ∀ b, (parts b).Nonempty := by
    intro b
    cases b
    · simpa [parts] using hAne
    · simpa [parts] using hBne
  obtain ⟨image, himage⟩ := hnonempty (c root)
  obtain ⟨f, _, _⟩ := rooted_colored_tree_embedding (j + 1) T G c parts
    (by simp) hT hc hparts hdeg root image himage
  exact ⟨f⟩


#print axioms colorPart_delete_card
#print axioms rooted_colored_tree_embedding
#print axioms tree_has_balanced_coloring
#print axioms bipartite_degree_tree_contained

end Erdos548BipartiteGreedy
