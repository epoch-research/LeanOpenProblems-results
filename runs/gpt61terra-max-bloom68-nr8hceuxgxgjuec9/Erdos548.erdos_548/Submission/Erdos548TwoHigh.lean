import Submission.Erdos548BipartiteGeneral
import Submission.Erdos548Independent
import Mathlib.Combinatorics.Hall.Finite

/-!
An attempted formalization of a two-high-crossing-vertices embedding
criterion.  This file is independent of the specification.
-/

open SimpleGraph Erdos548BipartiteGeneral Erdos548BipartiteGreedy
open scoped Classical

namespace Erdos548TwoHigh

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Distinct vertices of an acyclic graph have at most one common neighbor. -/
theorem acyclic_unique_common (T : SimpleGraph V) (hT : T.IsAcyclic)
    (p q y z : V) (hpq : p ≠ q) (hpy : T.Adj p y) (hqy : T.Adj q y)
    (hpz : T.Adj p z) (hqz : T.Adj q z) : y = z := by
  let pyq : T.Walk p q := .cons hpy (.cons hqy.symm .nil)
  let pzq : T.Walk p q := .cons hpz (.cons hqz.symm .nil)
  have hy : pyq.IsPath := by
    dsimp [pyq]
    simp [SimpleGraph.Walk.cons_isPath_iff, hpy.ne, hqy.ne', hpq]
  have hz : pzq.IsPath := by
    dsimp [pzq]
    simp [SimpleGraph.Walk.cons_isPath_iff, hpz.ne, hqz.ne', hpq]
  have heq := hT.path_unique ⟨pyq,hy⟩ ⟨pzq,hz⟩
  have hsnd := congrArg (fun P : T.Path p q => P.val.snd) heq
  simpa [pyq,pzq] using hsnd

/-- Hall's condition holds when at most one index has fewer than `r`
choices, that exceptional index has a choice, and there are at most `r`
indices in total. -/
theorem almost_large_choices_have_sdr (slots : V → Finset W) (r : ℕ)
    (hcard : Fintype.card V ≤ r) (special : V) (hspecial : (slots special).Nonempty)
    (hlarge : ∀ i : V, i ≠ special → r ≤ (slots i).card) :
    ∃ f : V → W, Function.Injective f ∧ ∀ i, f i ∈ slots i := by
  classical
  have hhall : ∀ S : Finset V, S.card ≤ (S.biUnion slots).card := by
    intro S
    by_cases h : ∃ i ∈ S, i ≠ special
    · obtain ⟨i,hi,hne⟩ := h
      have hslot := Finset.card_le_card (Finset.subset_biUnion_of_mem slots hi)
      exact (Finset.card_le_univ S).trans (hcard.trans ((hlarge i hne).trans hslot))
    · have hsub : S ⊆ {special} := by
        intro i hi
        have heq : i = special := by
          by_contra hn
          exact h ⟨i,hi,hn⟩
        simp [heq]
      have hcard1 : S.card ≤ 1 := by
        calc
          S.card ≤ ({special} : Finset V).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
      by_cases hSne : S.Nonempty
      · obtain ⟨i,hi⟩ := hSne
        have heq : i = special := by simpa using hsub hi
        subst i
        have hslot := Finset.card_le_card (Finset.subset_biUnion_of_mem slots hi)
        have hpos := Finset.card_pos.mpr hspecial
        omega
      · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        simp [he]
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hhall

#print axioms almost_large_choices_have_sdr

/-- An acyclic properly two-colored graph whose false class has size two
embeds if two prescribed vertices in the first host part have sufficiently
many neighbors in the second part and share one of them. -/
theorem two_vertex_color_class_embedding (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (hT : T.IsAcyclic)
    (c : V → Bool) (hcolor : ∀ x y, T.Adj x y → c x ≠ c y)
    (r : ℕ) (hfalse : (colorPart c false).card = 2)
    (htrue : 0 < (colorPart c true).card ∧ (colorPart c true).card ≤ r)
    (A B : Finset W) (hdis : Disjoint A B)
    (a b w : W) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hw : w ∈ B) (haw : G.Adj a w) (hbw : G.Adj b w)
    (hda : r ≤ (B.filter (G.Adj a)).card)
    (hdb : r ≤ (B.filter (G.Adj b)).card) : T.IsContained G := by
  classical
  let X : Finset V := colorPart c false
  let Y : Finset V := colorPart c true
  have hXcard : X.card = 2 := hfalse
  obtain ⟨p,q,hpq,hX⟩ := Finset.card_eq_two.mp hXcard
  have hpX : p ∈ X := by rw [hX]; simp
  have hqX : q ∈ X := by rw [hX]; simp
  have hpcol : c p = false := by simpa [X,colorPart] using hpX
  have hqcol : c q = false := by simpa [X,colorPart] using hqX
  have hYcard : Y.card ≤ r := htrue.2
  have hYne : Y.Nonempty := Finset.card_pos.mp htrue.1
  have hotherY (x : V) (hp : x ≠ p) (hq : x ≠ q) : x ∈ Y := by
    have hnotX : x ∉ X := by
      rw [hX]
      simp [hp,hq]
    have hc : c x ≠ false := by
      intro hh
      apply hnotX
      simp [X,colorPart,hh]
    have hc' : c x = true := by cases hx : c x <;> simp_all
    simp [Y,colorPart,hc']
  obtain ⟨special, hspecial_unique⟩ :
      ∃ z : ↥Y, ∀ y : ↥Y, y ≠ z → ¬ (T.Adj p y.val ∧ T.Adj q y.val) := by
    by_cases h : ∃ z : ↥Y, T.Adj p z.val ∧ T.Adj q z.val
    · obtain ⟨z,hpz,hqz⟩ := h
      refine ⟨z,?_⟩
      intro y hne hy
      have heq := acyclic_unique_common T hT p q y.val z.val hpq hy.1 hy.2 hpz hqz
      exact hne (Subtype.ext heq)
    · obtain ⟨y,hy⟩ := hYne
      refine ⟨⟨y,hy⟩,?_⟩
      intro z hz hboth
      exact h ⟨z,hboth⟩
  let slots : ↥Y → Finset W := fun y =>
    B.filter fun z => (T.Adj p y.val → G.Adj a z) ∧ (T.Adj q y.val → G.Adj b z)
  have hs : (slots special).Nonempty := by
    refine ⟨w,?_⟩
    simp [slots,hw,haw,hbw]
  have hbig : ∀ y : ↥Y, y ≠ special → r ≤ (slots y).card := by
    intro y hy
    have hn := hspecial_unique y hy
    by_cases hp : T.Adj p y.val
    · have hq : ¬ T.Adj q y.val := fun h => hn ⟨hp,h⟩
      have hsub : B.filter (G.Adj a) ⊆ slots y := by
        intro z hz
        obtain ⟨hzB,haz⟩ := Finset.mem_filter.mp hz
        apply Finset.mem_filter.mpr
        exact ⟨hzB,fun _ => haz,fun h => (hq h).elim⟩
      exact hda.trans (Finset.card_le_card hsub)
    · have hsub : B.filter (G.Adj b) ⊆ slots y := by
        intro z hz
        obtain ⟨hzB,hbz⟩ := Finset.mem_filter.mp hz
        apply Finset.mem_filter.mpr
        exact ⟨hzB,fun h => (hp h).elim,fun _ => hbz⟩
      exact hdb.trans (Finset.card_le_card hsub)
  have hcardY : Fintype.card ↥Y ≤ r := by simpa using hYcard
  obtain ⟨fY,hfYinj,hfYmem⟩ :=
    almost_large_choices_have_sdr slots r hcardY special hs hbig
  let F : V → W := fun x =>
    if hp : x = p then a else if hq : x = q then b else fY ⟨x,hotherY x hp hq⟩
  have hFp : F p = a := by simp [F]
  have hFq : F q = b := by simp [F,hpq.symm]
  have hFy (x : V) (hp : x ≠ p) (hq : x ≠ q) :
      F x = fY ⟨x,hotherY x hp hq⟩ := by simp [F,hp,hq]
  have hFB (x : V) (hp : x ≠ p) (hq : x ≠ q) : F x ∈ B := by
    rw [hFy x hp hq]
    exact (Finset.mem_filter.mp (hfYmem ⟨x,hotherY x hp hq⟩)).1
  have haB : a ∉ B := (Finset.disjoint_left.mp hdis) ha
  have hbB : b ∉ B := (Finset.disjoint_left.mp hdis) hb
  have hFinj : Function.Injective F := by
    intro x y heq
    by_cases hxp : x = p
    · subst x
      by_cases hyp : y = p
      · exact hyp.symm
      · by_cases hyq : y = q
        · subst y
          have he : a = b := by simpa [hFp,hFq] using heq
          exact (hab he).elim
        · have hyB := hFB y hyp hyq
          have he : a = F y := by simpa [hFp] using heq
          exact (haB (he ▸ hyB)).elim
    · by_cases hxq : x = q
      · subst x
        by_cases hyp : y = p
        · subst y
          have he : b = a := by simpa [hFp,hFq] using heq
          exact (hab he.symm).elim
        · by_cases hyq : y = q
          · exact hyq.symm
          · have hyB := hFB y hyp hyq
            have he : b = F y := by simpa [hFq] using heq
            exact (hbB (he ▸ hyB)).elim
      · by_cases hyp : y = p
        · subst y
          have hxB := hFB x hxp hxq
          have he : F x = a := by simpa [hFp] using heq
          exact (haB (he ▸ hxB)).elim
        · by_cases hyq : y = q
          · subst y
            have hxB := hFB x hxp hxq
            have he : F x = b := by simpa [hFq] using heq
            exact (hbB (he ▸ hxB)).elim
          · rw [hFy x hxp hxq, hFy y hyp hyq] at heq
            exact congrArg Subtype.val (hfYinj heq)
  have hsmallmap (x y : V) (hcx : c x = false) (hcy : c y = true)
      (hxy : T.Adj x y) : G.Adj (F x) (F y) := by
    have hxX : x ∈ X := by simp [X,colorPart,hcx]
    have hxpq : x = p ∨ x = q := by rw [hX] at hxX; simpa using hxX
    have hyp : y ≠ p := by intro he; rw [he,hpcol] at hcy; contradiction
    have hyq : y ≠ q := by intro he; rw [he,hqcol] at hcy; contradiction
    have hslot := Finset.mem_filter.mp (hfYmem ⟨y,hotherY y hyp hyq⟩)
    rcases hxpq with rfl | rfl
    · rw [hFp,hFy y hyp hyq]
      exact hslot.2.1 hxy
    · rw [hFq,hFy y hyp hyq]
      exact hslot.2.2 hxy
  refine ⟨⟨⟨F,?_⟩,hFinj⟩⟩
  intro x y hxy
  have hc := hcolor x y hxy
  cases hx : c x <;> cases hy : c y
  · simp_all
  · exact hsmallmap x y hx hy hxy
  · exact (hsmallmap y x hy hx hxy.symm).symm
  · simp_all

#print axioms two_vertex_color_class_embedding

/-- Greedy embedding when both target color classes fit the uniform
crossing-degree lower bound. -/
theorem colored_tree_of_uniform_crossing_degree (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (hT : T.IsTree)
    (c : V → Bool) (hcolor : ∀ x y, T.Adj x y → c x ≠ c y)
    (d : ℕ) (hfalse : (colorPart c false).card ≤ d)
    (htrue : (colorPart c true).card ≤ d)
    (A B : Finset W) (hdis : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : ∀ a ∈ A, d ≤ (B.filter (G.Adj a)).card)
    (hB : ∀ b ∈ B, d ≤ (A.filter (G.Adj b)).card) : T.IsContained G := by
  classical
  let parts : Bool → Finset W := fun b => if b then B else A
  have hparts : Disjoint (parts false) (parts true) := by simpa [parts] using hdis
  have hdeg : ∀ b x, x ∈ parts b →
      (colorPart c (!b)).card ≤ ((parts (!b)).filter (G.Adj x)).card := by
    intro b x hx
    cases b
    · have hxA : x ∈ A := by simpa [parts] using hx
      simpa [parts] using htrue.trans (hA x hxA)
    · have hxB : x ∈ B := by simpa [parts] using hx
      simpa [parts] using hfalse.trans (hB x hxB)
  have hnonempty : ∀ b, (parts b).Nonempty := by
    intro b
    cases b <;> simpa [parts] using (by first | exact hAne | exact hBne)
  obtain ⟨root⟩ := hT.connected.nonempty
  obtain ⟨image,himage⟩ := hnonempty (c root)
  obtain ⟨f,_,_⟩ := rooted_colored_tree_embedding (Fintype.card V) T G c parts
    rfl hT hcolor hparts hdeg root image himage
  exact ⟨f⟩

/-- If one target color class is a singleton, a sufficiently high-degree
host vertex contains the target tree. -/
theorem singleton_color_tree_of_high_degree (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (hT : T.IsTree)
    (c : V → Bool) (hcolor : ∀ x y, T.Adj x y → c x ≠ c y)
    (r : ℕ) (hfalse : (colorPart c false).card = 1)
    (htrue : (colorPart c true).card = r+1)
    (high : W) (hhigh : r+1 ≤ G.degree high) : T.IsContained G := by
  classical
  let B : Finset W := G.neighborFinset high
  have hdis : Disjoint ({high} : Finset W) B := by
    apply Finset.disjoint_singleton_left.mpr
    simpa [B] using G.notMem_neighborFinset_self high
  have hfilter : B.filter (G.Adj high) = B := by
    apply Finset.filter_true_of_mem
    intro x hx
    exact (G.mem_neighborFinset high x).mp hx
  have hcross : cross G {high} B = G.degree high := by
    simp [cross,hfilter,B,G.card_neighborFinset_eq_degree]
  apply weighted_cross_contains_colored_tree T G hT c hcolor {high} B hdis
  rw [hfalse,htrue,hcross]
  simp only [Finset.card_singleton, Nat.reduceSub, Nat.zero_mul, Nat.mul_one, Nat.add_zero]
  omega

/-- Choose the smaller color class to be false. -/
theorem tree_small_first_coloring (T : SimpleGraph V) [DecidableRel T.Adj]
    (r : ℕ) (hcard : Fintype.card V = r+2) (hT : T.IsTree) :
    ∃ c : V → Bool, (∀ x y, T.Adj x y → c x ≠ c y) ∧
      0 < (colorPart c false).card ∧ 0 < (colorPart c true).card ∧
      (colorPart c false).card ≤ (colorPart c true).card ∧
      (colorPart c false).card+(colorPart c true).card = r+2 := by
  classical
  obtain ⟨c,hc,hf,ht,hsum⟩ := tree_two_color_nonempty T (r+1) (by omega) (by omega) hT
  by_cases hsmall : (colorPart c false).card ≤ (colorPart c true).card
  · refine ⟨c,hc,hf,ht,hsmall,?_⟩
    omega
  · let c' : V → Bool := fun x => !(c x)
    have hc' : ∀ x y, T.Adj x y → c' x ≠ c' y := by
      intro x y hxy heq
      apply hc x y hxy
      have hh := congrArg Bool.not heq
      simpa [c'] using hh
    have hf' : (colorPart c' false).card = (colorPart c true).card := by
      dsimp [c']
      rw [colorPart_flip]
      rfl
    have ht' : (colorPart c' true).card = (colorPart c false).card := by
      dsimp [c']
      rw [colorPart_flip]
      rfl
    refine ⟨c',hc',?_,?_,?_,?_⟩
    · rw [hf']; exact ht
    · rw [ht']; exact hf
    · rw [hf',ht']; omega
    · rw [hf',ht']; omega

#print axioms tree_small_first_coloring
#print axioms singleton_color_tree_of_high_degree
#print axioms colored_tree_of_uniform_crossing_degree

/-- Every tree with `r+1` edges embeds if two host parts have crossing
minimum degree `r-1`, two vertices in one part have crossing degree at least
`r` and a common neighbor, and some host vertex has degree at least `r+1`.
No density assumption is needed for this criterion. -/
theorem two_high_crossing_contains_tree (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (r : ℕ)
    (hcard : Fintype.card V = r+2) (hT : T.IsTree)
    (A B : Finset W) (hdis : Disjoint A B)
    (hA : ∀ a ∈ A, r-1 ≤ (B.filter (G.Adj a)).card)
    (hB : ∀ b ∈ B, r-1 ≤ (A.filter (G.Adj b)).card)
    (a b w : W) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hw : w ∈ B) (haw : G.Adj a w) (hbw : G.Adj b w)
    (hda : r ≤ (B.filter (G.Adj a)).card)
    (hdb : r ≤ (B.filter (G.Adj b)).card)
    (high : W) (hhigh : r+1 ≤ G.degree high) : T.IsContained G := by
  classical
  obtain ⟨c,hc,hf,ht,horder,hsum⟩ := tree_small_first_coloring T r hcard hT
  by_cases h1 : (colorPart c false).card = 1
  · have ht' : (colorPart c true).card = r+1 := by omega
    exact singleton_color_tree_of_high_degree T G hT c hc r h1 ht' high hhigh
  · by_cases h2 : (colorPart c false).card = 2
    · have ht' : (colorPart c true).card ≤ r := by omega
      exact two_vertex_color_class_embedding T G hT.isAcyclic c hc r h2 ⟨ht,ht'⟩
        A B hdis a b w ha hb hab hw haw hbw hda hdb
    · have hf' : (colorPart c false).card ≤ r-1 := by omega
      have ht' : (colorPart c true).card ≤ r-1 := by omega
      exact colored_tree_of_uniform_crossing_degree T G hT c hc (r-1) hf' ht'
        A B hdis ⟨a,ha⟩ ⟨w,hw⟩ hA hB

/-- Strict average degree above `r` supplies a vertex of degree at least
`r+1`, uniformly in the vertex universe. -/
lemma high_degree_of_strict (G : SimpleGraph W) [DecidableRel G.Adj]
    (r : ℕ) (hdense : r*Fintype.card W < 2*G.edgeFinset.card) :
    ∃ high, r+1 ≤ G.degree high := by
  classical
  by_contra hn
  push Not at hn
  have hsum : (∑ x : W, G.degree x) ≤ r*Fintype.card W := by
    calc
      (∑ x : W, G.degree x) ≤ ∑ _x : W, r := by
        apply Finset.sum_le_sum
        intro x hx
        have hh := hn x
        omega
      _ = r*Fintype.card W := by simp [Nat.mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- At strict Erdős--Sós density, the two-high crossing condition alone
suffices for every tree of the indicated order. -/
theorem dense_two_high_crossing_contains_tree (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (r : ℕ)
    (hcard : Fintype.card V = r+2) (hT : T.IsTree)
    (hdense : r*Fintype.card W < 2*G.edgeFinset.card)
    (A B : Finset W) (hdis : Disjoint A B)
    (hA : ∀ a ∈ A, r-1 ≤ (B.filter (G.Adj a)).card)
    (hB : ∀ b ∈ B, r-1 ≤ (A.filter (G.Adj b)).card)
    (a b w : W) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hw : w ∈ B) (haw : G.Adj a w) (hbw : G.Adj b w)
    (hda : r ≤ (B.filter (G.Adj a)).card)
    (hdb : r ≤ (B.filter (G.Adj b)).card) : T.IsContained G := by
  obtain ⟨high,hhigh⟩ := high_degree_of_strict G r hdense
  exact two_high_crossing_contains_tree T G r hcard hT A B hdis hA hB
    a b w ha hb hab hw haw hbw hda hdb high hhigh

#print axioms dense_two_high_crossing_contains_tree
#print axioms two_high_crossing_contains_tree
#print axioms high_degree_of_strict

/-- Any witness for the two-high crossing criterion has at least `2r-1`
vertices.  In fact just one vertex of crossing degree at least `r` and one
opposite-side vertex of crossing degree at least `r-1` already force this. -/
theorem crossing_degree_order_lower_bound (G : SimpleGraph W) [DecidableRel G.Adj]
    (r : ℕ) (hr : 1 ≤ r) (A B : Finset W) (hdis : Disjoint A B)
    (a w : W) (ha : a ∈ A) (hw : w ∈ B)
    (hda : r ≤ (B.filter (G.Adj a)).card)
    (hdw : r-1 ≤ (A.filter (G.Adj w)).card) :
    2*r ≤ Fintype.card W+1 := by
  have hb : r ≤ B.card := hda.trans (Finset.card_filter_le _ _)
  have haa : r-1 ≤ A.card := hdw.trans (Finset.card_filter_le _ _)
  have hcard : A.card+B.card ≤ Fintype.card W := by
    have hh := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdis] at hh
    exact hh
  omega

#print axioms crossing_degree_order_lower_bound






#print axioms acyclic_unique_common

end Erdos548TwoHigh
