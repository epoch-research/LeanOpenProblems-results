import Submission.FanBare713
import Submission.FanDeepExtend713

/-!
# The deep square-book tail in an arbitrary fan-and-book-free graph

Delete exactly the spines of `T`-page books. The remaining spanning graph is
book-free. For `T = N+t+2` and `N ≥ |WV k m t|`, the deletion costs at most
`(√m/2 + 8000)n√n + O_{m,N}(n)` edges in a `W k m t`-free host. The bare
copy, its affluent corners, and the support-degree condition all refer to
one pruned deep graph; the book pages are only required in the original host.
-/

namespace Erdos713.FanDeepTail

open Finset SimpleGraph Erdos713.FanGuest Erdos713.Wire
open scoped Classical

universe u
variable {V : Type u} {k m t N T : ℕ}

/-- The spanning graph of all ordered spines (the spine relation is symmetric). -/
def deepGraph (G : SimpleGraph V) (T : ℕ) : SimpleGraph V where
  Adj := FanBook.HasBook G T
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := fun _ h => h.adj.ne rfl

@[simp] theorem deepGraph_adj {G : SimpleGraph V} {x y : V} :
    (deepGraph G T).Adj x y ↔ FanBook.HasBook G T x y := Iff.rfl

theorem deepGraph_le (G : SimpleGraph V) (T : ℕ) : deepGraph G T ≤ G :=
  fun _ _ h => h.adj

/-- The canonical remainder, not just an unspecified book-free subgraph. -/
def deleteDeep (G : SimpleGraph V) (T : ℕ) : SimpleGraph V := G \ deepGraph G T

@[simp] theorem deleteDeep_adj {G : SimpleGraph V} {x y : V} :
    (deleteDeep G T).Adj x y ↔ G.Adj x y ∧ ¬ FanBook.HasBook G T x y := Iff.rfl

theorem deleteDeep_le (G : SimpleGraph V) (T : ℕ) : deleteDeep G T ≤ G :=
  fun _ _ h => h.1

theorem deleteDeep_free (G : SimpleGraph V) (T : ℕ) : (book (Fin T)).Free (deleteDeep G T) :=
  FanBook.free_iff_no_hasBook.mpr fun _ _ h => h.adj.2 (h.mono (deleteDeep_le G T))

variable [Fintype V]

private theorem card_partition {D H J : SimpleGraph V} (hJ : J = D \ H) (hHD : H ≤ D) :
    J.edgeFinset.card + H.edgeFinset.card = D.edgeFinset.card := by
  have he : J.edgeFinset = D.edgeFinset \ H.edgeFinset := by
    ext e
    simp only [mem_sdiff, mem_edgeFinset, hJ, edgeSet_sdiff, Set.mem_sdiff]
  rw [he, card_sdiff_add_card_eq_card (edgeFinset_mono hHD)]

/-- Exact edge accounting: the deleted spines have no multiplicity. -/
theorem deleteDeep_card_add (G : SimpleGraph V) (T : ℕ) :
    (deleteDeep G T).edgeFinset.card + (deepGraph G T).edgeFinset.card = G.edgeFinset.card :=
  card_partition rfl (deepGraph_le G T)

/- ## Pruning and a directed quarter-cut -/

/-- Isolate vertices of positive degree at most `N`, charging at most `N`
per removed support vertex. No positivity assumption on the host order. -/
theorem exists_pruned (D : SimpleGraph V) (N : ℕ) :
    ∃ H : SimpleGraph V, H ≤ D ∧ (∀ v ∈ H.support, N+1 ≤ H.degree v) ∧
      D.edgeFinset.card ≤ H.edgeFinset.card + N * Fintype.card D.support := by
  by_cases hg : ∀ v ∈ D.support, N+1 ≤ D.degree v
  · exact ⟨D, le_rfl, hg, Nat.le_add_right ..⟩
  push Not at hg
  obtain ⟨v,hv,hvdeg⟩ := hg
  let J := D.deleteIncidenceSet v
  have hs : Fintype.card J.support < Fintype.card D.support := by
    have h := D.card_support_deleteIncidenceSet hv
    have hp : 0 < Fintype.card D.support := Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
    dsimp only [J]; omega
  obtain ⟨H,hHJ,hdeg,hcost⟩ := exists_pruned J N
  refine ⟨H, hHJ.trans (D.deleteIncidenceSet_le v), hdeg, ?_⟩
  have he : J.edgeFinset.card + D.degree v = D.edgeFinset.card := by
    dsimp only [J]
    rw [D.card_edgeFinset_deleteIncidenceSet, Nat.sub_add_cancel (D.degree_le_card_edgeFinset v)]
  have hcost' : J.edgeFinset.card ≤ H.edgeFinset.card + N * Fintype.card J.support := by convert! hcost
  have hcharge := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hs)
  rw [Nat.mul_succ] at hcharge
  omega
termination_by Fintype.card D.support
decreasing_by convert! hs

private lemma four_cuts_per_pair {x y : V} (h : x ≠ y) :
    4 * (univ.filter fun S : Finset V => x ∈ S ∧ y ∉ S).card = Fintype.card (Finset V) := by
  have he : (univ.filter fun S : Finset V => x ∈ S ∧ y ∉ S) = Icc {x} (univ.erase y) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_Icc, singleton_subset_iff]
    have : S ⊆ univ.erase y ↔ y ∉ S := by
      constructor
      · intro hs hy; exact notMem_erase _ _ (hs hy)
      · intro hy z hz; exact mem_erase.mpr ⟨fun hz' => hy (hz' ▸ hz), mem_univ _⟩
    rw [this]
  have hxy : {x} ⊆ (univ : Finset V).erase y := by simp [h]
  rw [he, card_Icc_finset hxy, Fintype.card_finset, card_singleton]
  have hpos : 0 < ((univ : Finset V).erase y).card := card_pos.mpr ⟨x, by simp [h]⟩
  have hcard := card_erase_add_one (mem_univ y)
  rw [card_univ] at hcard
  have hn : Fintype.card V = ((univ : Finset V).erase y).card - 1 + 2 := by omega
  rw [hn, pow_add]; ring

/-- A loopless directed relation admits a cut retaining at least one quarter
of its ordered pairs in the specified direction. -/
theorem exists_quarter_cut (E : Finset (V × V)) (hirr : ∀ p ∈ E, p.1 ≠ p.2) :
    ∃ S : Finset V, E.card ≤ 4 * (E.filter fun p => p.1 ∈ S ∧ p.2 ∉ S).card := by
  let c (S : Finset V) := (E.filter fun p => p.1 ∈ S ∧ p.2 ∉ S).card
  have he : 4 * ∑ S : Finset V, c S = E.card * Fintype.card (Finset V) := calc
    _ = 4 * ∑ p ∈ E, (univ.filter fun S : Finset V => p.1 ∈ S ∧ p.2 ∉ S).card := by
      simp only [c, card_filter]; rw [sum_comm]
    _ = ∑ _p ∈ E, Fintype.card (Finset V) := by
      rw [mul_sum]; exact sum_congr rfl fun p hp => four_cuts_per_pair (hirr p hp)
    _ = _ := by simp
  obtain ⟨S, -, hS⟩ := univ.exists_max_image c univ_nonempty
  refine ⟨S, (Nat.mul_le_mul_right_iff (k := Fintype.card (Finset V)) Fintype.card_pos).mp ?_⟩
  change E.card * _ ≤ 4 * c S * _
  rw [← he]
  have hc : ∑ s : Finset V, c s ≤ Fintype.card (Finset V) * c S := by
    simpa using sum_le_sum (s := univ) (fun s hs => hS s hs)
  calc
    _ ≤ 4 * (Fintype.card (Finset V) * c S) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- If `A` meets every edge, a cut with its left part contained in `A`
retains at least a quarter of the ordinary (unordered) edges. -/
theorem exists_marked_cut (D : SimpleGraph V) (A : Set V)
    (hA : ∀ {x y}, D.Adj x y → x ∈ A ∨ y ∈ A) :
    ∃ L R : Set V, L ⊆ A ∧ Disjoint L R ∧
      D.edgeFinset.card ≤ 4 * (D.between L R).edgeFinset.card := by
  let E := univ.filter (fun p : V × V => D.Adj p.1 p.2 ∧ p.1 ∈ A)
  have memE (p : V × V) : p ∈ E ↔ D.Adj p.1 p.2 ∧ p.1 ∈ A := by simp [E]
  let f (p : V × V) : Sym2 V := s(p.1, p.2)
  have cover : D.edgeFinset ⊆ E.image f := by
    intro e
    induction e using Sym2.inductionOn with | hf x y
    intro h
    have hxy := D.mem_edgeSet.mp (mem_edgeFinset.mp h)
    rcases hA hxy with hx | hy
    · exact mem_image.mpr ⟨(x,y), (memE _).mpr ⟨hxy,hx⟩, rfl⟩
    · exact mem_image.mpr ⟨(y,x), (memE _).mpr ⟨hxy.symm,hy⟩, Sym2.eq_swap⟩
  obtain ⟨S,hS⟩ := exists_quarter_cut E fun p hp => ((memE p).mp hp).1.ne
  let L := A ∩ (S : Set V)
  let R := (S : Set V)ᶜ
  have hdis : Disjoint L R := Set.disjoint_left.mpr fun _ hx hy => hy hx.2
  refine ⟨L,R,Set.inter_subset_left,hdis,(card_le_card cover).trans (card_image_le.trans ?_)⟩
  apply hS.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hp,hx,hy⟩ := mem_filter.mp hp
    obtain ⟨hxy,ha⟩ := (memE _).mp hp
    simp only [Finset.mem_coe, mem_edgeFinset, f, mem_edgeSet]
    exact ⟨hxy, Or.inl ⟨⟨ha,hx⟩,hy⟩⟩
  · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact ((mem_filter.mp hq).2.2 (mem_filter.mp hp).2.1).elim

/-- In a pruned deep graph, the edges with *at least one* affluent endpoint
have an absolute bound. Affluence is measured in `D`, not in the cut. -/
theorem affluentEdges_card_le {D G : SimpleGraph V} (hfree : (W k m t).Free G)
    (hN : Fintype.card (WV k m t) ≤ N) (hD : D ≤ deepGraph G (N+t+2))
    (hdeg : ∀ v ∈ D.support, N+1 ≤ D.degree v) :
    ((D \ FanPoor.poorGraph D m N).edgeFinset.card : ℝ) ≤
      8000 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  let P := FanPoor.poorGraph D m N
  let H := D \ P
  let A := {v | FanPoor.FanAffluent D v m N}
  have hA {x y : V} (hxy : H.Adj x y) : x ∈ A ∨ y ∈ A := by
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (by_contra fun hy => hxy.2 ⟨hxy.1,hx,hy⟩)
  obtain ⟨L,R,hLA,hdis,hS⟩ := exists_marked_cut H A hA
  let K := H.between L R
  have hKD : K ≤ D := between_le.trans (show H ≤ D from sdiff_le)
  have hK : (K.edgeFinset.card : ℝ) ≤ 2000 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
    apply le_of_not_gt
    intro hdense
    obtain ⟨c,hleft,-⟩ := FanBare.oriented_bare_copy K (between_isBipartiteWith hdis) hdense
    exact hfree (FanDeepExtend.extend (hD.trans (deepGraph_le G _)) hN hdeg (fun h => hD h)
      ((Copy.ofLE K D hKD).comp c) (fun side => hLA (hleft (.inl (corner side)))))
  have hquarter : ((D \ FanPoor.poorGraph D m N).edgeFinset.card : ℝ) ≤ 4 * K.edgeFinset.card := by
    have hnat : (D \ FanPoor.poorGraph D m N).edgeFinset.card ≤ 4 * K.edgeFinset.card := by convert! hS
    exact_mod_cast hnat
  linarith only [hquarter, hK]

/- ## The canonical deletion and its uniform estimates -/

/-- The entire blocker-size dependence is in this coefficient of the *linear* term. -/
def linearCost (m N : ℕ) : ℕ := N + (N + 1 + N * (N + m + 1)^2)

/-- **Deep-tail bound.** This holds at every order, for every allowed `N`,
with no regularity or bipartiteness hypothesis on the host. -/
theorem deepGraph_card_le (G : SimpleGraph V) (hfree : (W k m t).Free G)
    (hN : Fintype.card (WV k m t) ≤ N) :
    ((deepGraph G (N+t+2)).edgeFinset.card : ℝ) ≤
      (Real.sqrt m / 2 + 8000) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) +
        (linearCost m N : ℝ) * Fintype.card V := by
  obtain ⟨D,hD,hdeg,hprune⟩ := exists_pruned (deepGraph G (N+t+2)) N
  have horder : Fintype.card (deepGraph G (N+t+2)).support ≤ Fintype.card V := Fintype.card_subtype_le _
  have hprune' : ((deepGraph G (N+t+2)).edgeFinset.card : ℝ) ≤
      D.edgeFinset.card + (N : ℝ) * Fintype.card V := by
    exact_mod_cast hprune.trans (Nat.add_le_add_left (Nat.mul_le_mul_left N horder) _)
  have hP : FanPoor.poorGraph D m N ≤ D := fun _ _ h => h.1
  have hsplit : ((D \ FanPoor.poorGraph D m N).edgeFinset.card : ℝ) +
      (FanPoor.poorGraph D m N).edgeFinset.card = D.edgeFinset.card := by
    have hnat : (D \ FanPoor.poorGraph D m N).edgeFinset.card +
        (FanPoor.poorGraph D m N).edgeFinset.card = D.edgeFinset.card := by
      convert! card_partition (J := D \ FanPoor.poorGraph D m N) rfl hP
    exact_mod_cast hnat
  have haff := affluentEdges_card_le hfree hN hD hdeg
  have hpoor := FanPoor.poorGraph_card_le D m N
  rw [linearCost, Nat.cast_add]
  linarith only [hprune',hsplit,haff,hpoor]

/-- All-order edge bound for the *specified* book-free remainder. -/
theorem deleteDeep_card_le (G : SimpleGraph V) (hfree : (W k m t).Free G)
    (hN : Fintype.card (WV k m t) ≤ N) :
    (G.edgeFinset.card : ℝ) ≤ ((deleteDeep G (N+t+2)).edgeFinset.card : ℝ) +
      (Real.sqrt m / 2 + 8000) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) +
        (linearCost m N : ℝ) * Fintype.card V := by
  have h := deepGraph_card_le G hfree hN
  have he : ((deleteDeep G (N+t+2)).edgeFinset.card : ℝ) + (deepGraph G (N+t+2)).edgeFinset.card =
      G.edgeFinset.card := by exact_mod_cast deleteDeep_card_add G (N+t+2)
  linarith only [h,he]

/-- At the explicit order threshold `linearCost m N ^ 2` the whole linear
remainder is absorbed by a single additional `n√n`. -/
theorem deleteDeep_card_le_of_large (G : SimpleGraph V) (hfree : (W k m t).Free G)
    (hN : Fintype.card (WV k m t) ≤ N) (hn : linearCost m N ^ 2 ≤ Fintype.card V) :
    (G.edgeFinset.card : ℝ) ≤ ((deleteDeep G (N+t+2)).edgeFinset.card : ℝ) +
      (Real.sqrt m / 2 + 8001) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  have hc : (linearCost m N : ℝ)^2 ≤ Fintype.card V := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hc) (Nat.cast_nonneg (Fintype.card V))
  linarith only [deleteDeep_card_le G hfree hN, h]

/-- Choose the book depth and the linear constant *before* the host type and graph. -/
theorem exists_bookFree_le (k m t : ℕ) :
    ∃ T : ℕ, ∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (W k m t).Free G → ∃ J : SimpleGraph V, J ≤ G ∧ (book (Fin T)).Free J ∧
        (G.edgeFinset.card : ℝ) ≤ (J.edgeFinset.card : ℝ) +
          (Real.sqrt m / 2 + 8000) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) +
            C * Fintype.card V := by
  let N := Fintype.card (WV k m t)
  refine ⟨N+t+2, linearCost m N, ?_⟩
  intro V _ G hfree
  exact ⟨deleteDeep G _, deleteDeep_le G _, deleteDeep_free G _, deleteDeep_card_le G hfree le_rfl⟩

/-- Large-order form, with an absolute additive constant independent of all
three guest parameters. Neither `T` nor `n₀` depends on the host. -/
theorem exists_bookFree_le_eventually (k m t : ℕ) :
    ∃ T n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (W k m t).Free G → n₀ ≤ Fintype.card V →
        ∃ J : SimpleGraph V, J ≤ G ∧ (book (Fin T)).Free J ∧
          (G.edgeFinset.card : ℝ) ≤ (J.edgeFinset.card : ℝ) +
            (Real.sqrt m / 2 + 8001) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  let N := Fintype.card (WV k m t)
  refine ⟨N+t+2, linearCost m N ^ 2, ?_⟩
  intro V _ G hfree hn
  exact ⟨deleteDeep G _, deleteDeep_le G _, deleteDeep_free G _, deleteDeep_card_le_of_large G hfree le_rfl hn⟩

end Erdos713.FanDeepTail
