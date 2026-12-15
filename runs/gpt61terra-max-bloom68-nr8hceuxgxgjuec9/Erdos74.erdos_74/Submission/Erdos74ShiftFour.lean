import Submission.Erdos74AdjoinFour
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Lean.Util.CollectAxioms
import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Sym.NatCard

/-!
# Finite four-chromatic graphs with arbitrary zero startup

A vertex of `shift n k` is a strictly increasing `k`-tuple in `Fin n`;
two vertices are adjacent when they are overlapping consecutive windows of
one strictly increasing `(k+1)`-tuple, in either order.  Tracking a tuple
coordinate through a short closed walk bounds the odd girth.  A coloring of
the `(k+1)`-tuple graph induces a powerset coloring of the `k`-tuple graph;
iterating this observation supplies a finite non-three-colorable graph.  A
vertex-minimal non-three-colorable induced subgraph has chromatic number
exactly four.

For every `r`, the final theorem obtains a finite four-chromatic graph for
which *all* subgraphs on at most `r` vertices are bipartite.  The displayed
uniform deletion bound is explicit but astronomically large.  The graph is
chosen classically as a critical induced subgraph; the earlier Grötzsch and
odd-girth-seven modules provide small explicit examples.  This module uses no
conjectural statement from `Spec`.
-/

open SimpleGraph
namespace Research74ShiftFour

abbrev Seq (n k : ℕ) := {s : Fin k → Fin n // StrictMono s}

noncomputable instance (n k : ℕ) : Fintype (Seq n k) := Fintype.ofFinite _

def front {n k : ℕ} (z : Seq n (k+1)) : Seq n k :=
  ⟨fun i => z.1 i.castSucc, fun _ _ hij => z.2 (by simpa using hij)⟩

def suffix {n k : ℕ} (z : Seq n (k+1)) : Seq n k :=
  ⟨fun i => z.1 i.succ, fun _ _ hij => z.2 (by simpa using hij)⟩

def forward {n k : ℕ} (a b : Seq n k) : Prop :=
  ∃ z : Seq n (k+1), front z = a ∧ suffix z = b

def shift (n k : ℕ) : SimpleGraph (Seq n k) := SimpleGraph.fromRel forward

lemma forward_coord {n k : ℕ} {a b : Seq n k} (hab : forward a b)
    (i : ℕ) (hi : i + 1 < k) :
    a.1 ⟨i+1, hi⟩ = b.1 ⟨i, by omega⟩ := by
  obtain ⟨z, rfl, rfl⟩ := hab
  rfl

lemma walk_tracks {n k : ℕ} {a b : Seq n k} (w : (shift n k).Walk a b)
    (i : Fin k) (hlo : w.length ≤ i.val) (hhi : i.val + w.length < k) :
    ∃ j : Fin k, b.1 j = a.1 i ∧ (j.val + w.length) % 2 = i.val % 2 := by
  induction w generalizing i with
  | nil =>
    exact ⟨i, rfl, by simp⟩
  | @cons a b c hab w ih =>
    have hlo' : w.length + 1 ≤ i.val := by simpa using hlo
    have hhi' : i.val + (w.length + 1) < k := by simpa using hhi
    change a ≠ b ∧ (forward a b ∨ forward b a) at hab
    rcases hab.2 with hfor | hback
    · let i' : Fin k := ⟨i.val - 1, by omega⟩
      have hlo'' : w.length ≤ i'.val := by dsimp [i']; omega
      have hhi'' : i'.val + w.length < k := by dsimp [i']; omega
      obtain ⟨j, hj, hjpar⟩ := ih i' hlo'' hhi''
      have hstep : a.1 i = b.1 i' := by
        have hh := forward_coord hfor (i.val - 1) (by omega)
        have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i := by
          apply Fin.ext
          simp only
          omega
        rw [heq] at hh
        exact hh
      refine ⟨j, hj.trans hstep.symm, ?_⟩
      change (j.val + (w.length + 1)) % 2 = i.val % 2
      dsimp [i'] at hjpar
      omega
    · let i' : Fin k := ⟨i.val + 1, by omega⟩
      have hlo'' : w.length ≤ i'.val := by dsimp [i']; omega
      have hhi'' : i'.val + w.length < k := by dsimp [i']; omega
      obtain ⟨j, hj, hjpar⟩ := ih i' hlo'' hhi''
      have hstep : a.1 i = b.1 i' := by
        have hh := forward_coord hback i.val (by omega)
        simpa [i'] using hh.symm
      refine ⟨j, hj.trans hstep.symm, ?_⟩
      change (j.val + (w.length + 1)) % 2 = i.val % 2
      dsimp [i'] at hjpar
      omega

theorem odd_walk_long {n k : ℕ} (a : Seq n k) (w : (shift n k).Walk a a)
    (ho : Odd w.length) : k ≤ 2 * w.length := by
  by_contra hshort
  have hbound : 2 * w.length < k := by omega
  let i : Fin k := ⟨w.length, by omega⟩
  obtain ⟨j, hj, hp⟩ := walk_tracks w i (by simp [i]) (by dsimp [i]; omega)
  have hji : j = i := a.2.injective hj
  subst j
  dsimp [i] at hp
  obtain ⟨t, ht⟩ := ho
  omega

theorem finite_bipartite_of_short_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : ∀ v : V, ∀ w : G.Walk v v, w.length < 2 * Fintype.card V → Even w.length) :
    G.IsBipartite := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro c
  obtain ⟨x, hx⟩ := c.nonempty_supp
  let root : c.supp := ⟨x, hx⟩
  have hp (a : c.supp) : ∃ p : c.toSimpleGraph.Walk root a, p.IsPath :=
    (c.connected_toSimpleGraph root a).exists_isPath
  let p (a : c.supp) : c.toSimpleGraph.Walk root a := Classical.choose (hp a)
  have hpPath (a : c.supp) : (p a).IsPath := Classical.choose_spec (hp a)
  have hlen (a : c.supp) : (p a).length < Fintype.card V := by
    calc
      _ < Fintype.card (↥c) := (hpPath a).length_lt
      _ ≤ Fintype.card V := Fintype.card_le_of_injective (fun v : ↥c => (v : V)) Subtype.val_injective
  refine ⟨SimpleGraph.Coloring.mk (fun a => Fin.ofNat 2 (p a).length) ?_⟩
  intro a b hab heq
  let w := (((p a).concat hab).append (p b).reverse).map c.toSimpleGraph_hom
  have hwlen : w.length = (p a).length + 1 + (p b).length := by
    simp [w]
  have hwshort : w.length < 2 * Fintype.card V := by
    rw [hwlen]
    have ha := hlen a
    have hb := hlen b
    omega
  have heven := h _ w hwshort
  rw [hwlen, Nat.even_iff] at heven
  have hpar : (p a).length % 2 = (p b).length % 2 := by
    simp_rw [← Fin.val_natCast, ← Fin.ofNat_eq_cast, heq]
  omega


/-- Every subgraph with at most r vertices is bipartite if the tuple length
    is larger than four times r. -/
theorem small_bipartite {n k r : ℕ} (hkr : 4*r < k)
    (A : (shift n k).Subgraph) (hcard : A.verts.ncard ≤ r) : A.coe.IsBipartite := by
  classical
  let : Fintype A.verts := (Set.toFinite _).fintype
  apply finite_bipartite_of_short_even A.coe
  intro v w hw
  by_contra heven
  have hodd : Odd w.length := Nat.not_even_iff_odd.mp heven
  have hmap : (w.map A.hom).length = w.length := SimpleGraph.Walk.length_map A.hom w
  have hodd' : Odd (w.map A.hom).length := hmap.symm ▸ hodd
  have hlong := odd_walk_long (A.hom v) (w.map A.hom) hodd'
  rw [hmap] at hlong
  have hcard' : Fintype.card A.verts ≤ r := by
    rw [Set.fintypeCard_eq_ncard]
    exact hcard
  omega


/-- Concatenate two compatible shifted tuples. -/
def join {n k : ℕ} (hk : 1 ≤ k) (z y : Seq n (k+1))
    (h : suffix z = front y) : Seq n (k+2) := by
  let a : Fin (k+1) := ⟨0, by omega⟩
  let b : Fin (k+1) := ⟨1, by omega⟩
  let t : Fin k := ⟨0, by omega⟩
  have hs : z.1 b = y.1 a := by
    have hs := congrArg (fun p : Seq n k => p.1 t) h
    exact hs
  have hab : a < b := by
    change (0 : ℕ) < 1
    decide
  have hza : z.1 a < z.1 b := z.2 hab
  refine ⟨Fin.cons (z.1 a) y.1, Fin.strictMono_cons.mpr ⟨?_, y.2⟩⟩
  intro j
  have haj : a ≤ j := by
    change (0 : ℕ) ≤ j.val
    omega
  have hj : y.1 a ≤ y.1 j := y.2.monotone haj
  exact hza.trans_le (hs ▸ hj)

lemma join_suffix {n k : ℕ} (hk : 1 ≤ k) (z y : Seq n (k+1))
    (h : suffix z = front y) : suffix (join hk z y h) = y := by
  apply Subtype.ext
  funext i
  simp [join, suffix]

lemma join_front {n k : ℕ} (hk : 1 ≤ k) (z y : Seq n (k+1))
    (h : suffix z = front y) : front (join hk z y h) = z := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [front, join]
  · have hh := congrArg (fun p : Seq n k => p.1 j) h
    change z.1 j.succ = y.1 j.castSucc at hh
    simpa [front, join] using hh.symm

lemma consecutive_forward {n k : ℕ} (hk : 1 ≤ k) (z y : Seq n (k+1))
    (h : suffix z = front y) : forward z y :=
  ⟨join hk z y h, join_front hk z y h, join_suffix hk z y h⟩


/-- Each shorter tuple receives the set of colors of its forward extensions. -/
noncomputable def lowerColor {n k c : ℕ}
    (C : (shift n (k+1)).Coloring (Fin c)) (a : Seq n k) : Finset (Fin c) := by
  classical
  exact (Finset.univ.filter (fun z : Seq n (k+1) => front z = a)).image C

lemma lowerColor_ne_of_forward {n k c : ℕ} (hk : 1 ≤ k)
    (C : (shift n (k+1)).Coloring (Fin c)) {a b : Seq n k}
    (hne : a ≠ b) (hab : forward a b) : lowerColor C a ≠ lowerColor C b := by
  classical
  obtain ⟨z, hza, hzb⟩ := hab
  have hmem : C z ∈ lowerColor C a := by
    apply Finset.mem_image.mpr
    refine ⟨z, ?_, rfl⟩
    simp [hza]
  have hnot : C z ∉ lowerColor C b := by
    intro hm
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hm
    have hyfront : front y = b := (Finset.mem_filter.mp hy).2
    have hcon : suffix z = front y := hzb.trans hyfront.symm
    have hzy : z ≠ y := by
      intro he
      apply hne
      calc
        a = front z := hza.symm
        _ = front y := congrArg front he
        _ = b := hyfront
    have hadj : (shift n (k+1)).Adj z y := by
      change z ≠ y ∧ (forward z y ∨ forward y z)
      exact ⟨hzy, Or.inl (consecutive_forward hk z y hcon)⟩
    exact (C.valid hadj) heq.symm
  intro heq
  apply hnot
  rw [← heq]
  exact hmem

lemma lowerColor_valid {n k c : ℕ} (hk : 1 ≤ k)
    (C : (shift n (k+1)).Coloring (Fin c)) {a b : Seq n k}
    (hab : (shift n k).Adj a b) : lowerColor C a ≠ lowerColor C b := by
  change a ≠ b ∧ (forward a b ∨ forward b a) at hab
  rcases hab.2 with hfor | hback
  · exact lowerColor_ne_of_forward hk C hab.1 hfor
  · exact (lowerColor_ne_of_forward hk C hab.1.symm hback).symm

/-- A c-coloring of the (k+1)-tuple shift graph induces a 2^c-coloring of
    the k-tuple shift graph, for every positive k. -/
theorem color_lower {n k c : ℕ} (hk : 1 ≤ k)
    (hc : (shift n (k+1)).Colorable c) : (shift n k).Colorable (2^c) := by
  classical
  let C := hc.some
  let D : (shift n k).Coloring (Finset (Fin c)) :=
    Coloring.mk (lowerColor C) (fun hab => lowerColor_valid hk C hab)
  have h := D.colorable
  simpa [Fintype.card_finset] using h


def singleton {n : ℕ} (v : Fin n) : Seq n 1 :=
  ⟨fun _ => v, by
    intro i j hij
    have heq : i = j := Subsingleton.elim i j
    subst j
    exact (lt_irrefl i hij).elim⟩

lemma singleton_injective {n : ℕ} : Function.Injective (singleton (n := n)) := by
  intro a b h
  exact congrArg (fun p : Seq n 1 => p.1 0) h

lemma singleton_forward {n : ℕ} {a b : Fin n} (hab : a < b) :
    forward (singleton a) (singleton b) := by
  let z : Seq n 2 := ⟨![a,b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨z, ?_, ?_⟩
  · apply Subtype.ext
    funext i
    fin_cases i
    rfl
  · apply Subtype.ext
    funext i
    fin_cases i
    rfl

lemma singleton_adj {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (shift n 1).Adj (singleton a) (singleton b) := by
  change singleton a ≠ singleton b ∧
    (forward (singleton a) (singleton b) ∨ forward (singleton b) (singleton a))
  refine ⟨fun he => hab (singleton_injective he), ?_⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact Or.inl (singleton_forward h)
  · exact Or.inr (singleton_forward h)

lemma singleton_color_card {n c : ℕ} (hc : (shift n 1).Colorable c) : n ≤ c := by
  let C := hc.some
  have hinj : Function.Injective (fun a : Fin n => C (singleton a)) := by
    intro a b he
    by_contra hne
    exact (C.valid (singleton_adj hne)) he
  have h := Fintype.card_le_of_injective (fun a : Fin n => C (singleton a)) hinj
  simpa using h

/-- Iterated power-set color count. -/
def colorTower : ℕ → ℕ → ℕ
  | 0, c => c
  | k+1, c => colorTower k (2^c)

lemma color_to_singleton (n k c : ℕ) (hc : (shift n (k+1)).Colorable c) :
    (shift n 1).Colorable (colorTower k c) := by
  induction k generalizing c with
  | zero => simpa [colorTower] using hc
  | succ k ih =>
    have h' : (shift n (k+1)).Colorable (2^c) := by
      apply color_lower (by omega : 1 ≤ k+1)
      simpa [Nat.add_assoc] using hc
    simpa [colorTower] using ih (2^c) h'

/-- A tower-sized finite shift graph cannot be three-colored. -/
theorem not_three (k : ℕ) :
    ¬ (shift (colorTower k 3 + 1) (k+1)).Colorable 3 := by
  intro hc
  have h := singleton_color_card (color_to_singleton _ _ _ hc)
  omega

/-- Every finite graph which is not 3-colorable contains an induced subgraph
    of chromatic number exactly four. -/
theorem exists_induced_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : ¬ G.Colorable 3) :
    ∃ S : Finset V, (G.induce (S : Set V)).chromaticNumber = 4 := by
  classical
  have huniv : ¬ (G.induce ((Finset.univ : Finset V) : Set V)).Colorable 3 := by
    intro hc
    apply hn
    apply Colorable.of_hom _ hc
    refine ⟨fun v => ⟨v, by simp⟩, ?_⟩
    intro a b hab
    exact hab
  have hp : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧
      ¬ (G.induce (S : Set V)).Colorable 3 :=
    ⟨Finset.univ.card, Finset.univ, rfl, huniv⟩
  obtain ⟨S, hScard, hnot⟩ := Nat.find_spec hp
  have hmin (T : Finset V) (hT : T.card < S.card) :
      (G.induce (T : Set V)).Colorable 3 := by
    by_contra hh
    apply (Nat.find_min hp (by simpa [hScard] using hT))
    exact ⟨T, rfl, hh⟩
  have hSne : S.Nonempty := by
    by_contra hempty
    have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    apply hnot
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 3)) ?_⟩
    intro x y hxy
    have hx : x.1 ∈ S := x.2
    simp [hS] at hx
  obtain ⟨v, hv⟩ := hSne
  let T := S.erase v
  have hc : (G.induce (T : Set V)).Colorable 3 :=
    hmin T (Finset.card_erase_lt_of_mem hv)
  let C := hc.some
  let f (x : (S : Set V)) : Fin 4 :=
    if hx : x.1 = v then 3
    else Fin.castSucc (C ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩)
  have hf : ∀ {x y : (S : Set V)}, (G.induce (S : Set V)).Adj x y → f x ≠ f y := by
    intro x y hxy
    by_cases hx : x.1 = v
    · by_cases hy : y.1 = v
      · have hne : x.1 ≠ y.1 := G.ne_of_adj hxy
        exact (hne (hx.trans hy.symm)).elim
      · simp only [f, dif_pos hx, dif_neg hy]
        exact (Fin.castSucc_ne_last _).symm
    · by_cases hy : y.1 = v
      · simp only [f, dif_neg hx, dif_pos hy]
        exact Fin.castSucc_ne_last _
      · simp only [f, dif_neg hx, dif_neg hy]
        intro heq
        have hcEq := Fin.castSucc_injective 3 heq
        have hxy' : (G.induce (T : Set V)).Adj
            ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
            ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := hxy
        exact (C.valid hxy') hcEq
  have hcol : (G.induce (S : Set V)).Colorable 4 := ⟨Coloring.mk f hf⟩
  refine ⟨S, ?_⟩
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := G.induce (S : Set V)) (n := 3)).mpr ⟨hcol, hnot⟩
  norm_num at h ⊢
  exact h


/-- The local profile vanishes through r for the large shift graph. -/
theorem shift_max_zero {n k r : ℕ} (hkr : 4*r < k) (m : ℕ) (hm : m ≤ r) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (shift n k) m = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨A, hcard, _, rfl⟩
  rw [Partial74.min_eq_zero_of_bipartite A (small_bipartite hkr A (by omega))]

/-- For every r there is a finite four-chromatic graph whose subgraphs on at
    most r vertices are all bipartite.  In fact every odd closed walk has
    length at least 2r+1. -/
theorem finite_four_arbitrary_small_bipartite (r : ℕ) :
    ∃ (V : Type) (F : SimpleGraph V), Finite V ∧ F.chromaticNumber = 4 ∧
      Nat.card V ≤ (colorTower (4*r) 3 + 1) ^ (4*r+1) ∧
      (∀ v : V, ∀ w : F.Walk v v, Odd w.length → 2*r + 1 ≤ w.length) ∧
      (∀ A : F.Subgraph, A.verts.ncard ≤ r → A.coe.IsBipartite) := by
  classical
  let n := colorTower (4*r) 3 + 1
  let k := 4*r+1
  let K := shift n k
  have hnot : ¬ K.Colorable 3 := by
    simpa [K, n, k] using not_three (4*r)
  obtain ⟨S, hSχ⟩ := exists_induced_four K hnot
  let F := K.induce (S : Set (Seq n k))
  let emb : F ↪g K := SimpleGraph.Embedding.induce (G := K) (S : Set (Seq n k))
  have hkr : 4*r < k := by dsimp [k]; omega
  have hcard : Nat.card (S : Set (Seq n k)) ≤ n^k := by
    calc
      Nat.card (S : Set (Seq n k)) ≤ Nat.card (Seq n k) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ Nat.card (Fin k → Fin n) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = n^k := by simp [Nat.card_eq_fintype_card]
  refine ⟨(S : Set (Seq n k)), F, inferInstance, hSχ, ?_, ?_, ?_⟩
  · simpa [n, k] using hcard
  · intro v w hodd
    have hmap : (w.map emb.toHom).length = w.length := Walk.length_map emb.toHom w
    have hodd' : Odd (w.map emb.toHom).length := hmap.symm ▸ hodd
    have hlong := odd_walk_long (emb.toHom v) (w.map emb.toHom) hodd'
    rw [hmap] at hlong
    dsimp [k] at hlong
    omega
  · intro A hcard
    have hfin : A.verts.Finite := Set.toFinite _
    apply (Partial74.finite_min_eq_zero_iff A hfin).mp
    apply Nat.eq_zero_of_le_zero
    have hmax : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F A.verts.ncard ≤ 0 := by
      apply Partial74.embedding_preserves_max emb A.verts.ncard 0
      rw [shift_max_zero hkr A.verts.ncard hcard]
    exact (Partial74.min_le_max A hfin).trans hmax


/-- Explicit, if extremely large, edge bound depending only on r. -/
def explicitBound (r : ℕ) : ℕ :=
  ((colorTower (4*r) 3 + 1) ^ (4*r+1) + 1).choose 2

/-- Deleting all edges gives a uniform finite bound in terms of the vertex
    count. -/
theorem min_le_choose_bound {V : Type*} [Finite V] (F : SimpleGraph V) (M : ℕ)
    (hsize : Nat.card V ≤ M) (A : F.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ (M+1).choose 2 := by
  classical
  have hbip : (F.deleteEdges F.edgeSet).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    exact (hxy.2 (F.mem_edgeSet.mpr hxy.1)).elim
  have hedges : F.edgeSet.ncard ≤ (M+1).choose 2 := by
    calc
      F.edgeSet.ncard ≤ (Set.univ : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = (Nat.card V + 1).choose 2 := by rw [Set.ncard_univ, Sym2.natCard]
      _ ≤ (M+1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hcut := Research74InfiniteFour.subgraph_min_le_inter_cut F F.edgeSet hbip A
  calc
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ (A.edgeSet ∩ F.edgeSet).ncard := hcut
    _ ≤ F.edgeSet.ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
    _ ≤ (M+1).choose 2 := hedges

/-- A monotone budget with an arbitrary prescribed number of initial zeros. -/
def startup (r n : ℕ) : ℕ := if n ≤ r then 0 else explicitBound r

lemma startup_mono (r : ℕ) : Monotone (startup r) := by
  intro a b hab
  unfold startup
  split_ifs <;> omega

/-- The finite four-chromatic component has the explicit startup bound. -/
theorem finite_four_with_explicit_startup (r : ℕ) :
    ∃ (V : Type) (F : SimpleGraph V), Finite V ∧ F.chromaticNumber = 4 ∧
      (∀ v : V, ∀ w : F.Walk v v, Odd w.length → 2*r + 1 ≤ w.length) ∧
      (∀ A : F.Subgraph, A.verts.ncard ≤ r → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F n ≤ startup r n) := by
  obtain ⟨V, F, hfin, hχ, hsize, hodd, hsmall⟩ := finite_four_arbitrary_small_bipartite r
  let : Finite V := hfin
  refine ⟨V, F, hfin, hχ, hodd, hsmall, ?_⟩
  intro n
  apply csSup_le'
  rintro _ ⟨A, hcard, _, rfl⟩
  by_cases hn : n ≤ r
  · rw [Partial74.min_eq_zero_of_bipartite A (hsmall A (by omega))]
    simp [startup, hn]
  · have hbound := min_le_choose_bound F ((colorTower (4*r) 3 + 1) ^ (4*r+1)) hsize A
    simpa [startup, explicitBound, hn] using hbound

end Research74ShiftFour

open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74ShiftFour
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if ns.isPrefixOf name then names.push name else names
  if declarations.isEmpty then
    throwError "No declarations found in namespace {ns}"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations; permitted: propext, Classical.choice, Quot.sound."

#print axioms Research74ShiftFour.odd_walk_long
#print axioms Research74ShiftFour.small_bipartite
#print axioms Research74ShiftFour.not_three
#print axioms Research74ShiftFour.exists_induced_four
#print axioms Research74ShiftFour.finite_four_arbitrary_small_bipartite
#print axioms Research74ShiftFour.finite_four_with_explicit_startup
