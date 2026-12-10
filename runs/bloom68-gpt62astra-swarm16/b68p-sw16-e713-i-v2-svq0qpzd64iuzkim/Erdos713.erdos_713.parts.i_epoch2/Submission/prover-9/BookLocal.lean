import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Local bounds for a book of squares

A page on `xy` is the path `x-a-b-y`, with its two internal vertices off the
spine. All counts below are for ordinary, not necessarily induced, subgraphs.
-/

namespace Book713

open Finset Function SimpleGraph
open scoped Classical

variable {V : Type*}

/-- A page, specified by its two internal vertices in path order from `x` to `y`. -/
def Page (G : SimpleGraph V) (x y a b : V) : Prop :=
  a ≠ y ∧ b ≠ x ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b y

/-- `k` internally vertex-disjoint pages on the same ordered spine. -/
def HasPages (G : SimpleGraph V) (x y : V) (k : ℕ) : Prop :=
  ∃ f g : Fin k → V, Injective f ∧ Injective g ∧ (∀ i j, f i ≠ g j) ∧
    ∀ i, Page G x y (f i) (g i)

/-- No edge is the spine of `t` internally vertex-disjoint pages. -/
def IsBookFree (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ x y, G.Adj x y → ¬ HasPages G x y t

/-- Grow disjoint pages until either the requested size is reached or their
internal vertices already meet every page. This needs no finiteness of `V`. -/
private theorem pages_or_cover (G : SimpleGraph V) (x y : V) (k : ℕ) :
    HasPages G x y k ∨ ∃ B : Finset V, B.card ≤ 2*(k-1) ∧
      ∀ a b, Page G x y a b → a ∈ B ∨ b ∈ B := by
  classical
  induction k with
  | zero =>
    exact Or.inl ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨f, g, hf, hg, hfg, hp⟩ | ⟨B, hB, hhit⟩
    · let B := (univ.image f) ∪ (univ.image g)
      have hfB (i : Fin k) : f i ∈ B := mem_union_left _ (mem_image_of_mem f (mem_univ i))
      have hgB (i : Fin k) : g i ∈ B := mem_union_right _ (mem_image_of_mem g (mem_univ i))
      by_cases hhit : ∀ a b, Page G x y a b → a ∈ B ∨ b ∈ B
      · right
        refine ⟨B, ?_, hhit⟩
        have h₁ : (univ.image f).card ≤ k := by simpa using card_image_le (s := univ) (f := f)
        have h₂ : (univ.image g).card ≤ k := by simpa using card_image_le (s := univ) (f := g)
        have h₃ : B.card ≤ _ := card_union_le (univ.image f) (univ.image g)
        omega
      · push Not at hhit
        obtain ⟨a, b, hab, ha, hb⟩ := hhit
        have ha' : a ∉ Set.range f := by rintro ⟨i, rfl⟩; exact ha (hfB i)
        have hb' : b ∉ Set.range g := by rintro ⟨i, rfl⟩; exact hb (hgB i)
        left
        refine ⟨Fin.cons a f, Fin.cons b g, Fin.cons_injective_of_injective ha' hf,
          Fin.cons_injective_of_injective hb' hg, ?_, ?_⟩
        · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
          exact ⟨⟨hab.2.2.2.1.ne, fun j e => ha (e.symm ▸ hgB j)⟩,
            fun i => ⟨fun e => hb (e ▸ hfB i), hfg i⟩⟩
        · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using And.intro hab hp
    · exact Or.inr ⟨B, by omega, hhit⟩

/-- In a book-free graph every edge has a cover of its pages by at most
`2*(t-1)` internal vertices. The hypothesis also handles `t=0`. -/
theorem exists_path_cover (G : SimpleGraph V) {t : ℕ} {x y : V} (hfree : IsBookFree G t)
    (hxy : G.Adj x y) : ∃ B : Finset V, B.card ≤ 2*(t-1) ∧
      ∀ a b, Page G x y a b → a ∈ B ∨ b ∈ B :=
  (pages_or_cover G x y t).resolve_left (hfree x y hxy)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Common neighbors, including a spine endpoint if it really is common. -/
noncomputable def common (x u : V) : Finset V := G.neighborFinset x ∩ G.neighborFinset u

/-- Codegree: number of common neighbors. -/
noncomputable def codeg (x u : V) : ℕ := (common G x u).card

@[simp] theorem mem_common {x u w : V} : w ∈ common G x u ↔ G.Adj x w ∧ G.Adj u w := by
  simp [common]

/-- Fat partners of `x` among the neighbors of `y`, excluding `x` itself. -/
noncomputable def fatPartners (L : ℕ) (x y : V) : Finset V :=
  (G.neighborFinset y).filter (fun u => u ≠ x ∧ L ≤ codeg G x u)

@[simp] theorem mem_fatPartners {L : ℕ} {x y u : V} :
    u ∈ fatPartners G L x y ↔ G.Adj y u ∧ u ≠ x ∧ L ≤ codeg G x u := by
  simp [fatPartners]

/-- One plus the number of fat partners on the `y` side of the spine `xy`. -/
noncomputable def s (L : ℕ) (x y : V) : ℕ := 1 + (fatPartners G L x y).card

/-- Adjacent vertices always have codegree strictly less than `L`. -/
def NoFatEdges (L : ℕ) : Prop := ∀ x y, G.Adj x y → codeg G x y < L

/-- No partner occurs on both sides if adjacent vertices cannot form a fat pair. -/
theorem fatPartners_disjoint {L : ℕ} (hthin : NoFatEdges G L) (x y : V) :
    Disjoint (fatPartners G L x y) (fatPartners G L y x) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact (hthin x u ((mem_fatPartners G).mp hv).1).not_ge ((mem_fatPartners G).mp hu).2.2

omit [Fintype V] in
/-- A family of `k` sets of size at least `k` has distinct representatives. -/
private theorem distinct_reps {k : ℕ} (A : Fin k → Finset V) (hA : ∀ i, k ≤ (A i).card) :
    ∃ d : Fin k → V, Injective d ∧ ∀ i, d i ∈ A i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro I
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · calc
      I.card ≤ k := by simpa using Finset.card_le_univ I
      _ ≤ (A i).card := hA i
      _ ≤ (I.biUnion A).card := Finset.card_le_card (Finset.subset_biUnion_of_mem A hi)

omit [Fintype V] in
/-- Swapping the two endpoints on selected pages preserves global disjointness. -/
private theorem mixed_pair {I : Type*} {a b : I → V} (ha : Injective a) (hb : Injective b)
    (hab : ∀ i j, a i ≠ b j) (p : I → Prop) [DecidablePred p] :
    Injective (fun i => if p i then a i else b i) ∧
    Injective (fun i => if p i then b i else a i) ∧
      ∀ i j, (if p i then a i else b i) ≠ (if p j then b j else a j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    by_cases hi : p i <;> by_cases hj : p j <;> simp only [hi, hj, if_true, if_false] at h
    · exact ha h
    · exact (hab i j h).elim
    · exact (hab j i h.symm).elim
    · exact hb h
  · intro i j h
    by_cases hi : p i <;> by_cases hj : p j <;> simp only [hi, hj, if_true, if_false] at h
    · exact hb h
    · exact (hab j i h.symm).elim
    · exact (hab i j h).elim
    · exact ha h
  · intro i j h
    by_cases hi : p i <;> by_cases hj : p j <;> simp only [hi, hj, if_true, if_false] at h
    · exact hab i j h
    · exact hj (ha h ▸ hi)
    · exact hi ((hb h).symm ▸ hj)
    · exact hab j i h.symm

/-- Even without any condition on adjacent codegrees, the *union* of the two
sets of fat partners on an edge has fewer than `t` elements. -/
theorem card_fatPartners_union_lt {t L : ℕ} {x y : V} (hfree : IsBookFree G t)
    (hL : 2*t+2 ≤ L) (hxy : G.Adj x y) :
    (fatPartners G L x y ∪ fatPartners G L y x).card < t := by
  classical
  by_contra! h
  let U := fatPartners G L x y ∪ fatPartners G L y x
  obtain ⟨e⟩ : Nonempty (Fin t ↪ (U : Type _)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe] using h)
  let c : Fin t → V := fun i => (e i).val
  have hc : Injective c := Subtype.val_injective.comp e.injective
  have hcU (i : Fin t) : c i ∈ U := (e i).property
  let p := fun i => c i ∈ fatPartners G L x y
  have hback (i : Fin t) (hi : ¬p i) : c i ∈ fatPartners G L y x :=
    (Finset.mem_union.mp (hcU i)).resolve_left hi
  let R := insert x (insert y (Finset.univ.image c))
  have hR : R.card ≤ t + 2 := by
    have h1 := Finset.card_insert_le x (insert y (Finset.univ.image c))
    have h2 := Finset.card_insert_le y (Finset.univ.image c)
    have h3 : (Finset.univ.image c).card ≤ t := by simpa using Finset.card_image_le (s := univ) (f := c)
    dsimp [R]
    omega
  let C := fun i => if p i then common G x (c i) else common G y (c i)
  have hC (i : Fin t) : L ≤ (C i).card := by
    by_cases hi : p i
    · simpa [C, hi, codeg] using ((mem_fatPartners G).mp hi).2.2
    · simpa [C, hi, codeg] using ((mem_fatPartners G).mp (hback i hi)).2.2
  have hA (i : Fin t) : t ≤ (C i \ R).card := by
    have := hC i
    have := Finset.le_card_sdiff R (C i)
    omega
  obtain ⟨d, hd, hdA⟩ := distinct_reps (fun i => C i \ R) hA
  have hdC (i : Fin t) := (Finset.mem_sdiff.mp (hdA i)).1
  have hdR (i : Fin t) := (Finset.mem_sdiff.mp (hdA i)).2
  have hdc (i j : Fin t) : d i ≠ c j := by
    rintro hj
    apply hdR i
    simp [R, hj]
  have hdx (i : Fin t) : d i ≠ x := fun h => hdR i (by simp [R, h])
  have hdy (i : Fin t) : d i ≠ y := fun h => hdR i (by simp [R, h])
  obtain ⟨hf, hg, hfg⟩ := mixed_pair hd hc hdc p
  apply hfree x y hxy
  refine ⟨_, _, hf, hg, hfg, ?_⟩
  intro i
  by_cases hi : p i
  · have hu := (mem_fatPartners G).mp hi
    have hw : G.Adj x (d i) ∧ G.Adj (c i) (d i) := by simpa [C, hi] using hdC i
    simp only [hi, if_true]
    exact ⟨hdy i, hu.2.1, hw.1, hw.2.symm, hu.1.symm⟩
  · have hu := (mem_fatPartners G).mp (hback i hi)
    have hw : G.Adj y (d i) ∧ G.Adj (c i) (d i) := by simpa [C, hi] using hdC i
    simp only [hi, if_false]
    exact ⟨hu.2.1, hdx i, hu.1, hw.2, hw.1.symm⟩

/-- Sharp combined capacity on a spine edge. -/
theorem s_add_s_le {t L : ℕ} {x y : V} (hfree : IsBookFree G t) (hL : 4*t+2 < L)
    (hthin : NoFatEdges G L) (hxy : G.Adj x y) : s G L x y + s G L y x ≤ t+1 := by
  have h := card_fatPartners_union_lt G hfree (by omega : 2*t+2 ≤ L) hxy
  rw [Finset.card_union_of_disjoint (fatPartners_disjoint G hthin x y)] at h
  unfold s
  omega

/-- Distinct ends `u` of paths `x-y-u` exceeding the reverse capacity.
The adjacency `x ~ y` is supplied by the spine when using this set. -/
noncomputable def badEnds (L : ℕ) (x y : V) : Finset V :=
  (G.neighborFinset y).filter (fun u => u ≠ x ∧ s G L y x < codeg G x u)

@[simp] theorem mem_badEnds {L : ℕ} {x y u : V} :
    u ∈ badEnds G L x y ↔ G.Adj y u ∧ u ≠ x ∧ s G L y x < codeg G x u := by
  simp [badEnds]

/-- A path exceeding the reverse capacity lies on a page `x-w-u-y` with
light opposite pair `y,w`. The pair `x,u` need not itself be light. -/
theorem exists_light_page_of_mem_badEnds {L : ℕ} {x y u : V} (hu : u ∈ badEnds G L x y) :
    ∃ w, Page G x y w u ∧ codeg G y w < L := by
  obtain ⟨hyu, hux, hgt⟩ := (mem_badEnds G).mp hu
  let R := insert y (fatPartners G L y x)
  have hR : R.card ≤ s G L y x := by
    simpa only [R, s, Nat.add_comm 1] using card_insert_le y (fatPartners G L y x)
  obtain ⟨w, hw, hwR⟩ := exists_mem_notMem_of_card_lt_card (hR.trans_lt hgt)
  have hwy : w ≠ y := fun e => hwR (mem_insert.mpr (Or.inl e))
  obtain ⟨hxw, huw⟩ := (mem_common G).mp hw
  refine ⟨w, ⟨hwy, hux, hxw, huw.symm, hyu.symm⟩, ?_⟩
  exact lt_of_not_ge (fun h => hwR (mem_insert_of_mem ((mem_fatPartners G).mpr ⟨hxw, hwy, h⟩)))

/-- At most `2*(t-1)*L` ordered paths at a fixed spine exceed its reverse
capacity. No hypothesis on adjacent codegrees or the size of `L` is needed. -/
theorem badEnds_card_le {t L : ℕ} {x y : V} (hfree : IsBookFree G t) (hxy : G.Adj x y) :
    (badEnds G L x y).card ≤ 2*(t-1)*L := by
  classical
  rcases (badEnds G L x y).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · simp [h]
  obtain ⟨w₀, _, h₀⟩ := exists_light_page_of_mem_badEnds G hu₀
  have hL : 0 < L := (Nat.zero_le _).trans_lt h₀
  obtain ⟨B, hB, hhit⟩ := exists_path_cover G hfree hxy
  -- Each blocker pays for itself and, only if light, its common neighbors with `y`.
  let A (w : V) : Finset V := if codeg G y w < L then insert w (common G y w) else {w}
  have hwA (w : V) : w ∈ A w := by by_cases h : codeg G y w < L <;> simp [A, h]
  have hA (w : V) : (A w).card ≤ L := by
    by_cases h : codeg G y w < L
    · simp only [A, if_pos h]
      exact (card_insert_le w (common G y w)).trans h
    · simp only [A, if_neg h, card_singleton]; omega
  have hsub : badEnds G L x y ⊆ B.biUnion A := by
    intro u hu
    obtain ⟨w, hp, hlt⟩ := exists_light_page_of_mem_badEnds G hu
    rcases hhit w u hp with hw | huB
    · refine mem_biUnion.mpr ⟨w, hw, ?_⟩
      simp only [A, if_pos hlt]
      exact mem_insert_of_mem ((mem_common G).mpr ⟨hp.2.2.2.2.symm, hp.2.2.2.1⟩)
    · exact mem_biUnion.mpr ⟨u, huB, hwA u⟩
  calc
    (badEnds G L x y).card ≤ (B.biUnion A).card := card_le_card hsub
    _ ≤ ∑ w ∈ B, (A w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ B, L := sum_le_sum fun w _ => hA w
    _ = B.card * L := by simp
    _ ≤ 2*(t-1)*L := Nat.mul_le_mul_right L hB

/-- Number of ordered paths `x-y-u`, `x ≠ u`, with `codeg x u > s y x`. -/
noncomputable def badPathCount (L : ℕ) : ℕ := ∑ x, ∑ y ∈ G.neighborFinset x, (badEnds G L x y).card

/-- Sum a uniform local bound over all oriented edges. -/
theorem sum_directed_edges_le (F : V → V → ℕ) {K : ℕ} (h : ∀ x y, G.Adj x y → F x y ≤ K) :
    (∑ x, ∑ y ∈ G.neighborFinset x, F x y) ≤ 2*G.edgeFinset.card*K := by
  calc
    (∑ x, ∑ y ∈ G.neighborFinset x, F x y) ≤ ∑ x, ∑ _y ∈ G.neighborFinset x, K :=
      sum_le_sum fun x _ => sum_le_sum fun y hy => h x y ((G.mem_neighborFinset x y).mp hy)
    _ = (∑ x, G.degree x)*K := by simp [Finset.sum_mul]
    _ = 2*G.edgeFinset.card*K := by rw [G.sum_degrees_eq_twice_card_edges]

/-- Global clean-path error bound. The count is ordered; `edgeFinset` is unordered. -/
theorem badPathCount_le {t L : ℕ} (hfree : IsBookFree G t) :
    badPathCount G L ≤ 4*(t-1)*L*G.edgeFinset.card := by
  calc
    badPathCount G L ≤ 2*G.edgeFinset.card*(2*(t-1)*L) :=
      sum_directed_edges_le G _ (fun _ _ hxy => badEnds_card_le G hfree hxy)
    _ = 4*(t-1)*L*G.edgeFinset.card := by ring

/-- The nested sum in `badPathCount` is exactly the cardinality of the indicated
set of ordered triples. -/
theorem badPathCount_eq_card (L : ℕ) :
    badPathCount G L = (univ.filter fun q : V × V × V =>
      G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2 ∧ q.2.2 ≠ q.1 ∧
      s G L q.2.1 q.1 < codeg G q.1 q.2.2).card := by
  classical
  simp only [badPathCount, badEnds, neighborFinset_eq_filter, card_eq_sum_ones, sum_filter,
    Fintype.sum_prod_type, ite_and, Finset.filter_filter]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [h]

/-- Flipping an edge reverses the orientation without changing a sum over all
oriented edges. -/
theorem sum_directed_edges_swap (F : V → V → ℕ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, F x y) = ∑ x, ∑ y ∈ G.neighborFinset x, F y x := by
  exact sum_comm' (by simp [and_comm, adj_comm])

/-- Fat partners contribute at most `(t-1)*|E|` ordered paths in total when
adjacent vertices cannot be fat, using the *sum* of the two capacities. -/
theorem sum_fatPartners_le {t L : ℕ} (hfree : IsBookFree G t) (hL : 2*t+2 ≤ L)
    (hthin : NoFatEdges G L) :
    (∑ x, ∑ y ∈ G.neighborFinset x, (fatPartners G L x y).card) ≤ (t-1)*G.edgeFinset.card := by
  let F (x y : V) := (fatPartners G L x y).card
  have h (x y : V) (hxy : G.Adj x y) : F x y + F y x ≤ t-1 := by
    have hlt := card_fatPartners_union_lt G hfree hL hxy
    rw [card_union_of_disjoint (fatPartners_disjoint G hthin x y)] at hlt
    dsimp [F]
    omega
  have hsum := sum_directed_edges_le G (fun x y => F x y + F y x) h
  simp only [sum_add_distrib] at hsum
  rw [← sum_directed_edges_swap G F] at hsum
  change (∑ x, ∑ y ∈ G.neighborFinset x, F x y) ≤ _
  rw [show 2*G.edgeFinset.card*(t-1) = 2*((t-1)*G.edgeFinset.card) by ring] at hsum
  omega

/-- Ordered pairs `(a,b)` making a page `x-a-b-y` whose opposite pairs
`y,a` and `x,b` both have codegree `< L`. -/
noncomputable def lightPages (L : ℕ) (x y : V) : Finset (V × V) :=
  univ.filter fun q => Page G x y q.1 q.2 ∧ codeg G y q.1 < L ∧ codeg G x q.2 < L

@[simp] theorem mem_lightPages {L : ℕ} {x y a b : V} :
    (a,b) ∈ lightPages G L x y ↔ Page G x y a b ∧ codeg G y a < L ∧ codeg G x b < L := by
  simp [lightPages]

/-- At a fixed edge there are at most `4*(t-1)*(L-1)` light-light squares.
A blocker can play either role, with fewer than `L` choices for the other vertex. -/
theorem lightPages_card_le {t L : ℕ} {x y : V} (hfree : IsBookFree G t) (hxy : G.Adj x y) :
    (lightPages G L x y).card ≤ 4*(t-1)*(L-1) := by
  classical
  obtain ⟨B, hB, hhit⟩ := exists_path_cover G hfree hxy
  let P (w : V) : Finset (V × V) := if codeg G y w < L then
    (common G y w).image (fun b => (w,b)) else ∅
  let Q (w : V) : Finset (V × V) := if codeg G x w < L then
    (common G x w).image (fun a => (a,w)) else ∅
  have hP (w : V) : (P w).card ≤ L-1 := by
    by_cases h : codeg G y w < L
    · simp only [P, if_pos h]
      apply card_image_le.trans
      unfold codeg at h
      omega
    · simp [P,h]
  have hQ (w : V) : (Q w).card ≤ L-1 := by
    by_cases h : codeg G x w < L
    · simp only [Q, if_pos h]
      apply card_image_le.trans
      unfold codeg at h
      omega
    · simp [Q,h]
  have hsub : lightPages G L x y ⊆ B.biUnion (fun w => P w ∪ Q w) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hp, hl, hr⟩ := (mem_lightPages G).mp hp
    rcases hhit a b hp with ha | hb
    · refine mem_biUnion.mpr ⟨a, ha, mem_union_left _ ?_⟩
      simp only [P, if_pos hl]
      exact mem_image.mpr ⟨b, (mem_common G).mpr ⟨hp.2.2.2.2.symm, hp.2.2.2.1⟩, rfl⟩
    · refine mem_biUnion.mpr ⟨b, hb, mem_union_right _ ?_⟩
      simp only [Q, if_pos hr]
      exact mem_image.mpr ⟨a, (mem_common G).mpr ⟨hp.2.2.1, hp.2.2.2.1.symm⟩, rfl⟩
  calc
    (lightPages G L x y).card ≤ (B.biUnion fun w => P w ∪ Q w).card := card_le_card hsub
    _ ≤ ∑ w ∈ B, (P w ∪ Q w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ B, ((L-1)+(L-1)) :=
      sum_le_sum fun w _ => (card_union_le ..).trans (Nat.add_le_add (hP w) (hQ w))
    _ = B.card*((L-1)+(L-1)) := by simp
    _ ≤ (2*(t-1))*((L-1)+(L-1)) := Nat.mul_le_mul_right _ hB
    _ = 4*(t-1)*(L-1) := by ring

/-- The total counts oriented spines and oriented pages. -/
theorem sum_lightPages_le {t L : ℕ} (hfree : IsBookFree G t) :
    (∑ x, ∑ y ∈ G.neighborFinset x, (lightPages G L x y).card) ≤
      8*(t-1)*(L-1)*G.edgeFinset.card := by
  calc
    _ ≤ 2*G.edgeFinset.card*(4*(t-1)*(L-1)) :=
      sum_directed_edges_le G _ (fun _ _ hxy => lightPages_card_le G hfree hxy)
    _ = 8*(t-1)*(L-1)*G.edgeFinset.card := by ring

end Book713
