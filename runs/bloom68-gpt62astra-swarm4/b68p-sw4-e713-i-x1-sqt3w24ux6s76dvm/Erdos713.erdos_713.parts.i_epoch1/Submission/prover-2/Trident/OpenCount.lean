import Submission.Trident.OpenBase

/-! # Counting open triples in an ordinary simple graph

The degree bound controls one-coordinate marginals and, after the center is
chosen, the number of completions of two specified points. These yield the
internal-adjacency bound and also control ordered exceptional pairs. The
last results compare blocks with Cartesian triples in each pencil, with
only the weight of incorrect third pairs lost globally.
-/

namespace Trident.OpenTriple
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

@[simp] theorem mem_blocks {G : SimpleGraph V} {k : ℕ} {e : Block V} :
    e ∈ blocks G k ↔ IsBlock G k e := by simp [blocks]

open Classical in
/-- In a fiber of the first projection, the second projection is injective. -/
private theorem card_fstFiber_le {α β : Type*} [DecidableEq α] (S : Finset (α × β)) (a : α) (T : Finset β)
    (h : ∀ p ∈ S, p.1 = a → p.2 ∈ T) :
    (S.filter (fun p => p.1 = a)).card ≤ T.card := by
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hs, he⟩ := mem_filter.mp hp
    exact h p hs he
  · intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e

open Classical in
/-- With one point fixed there are at most `D` centers and at most `D²`
ordered completions at each center. -/
theorem count_marginal [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (x : V) (i : Fin 3) :
    ((blocks G k).filter (fun e => e.2 i = x)).card ≤ D ^ 3 := by
  let S := (blocks G k).filter (fun e => e.2 i = x)
  have memS {e : Block V} (h : e ∈ S) : IsBlock G k e ∧ e.2 i = x :=
    ⟨mem_blocks.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  calc
    S.card ≤ D ^ 2 * (G.neighborFinset x).card := by
      apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
      · intro e he
        exact (G.mem_neighborFinset _ _).mpr ((memS he).2 ▸ (memS he).1.2.1 i)
      · intro l hl
        let A := G.neighborFinset l
        let T := (Fintype.piFinset (fun _ : Fin 3 => A)).filter (fun f => f i = x)
        calc
          _ ≤ T.card := by
            apply card_fstFiber_le
            intro e he el
            refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_), (memS he).2⟩
            exact (G.mem_neighborFinset _ _).mpr (el ▸ ((memS he).1.2.1 j).symm)
          _ = (G.degree l) ^ 2 := by
            have hx : x ∈ A := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hl).symm
            simpa [T, A] using Fintype.card_filter_piFinset_const_eq_of_mem A i hx
          _ ≤ D ^ 2 := Nat.pow_le_pow_left (hD _) _
    _ ≤ D ^ 2 * D := Nat.mul_le_mul_left _ (hD x)
    _ = _ := by ring

private theorem exists_third_coord : ∀ i j : Fin 3, i ≠ j →
    ∃ t : Fin 3, ∀ z : Fin 3, z = i ∨ z = j ∨ z = t := by decide

open Classical in
/-- For any family of triples of neighbors, fixing two distinct positions
leaves a choice of common center and at most `D` choices of the last point. -/
theorem count_pair_fiber [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (S : Finset (Block V)) (hS : ∀ e ∈ S, ∀ t, G.Adj (e.2 t) e.1)
    (i j : Fin 3) (hij : i ≠ j) (p : V × V) :
    (S.filter (fun e => (e.2 i, e.2 j) = p)).card ≤ D * w G p.1 p.2 := by
  let T := S.filter (fun e => (e.2 i, e.2 j) = p)
  have memT {e : Block V} (he : e ∈ T) : e ∈ S ∧ e.2 i = p.1 ∧ e.2 j = p.2 := by
    obtain ⟨hs, h⟩ := mem_filter.mp he
    exact ⟨hs, congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨t, ht⟩ := exists_third_coord i j hij
  apply card_le_mul_card_image_of_maps_to (s := T) (t := cn G p.1 p.2) (f := Prod.fst)
  · intro e he
    obtain ⟨hs, hi, hj⟩ := memT he
    exact mem_cn.mpr ⟨hi ▸ hS e hs i, hj ▸ hS e hs j⟩
  · intro l _
    apply le_trans _ (hD l)
    change _ ≤ (G.neighborFinset l).card
    apply card_le_card_of_injOn (fun e : Block V => e.2 t)
    · intro e he
      obtain ⟨hs, el⟩ := mem_filter.mp he
      exact (G.mem_neighborFinset _ _).mpr (el ▸ (hS e (memT hs).1 t).symm)
    · intro a ha b hb e
      obtain ⟨ha, al⟩ := mem_filter.mp ha
      obtain ⟨hb, bl⟩ := mem_filter.mp hb
      refine Prod.ext (al.trans bl.symm) (funext fun z => ?_)
      rcases ht z with rfl | rfl | rfl
      · exact (memT ha).2.1.trans (memT hb).2.1.symm
      · exact (memT ha).2.2.trans (memT hb).2.2.symm
      · exact e

open Classical in
/-- A set of ordered adjacent pairs has at most `n * D` members. -/
theorem card_adj_pairs_le (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (P : Finset (V × V)) (hP : ∀ p ∈ P, G.Adj p.1 p.2) :
    P.card ≤ Fintype.card V * D := by
  calc
    _ ≤ D * (univ : Finset V).card := by
      apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _)
      intro x _
      apply le_trans _ (hD x)
      apply card_fstFiber_le P x (G.neighborFinset x)
      intro p hp eq
      exact (G.mem_neighborFinset _ _).mpr (eq ▸ hP p hp)
    _ = _ := by simp [mul_comm]

open Classical in
/-- Summing over the nine ordered position pairs, at most `n * D` ordered
adjacent point pairs can occur. Each has codegree exactly `k` and at most
`k * D` completions. No nonadjacency assumption on blocks is used. -/
theorem count_internal_adj (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ) (hD : ∀ v, G.degree v ≤ D) :
    ((blocks G k).filter (fun e => ∃ i j, G.Adj (e.2 i) (e.2 j))).card ≤
      9 * k * Fintype.card V * D ^ 2 := by
  let A (q : Fin 3 × Fin 3) := (blocks G k).filter (fun e => G.Adj (e.2 q.1) (e.2 q.2))
  let P := univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ w G p.1 p.2 = k)
  have hP := card_adj_pairs_le G D hD P (fun _ h => (mem_filter.mp h).2.1)
  have one (q : Fin 3 × Fin 3) : (A q).card ≤ (D * k) * (Fintype.card V * D) := by
    by_cases eq : q.1 = q.2
    · simp [A, eq]
    · calc
        (A q).card ≤ (D * k) * P.card := by
          apply card_le_mul_card_image_of_maps_to (f := fun e : Block V => (e.2 q.1, e.2 q.2))
          · intro e he
            obtain ⟨hb, ha⟩ := mem_filter.mp he
            exact mem_filter.mpr ⟨mem_univ _, ha, (mem_blocks.mp hb).2.2.1 _ _ eq⟩
          · intro p hp
            simpa only [(mem_filter.mp hp).2.2] using count_pair_fiber G D hD (A q)
              (fun _ h => (mem_blocks.mp (mem_filter.mp h).1).2.1) q.1 q.2 eq p
        _ ≤ _ := Nat.mul_le_mul_left _ hP
  calc
    _ ≤ (univ.biUnion A).card := by
      apply card_le_card
      intro e he
      obtain ⟨hb, i, j, h⟩ := mem_filter.mp he
      exact mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr ⟨hb,h⟩⟩
    _ ≤ _ := (card_biUnion_le_card_mul univ A _ (fun q _ => one q)).trans_eq (by
      simp [Fintype.card_prod]; ring)

open Classical in
/-- Version with the graph's maximum degree as hypothesis. -/
theorem count_marginal_of_maxDegree [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ) (hD : G.maxDegree ≤ D)
    (x : V) (i : Fin 3) :
    ((blocks G k).filter (fun e => e.2 i = x)).card ≤ D ^ 3 :=
  count_marginal G k D (fun v => (G.degree_le_maxDegree v).trans hD) x i

open Classical in
/-- Version with the graph's maximum degree as hypothesis. -/
theorem count_internal_adj_of_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ) (hD : G.maxDegree ≤ D) :
    ((blocks G k).filter (fun e => ∃ i j, G.Adj (e.2 i) (e.2 j))).card ≤
      9 * k * Fintype.card V * D ^ 2 :=
  count_internal_adj G k D (fun v => (G.degree_le_maxDegree v).trans hD)

open Classical in
/-- Weight of arbitrary ordered pair exceptions, with each pair counted in
exactly its `w` possible pencils. -/
theorem count_pair_mem [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (S : Finset (Block V)) (hS : ∀ e ∈ S, ∀ t, G.Adj (e.2 t) e.1)
    (i j : Fin 3) (hij : i ≠ j) (P : Finset (V × V)) :
    (S.filter (fun e => (e.2 i, e.2 j) ∈ P)).card ≤ D * ∑ p ∈ P, w G p.1 p.2 := by
  rw [← sum_card_fiberwise_eq_card_filter S P (fun e => (e.2 i, e.2 j)), mul_sum]
  exact sum_le_sum fun p _ => count_pair_fiber G D hD S hS i j hij p

open Classical in
/-- Even for a family admitting repetitions, equality of two different
positions costs at most `n * D²` centered triples. -/
theorem count_duplicate [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (S : Finset (Block V)) (hS : ∀ e ∈ S, ∀ t, G.Adj (e.2 t) e.1)
    (i j : Fin 3) (hij : i ≠ j) :
    (S.filter (fun e => e.2 i = e.2 j)).card ≤ Fintype.card V * D ^ 2 := by
  let T := S.filter (fun e => e.2 i = e.2 j)
  calc
    T.card ≤ (D * D) * (univ : Finset V).card := by
      apply card_le_mul_card_image_of_maps_to (f := fun e : Block V => e.2 i)
        (fun _ _ => mem_univ _)
      intro x _
      calc
        _ ≤ (S.filter (fun e => (e.2 i, e.2 j) = (x,x))).card := by
          apply card_le_card
          intro e he
          obtain ⟨h, hx⟩ := mem_filter.mp he
          obtain ⟨hs, eq⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hs, Prod.ext hx (eq.symm.trans hx)⟩
        _ ≤ D * w G x x := count_pair_fiber G D hD S hS i j hij (x,x)
        _ ≤ _ := Nat.mul_le_mul_left D (by simpa [w, cn, degree, neighborFinset_eq_filter] using hD x)
    _ = _ := by simp [pow_two, mul_comm]

/-- Raw openness: three distinct leaves, with just the two joins from the
first leaf controlled. There is no condition here on the third pair. -/
def RawOpen (G : SimpleGraph V) (k : ℕ) (a b c : V) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ w G a b = k ∧ w G a c = k ∧ cn G a b ≠ cn G a c

open Classical in
/-- Ordered raw triples taken from the Cartesian cube of a single neighborhood. -/
noncomputable def rawTriplesAt (G : SimpleGraph V) (k : ℕ) (l : V) : Finset (V × V × V) :=
  let N := G.neighborFinset l
  (N ×ˢ (N ×ˢ N)).filter fun t => RawOpen G k t.1 t.2.1 t.2.2

private theorem w_comm_count (G : SimpleGraph V) (x y : V) : w G x y = w G y x := by
  classical
  simp [w, cn, and_comm]

/-- Characterize a block using the three ordinary, unordered leaf pairs. -/
theorem isBlock_iff_raw (G : SimpleGraph V) (k : ℕ) (e : Block V) :
    IsBlock G k e ↔ (∀ i, G.Adj (e.2 i) e.1) ∧
      RawOpen G k (e.2 0) (e.2 1) (e.2 2) ∧ w G (e.2 1) (e.2 2) = k := by
  constructor
  · rintro ⟨hi, hs, hw, ho⟩
    exact ⟨hs, ⟨hi.ne (by decide), hi.ne (by decide), hi.ne (by decide),
      hw 0 1 (by decide), hw 0 2 (by decide), ho⟩, hw 1 2 (by decide)⟩
  · rintro ⟨hs, ⟨hab, hbc, hac, wab, wac, ho⟩, wbc⟩
    refine ⟨?_, hs, ?_, ho⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (hab h).elim
        | exact (hab h.symm).elim
        | exact (hac h).elim
        | exact (hac h.symm).elim
        | exact (hbc h).elim
        | exact (hbc h.symm).elim
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact (h rfl).elim
        | exact wab
        | exact wac
        | exact wbc
        | exact (w_comm_count _ _ _).trans wab
        | exact (w_comm_count _ _ _).trans wac
        | exact (w_comm_count _ _ _).trans wbc

open Classical in
/-- The exact per-center Cartesian count. Drop the center and record the
ordered coordinates `(0,1,2)`; the one additional test on a raw triple is
that the third pair has weight `k`. -/
theorem count_at_center [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (l : V) :
    ((blocks G k).filter (fun e => e.1 = l)).card =
      ((rawTriplesAt G k l).filter (fun t => w G t.2.1 t.2.2 = k)).card := by
  apply card_nbij' (fun e : Block V => (e.2 0, e.2 1, e.2 2))
    (fun t : V × V × V => (l, ![t.1,t.2.1,t.2.2]))
  · intro e he
    obtain ⟨hb, hl⟩ := mem_filter.mp he
    obtain ⟨hs, ho, hw⟩ := (isBlock_iff_raw ..).mp (mem_blocks.mp hb)
    have hn (i) : e.2 i ∈ G.neighborFinset l :=
      (G.mem_neighborFinset _ _).mpr (hl ▸ (hs i).symm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hn 0, mem_product.mpr ⟨hn 1, hn 2⟩⟩, ho⟩, hw⟩
  · rintro ⟨a,b,c⟩ h
    obtain ⟨ht, hw⟩ := mem_filter.mp h
    obtain ⟨hn, ho⟩ := mem_filter.mp ht
    obtain ⟨ha, hbc⟩ := mem_product.mp hn
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    apply mem_filter.mpr
    refine ⟨mem_blocks.mpr ((isBlock_iff_raw ..).mpr ⟨?_, ho, hw⟩), rfl⟩
    intro i
    fin_cases i
    · exact ((G.mem_neighborFinset l a).mp ha).symm
    · exact ((G.mem_neighborFinset l b).mp hb).symm
    · exact ((G.mem_neighborFinset l c).mp hc).symm
  · intro e he
    apply Prod.ext (mem_filter.mp he).2.symm
    funext i
    fin_cases i <;> rfl
  · rintro ⟨a,b,c⟩ _
    rfl

open Classical in
/-- Single-filter form of the per-center identity, on the literal product
of three neighbor finsets. -/
theorem count_at_center_cartesian [DecidableEq V] (G : SimpleGraph V) [adj : DecidableRel G.Adj]
    (k : ℕ) (l : V) :
    let N := G.neighborFinset l
    ((blocks G k).filter (fun e => e.1 = l)).card =
      ((N ×ˢ (N ×ˢ N)).filter (fun t =>
        RawOpen G k t.1 t.2.1 t.2.2 ∧ w G t.2.1 t.2.2 = k)).card := by
  have ha : adj = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst adj
  dsimp only
  rw [count_at_center, rawTriplesAt, filter_filter]

open Classical in
/-- The ordered pairs of `P` visible in the pencil at `l`. -/
noncomputable def pairTrace (G : SimpleGraph V) (P : Finset (V × V)) (l : V) : Finset (V × V) :=
  ((G.neighborFinset l) ×ˢ (G.neighborFinset l)).filter (· ∈ P)

open Classical in
/-- Sum over pencils, or weight each ordered pair by its number of common centers. -/
theorem sum_card_pairTrace (G : SimpleGraph V) (P : Finset (V × V)) :
    (∑ l : V, (pairTrace G P l).card) = ∑ p ∈ P, w G p.1 p.2 := by
  calc
    _ = ∑ l : V, ∑ p ∈ P, if l ∈ cn G p.1 p.2 then 1 else 0 := by
      refine sum_congr rfl fun l _ => ?_
      rw [← card_filter]
      apply congrArg Finset.card
      ext p
      simp [pairTrace, G.adj_comm l, and_comm]
    _ = ∑ p ∈ P, ∑ l : V, if l ∈ cn G p.1 p.2 then 1 else 0 := sum_comm
    _ = _ := by simp [w, cn]

open Classical in
/-- Only incorrect third pairs are discarded; for each such local ordered
pair, the first leaf has at most `degree l` possible values. -/
theorem raw_count_le_at_center [deq : DecidableEq V] (G : SimpleGraph V) [adj : DecidableRel G.Adj] (k : ℕ) (l : V) :
    (rawTriplesAt G k l).card ≤ ((blocks G k).filter (fun e => e.1 = l)).card +
      G.degree l * (pairTrace G (badPairs G k) l).card := by
  have he : deq = Classical.decEq V := Subsingleton.elim _ _
  have ha : adj = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst deq adj
  let R := rawTriplesAt G k l
  let N := G.neighborFinset l
  let P := pairTrace G (badPairs G k) l
  have sub : R.filter (fun t => ¬w G t.2.1 t.2.2 = k) ⊆ N ×ˢ P := by
    intro t ht
    obtain ⟨hr, hw⟩ := mem_filter.mp ht
    obtain ⟨hn, ho⟩ := mem_filter.mp hr
    obtain ⟨ha, hbc⟩ := mem_product.mp hn
    exact mem_product.mpr ⟨ha, mem_filter.mpr ⟨hbc, mem_filter.mpr ⟨mem_univ _, ho.2.1, hw⟩⟩⟩
  rw [count_at_center, ← card_filter_add_card_filter_not (s := R) (fun t => w G t.2.1 t.2.2 = k)]
  exact Nat.add_le_add_left ((card_le_card sub).trans_eq (card_product ..)) _

open Classical in
/-- Global raw-to-clean bound, charging exactly the weight of ordered
incorrect *distinct* pairs. -/
theorem sum_raw_count_le (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ) (hD : ∀ v, G.degree v ≤ D) :
    (∑ l : V, (rawTriplesAt G k l).card) ≤ (blocks G k).card +
      D * ∑ p ∈ badPairs G k, w G p.1 p.2 := by
  calc
    _ ≤ ∑ l : V, (((blocks G k).filter (fun e => e.1 = l)).card +
        D * (pairTrace G (badPairs G k) l).card) := by
      refine sum_le_sum fun l _ => (raw_count_le_at_center G k l).trans ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hD l)) _
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_card_pairTrace,
        ← card_eq_sum_card_fiberwise (s := blocks G k) (t := univ) (f := Prod.fst) (fun _ _ => mem_univ _)]

end Trident.OpenTriple
