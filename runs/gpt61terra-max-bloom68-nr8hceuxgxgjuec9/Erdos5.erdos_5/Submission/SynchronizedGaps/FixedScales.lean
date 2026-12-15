import Submission.Maynard.SixthConsecutive
import Submission.SynchronizedGaps.Ramsey

/-!
# Synchronized fixed-tuple occurrences at arbitrary diverging scales

The `f s t` may grow at different rates.  For a sufficiently large fixed
admissible tuple, one fixed pair of its positions gives globally consecutive
primes at every chosen scale, for cofinally many common parameters `t`.
This uses the fixed-tuple 395-prime theorem and finite Ramsey only; it is not
an assertion about a prescribed pair or a prescribed normalized gap.
-/

open Finset Filter
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace SynchronizedGaps

open GPY.SelbergBridge GPY.SingularSubsets

/-- The ordered fixed tuple positions `i,j` occur as globally consecutive
primes in a translate whose base lies in `(X,2X]`. -/
def PairAt {m : ℕ} (a : Fin m → ℕ) (X : ℕ) (i j : Fin m) : Prop :=
  ∃ n ∈ Finset.Ioc X (2 * X),
    (n + a i).Prime ∧ (n + a j).Prime ∧
      ∀ p : ℕ, n + a i < p → p < n + a j → ¬ p.Prime

/-- An unordered edge is realized, with the smaller index as left endpoint. -/
def EdgeAt {m : ℕ} (a : Fin m → ℕ) (X : ℕ) (e : Finset (Fin m)) : Prop :=
  ∃ i j : Fin m, i < j ∧ e = {i, j} ∧ PairAt a X i j

/-- Admissibility is hereditary under taking subsets. -/
theorem admissible_mono {A B : Finset ℕ} (hAB : A ⊆ B) (hB : Admissible B) :
    Admissible A := by
  classical
  intro p hp
  apply lt_of_le_of_lt _ (hB p hp)
  apply Finset.card_le_card
  simpa only [setResidues] using Finset.image_subset_image hAB

/-- Uniformity here is over the finitely many subsets of this **fixed** tuple;
the eventual threshold can depend on the tuple. -/
theorem eventually_all_fixed_subtuples {m : ℕ} (a : Fin m → ℕ)
    (ha : StrictMono a) (hadm : Admissible (Finset.univ.image a)) :
    ∀ᶠ X : ℕ in atTop, ∀ U : Finset (Fin m), U.card = 395 →
      ∃ i ∈ U, ∃ j ∈ U, i < j ∧ PairAt a X i j := by
  classical
  apply Filter.eventually_all.mpr
  intro U
  by_cases hU : U.card = 395
  · let e : Fin 395 ≃ U := (Finset.equivFinOfCardEq hU).symm
    let b : Fin 395 → ℕ := fun i => a (e i).1
    have hb_inj : Function.Injective b := by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      exact ha.injective hij
    have hb_sub : Finset.univ.image b ⊆ Finset.univ.image a := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(e i).1, Finset.mem_univ _, rfl⟩
    have hb_adm : Admissible (Finset.univ.image b) := admissible_mono hb_sub hadm
    filter_upwards [Maynard.SixthConsecutive.eventually_fixed_tuple_consecutive b hb_inj hb_adm]
      with X hX _
    obtain ⟨n, hn, i, j, hij, hpi, hpj, hvoid⟩ := hX
    have hindex : (e i).1 < (e j).1 := (ha.lt_iff_lt).mp hij
    exact ⟨(e i).1, (e i).2, (e j).1, (e j).2, hindex, n, hn, hpi, hpj, hvoid⟩
  · exact Filter.Eventually.of_forall (fun _ h => (hU h).elim)

/-- The finite Ramsey hypothesis is met at each scale, eventually uniformly in
all 395-subsets of the fixed tuple. -/
theorem eventually_hits_all_scales {m r : ℕ} (a : Fin m → ℕ)
    (ha : StrictMono a) (hadm : Admissible (Finset.univ.image a))
    (f : Fin r → ℕ → ℕ) (hf : ∀ s, Tendsto (f s) atTop atTop) :
    ∀ᶠ t : ℕ in atTop, ∀ s : Fin r, Hits 395 (EdgeAt a (f s t)) Finset.univ := by
  classical
  have he := eventually_all_fixed_subtuples a ha hadm
  have hscales : ∀ᶠ t : ℕ in atTop, ∀ s : Fin r,
      ∀ U : Finset (Fin m), U.card = 395 →
        ∃ i ∈ U, ∃ j ∈ U, i < j ∧ PairAt a (f s t) i j := by
    apply Filter.eventually_all.mpr
    intro s
    exact (hf s).eventually he
  filter_upwards [hscales] with t ht s U _ hU
  obtain ⟨i, hi, j, hj, hij, hp⟩ := ht s U hU
  refine ⟨{i, j}, ?_, ?_, i, j, hij, rfl, hp⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hi, hj⟩
  · simp [ne_of_lt hij]

/-- A pair of tuple positions, depending on the finite family of scale
functions but not on `t`, is simultaneously consecutive at all the scales
for cofinally many common values of `t`. -/
theorem exists_fixed_edge_simultaneous {m r : ℕ} (a : Fin m → ℕ)
    (ha : StrictMono a) (hadm : Admissible (Finset.univ.image a))
    (hm : budget 395 r ≤ m)
    (f : Fin r → ℕ → ℕ) (hf : ∀ s, Tendsto (f s) atTop atTop) :
    ∃ e : Finset (Fin m), e.card = 2 ∧
      ∃ᶠ t : ℕ in atTop, ∀ s : Fin r, EdgeAt a (f s t) e := by
  classical
  have hevent : ∀ᶠ t : ℕ in atTop,
      ∃ e : Finset (Fin m), e.card = 2 ∧
        ∀ s : Fin r, EdgeAt a (f s t) e := by
    filter_upwards [eventually_hits_all_scales a ha hadm f hf] with t ht
    let ps : List (Finset (Fin m) → Prop) := List.ofFn (fun s : Fin r => EdgeAt a (f s t))
    have hc : budget 395 ps.length ≤ (Finset.univ : Finset (Fin m)).card := by
      simpa [ps] using hm
    have hh : ∀ P ∈ ps, Hits 395 P Finset.univ := by
      intro P hP
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hP
      exact ht s
    obtain ⟨e, _, he2, hall⟩ := common_edge_of_finite_hits ps Finset.univ hc hh
    refine ⟨e, he2, ?_⟩
    intro s
    exact hall (EdgeAt a (f s t)) (List.mem_ofFn.mpr ⟨s, rfl⟩)
  obtain ⟨e, he⟩ := Filter.frequently_exists.mp hevent.frequently
  obtain ⟨t, ht⟩ := he.exists
  exact ⟨e, ht.1, he.mono (fun _ h => h.2)⟩

/-- Edge representations with ordered indices are unique. -/
theorem ordered_pair_of_same_edge {m : ℕ} {i j u v : Fin m}
    (hij : i < j) (huv : u < v)
    (heq : ({i, j} : Finset (Fin m)) = {u, v}) : i = u ∧ j = v := by
  have hu : u ∈ ({i, j} : Finset (Fin m)) := by rw [heq]; simp
  have hv : v ∈ ({i, j} : Finset (Fin m)) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hui | huj <;> rcases hv with hvi | hvj <;> subst_vars <;> omega

/-- A single ordered pair of positions works at every scale, with the same
pair for cofinally many common parameters.  In particular its raw prime gap
`a j - a i` is identical at all those scales. -/
theorem exists_fixed_pair_simultaneous {m r : ℕ} (a : Fin m → ℕ)
    (ha : StrictMono a) (hadm : Admissible (Finset.univ.image a))
    (hm : budget 395 r ≤ m)
    (f : Fin r → ℕ → ℕ) (hf : ∀ s, Tendsto (f s) atTop atTop) :
    ∃ i j : Fin m, i < j ∧
      ∃ᶠ t : ℕ in atTop, ∀ s : Fin r, PairAt a (f s t) i j := by
  classical
  obtain ⟨e, he2, hevent⟩ := exists_fixed_edge_simultaneous a ha hadm hm f hf
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp he2
  rcases lt_or_gt_of_ne hxy with hxylt | hyxlt
  · refine ⟨x, y, hxylt, ?_⟩
    apply hevent.mono
    intro t ht s
    obtain ⟨u, v, huv, heuv, hp⟩ := ht s
    have heq : ({x, y} : Finset (Fin m)) = {u, v} := hpair.symm.trans heuv
    obtain ⟨rfl, rfl⟩ := ordered_pair_of_same_edge hxylt huv heq
    exact hp
  · have hpair' : e = {y, x} := by simpa [Finset.pair_comm] using hpair
    refine ⟨y, x, hyxlt, ?_⟩
    apply hevent.mono
    intro t ht s
    obtain ⟨u, v, huv, heuv, hp⟩ := ht s
    have heq : ({y, x} : Finset (Fin m)) = {u, v} := hpair'.symm.trans heuv
    obtain ⟨rfl, rfl⟩ := ordered_pair_of_same_edge hyxlt huv heq
    exact hp

#print axioms admissible_mono
#print axioms eventually_all_fixed_subtuples
#print axioms eventually_hits_all_scales
#print axioms exists_fixed_edge_simultaneous
#print axioms ordered_pair_of_same_edge
#print axioms exists_fixed_pair_simultaneous

end SynchronizedGaps
