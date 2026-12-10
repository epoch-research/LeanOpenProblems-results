import Submission.EG.ReservoirSets
import Submission.EG.ReservoirRoute

/-! # Three deterministic thin reservoirs for single-expander cleanup

Main interface: `EG.Reservoir.eventually_three`, or `three_reservoirs` for an
explicit natural cutoff. At expansion `n^.94` each of three disjoint subsets
has size at most `n^.68` and gives **every** vertex at least `n^.56` neighbors.
Each subset can serve any batch of at most `n` terminal pairs within it, with
endpoint occurrence load at most `n^.54` (in particular `n^.4`). The simple
paths have at most `n^.1` edges. Even request-specific internal exclusions of
size up to `n^.54` are possible. There is no induced-expansion assumption and
no randomness. The reservoirs are chosen *before* the requests or exclusions.
-/
namespace EG.Reservoir
open Filter Real Route
noncomputable section

/-- All guarantees used by the cleanup caller, independent of the layer
construction. For the no-bans specialization use `Good.route`. -/
structure Good (n : ℕ) (E : Edges) (S U : VSet) : Prop where
  subset : U ⊆ S
  size : (U.card : ℝ) ≤ sizeCap n
  degree : ∀ v ∈ S, neighbors n ≤ ((nbr E v U).card : ℝ)
  route_avoiding : ∀ {m : ℕ}, m ≤ n → ∀ (x y : Fin m → ℕ), (∀ i, x i ∈ U ∧ y i ∈ U) →
    (∀ v ∈ U, (endLoad x y v : ℝ) ≤ loadCap n) → ∀ extra : Fin m → VSet,
    (∀ i, ((extra i).card : ℝ) ≤ banCap n) →
    ∃ q : Linkage E U x y (lengthCap n), ∀ i, (q.paths i).toFinset ⊆ U \ (extra i \ {x i, y i})

/-- Edges in each returned word really belong to `inside E U`. -/
theorem Linkage.internal {E U m x y len} (q : @Linkage m E U x y len) (i) :
    Path (inside E U) U (x i) (y i) (q.paths i) := { q.path i with edges := (q.path i).edges_inside }

/-- The basic routing API, without per-request internal bans. -/
theorem Good.route {n E S U} (g : Good n E S U) {m : ℕ} (hm : m ≤ n)
    (x y : Fin m → ℕ) (hend : ∀ i, x i ∈ U ∧ y i ∈ U)
    (hload : ∀ v ∈ U, (endLoad x y v : ℝ) ≤ loadCap n) : Nonempty (Linkage E U x y (lengthCap n)) := by
  obtain ⟨q,_⟩ := g.route_avoiding hm x y hend hload (fun _ => ∅) (by intro; simp; unfold banCap; positivity)
  exact ⟨q⟩

/-- Direct specialization to the smaller `.4` occurrence-load budget. -/
theorem Good.route40 {n E S U} (g : Good n E S U) {m : ℕ} (hm : m ≤ n)
    (x y : Fin m → ℕ) (hend : ∀ i, x i ∈ U ∧ y i ∈ U)
    (hload : ∀ v ∈ U, (endLoad x y v : ℝ) ≤ (n : ℝ)^(40/100 : ℝ)) : Nonempty (Linkage E U x y (lengthCap n)) := by
  apply g.route hm x y hend
  intro v hv; apply (hload v hv).trans
  cases n with
  | zero => norm_num [loadCap, zero_rpow]
  | succ n => exact rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 n) (by norm_num)

/-- Interface indexed directly by an arbitrary finite set of occurrences. The
load here is just a `Finset.filter` cardinality on the caller's own indices. -/
theorem Good.route_finset {ι : Type*} {n E S U} (g : Good n E S U) (I : Finset ι) (hm : I.card ≤ n)
    (x y : ι → ℕ) (hend : ∀ i ∈ I, x i ∈ U ∧ y i ∈ U)
    (hload : ∀ v ∈ U, ((I.filter fun i => v = x i ∨ v = y i).card : ℝ) ≤ loadCap n) :
    ∃ p : ι → List ℕ, (∀ i ∈ I, Path (inside E U) U (x i) (y i) (p i) ∧ ((line (p i)).length : ℝ) ≤ lengthCap n) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (pathEdges (p i)) (pathEdges (p j)) := by
  classical
  let e := I.equivFin
  let f (i : Fin I.card) : ι := (e.symm i).val
  have hcnt (v) : endLoad (x ∘ f) (y ∘ f) v = (I.filter fun i => v = x i ∨ v = y i).card := by
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi; exact Finset.mem_filter.mpr ⟨(e.symm i).property, (Finset.mem_filter.mp hi).2⟩
    · exact fun i _ j _ he => e.symm.injective (Subtype.ext he)
    · intro j hj
      let j' : I := ⟨j,(Finset.mem_filter.mp hj).1⟩
      have hf : f (e j') = j := by simp [f, j']
      exact ⟨e j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Function.comp_apply,hf] using (Finset.mem_filter.mp hj).2⟩, hf⟩
  obtain ⟨q⟩ := g.route hm (x ∘ f) (y ∘ f) (fun i => hend (f i) (e.symm i).property)
    (fun v hv => (by rw [hcnt]; exact hload v hv))
  let p (i : ι) := if h : i ∈ I then q.paths (e ⟨i,h⟩) else []
  refine ⟨p, ?_, ?_⟩
  · intro i hi
    have hf : f (e ⟨i,hi⟩) = i := by simp [f]
    simpa only [p, dif_pos hi, Function.comp_apply,hf] using And.intro (q.internal (e ⟨i,hi⟩)) (q.length (e ⟨i,hi⟩))
  · intro i hi j hj hn
    simpa only [p, dif_pos hi, dif_pos hj] using q.edge_disjoint (i := e ⟨i,hi⟩) (j := e ⟨j,hj⟩)
      (fun he => hn (congrArg Subtype.val (e.injective he)))

/-- Apply descent on the original graph's layers, but spend edges only inside
this single color throughout the entire batch. -/
theorem Thin.good {E S U} {p : Budget S.card} (thin : Thin E S U p) (he : Expands E S (expansion S.card)) :
    Good S.card E S U := by
  refine ⟨thin.subset,thin.size,thin.degree,?_⟩
  intro m hm x y hend hl extra hex
  apply route_of_hits thin.subset (fun r hr o _ => layer_covers he p.order p.large p.a_nonneg p.early p.late p.frac p.shrink
    p.growTime p.shrinkTime (thin.subset hr) o) thin.back p.temp p.short _ x y hend hl extra hex
  apply lt_of_le_of_lt _ p.room
  push_cast
  gcongr
  exact p.temp.le

/-- **Main theorem.** Expansion is on the original `S`; edges outside it play
no role, so `On S E` is not even needed in this formulation. -/
theorem eventually_three : ∀ᶠ n : ℕ in atTop, ∀ (S : VSet) (E : Edges), S.card = n →
    Expands E S (expansion n) → ∃ U : Fin 3 → VSet,
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∀ i, Good n E S (U i) := by
  filter_upwards [eventually_budget] with n hn
  intro S E hS he
  subst n
  obtain ⟨p⟩ := hn
  obtain ⟨U,hd,ht⟩ := three_thin p he
  exact ⟨U,hd,fun i => (ht i).good he⟩

/-- Cutoff form for an `On` graph, allowing any larger expansion parameter
(e.g. `n^.98`). All conclusions retain the local order `S.card`. -/
theorem three_reservoirs : ∃ N : ℕ, ∀ {S : VSet} {E : Edges} {h : ℝ}, N ≤ S.card → On S E →
    expansion S.card ≤ h → Expands E S h → ∃ U : Fin 3 → VSet,
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∀ i, Good S.card E S (U i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_three
  refine ⟨N,fun {S E h} hn _ hh he => hN S.card hn S E rfl ?_⟩
  intro X hX
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans (he X hX)

end
end EG.Reservoir
