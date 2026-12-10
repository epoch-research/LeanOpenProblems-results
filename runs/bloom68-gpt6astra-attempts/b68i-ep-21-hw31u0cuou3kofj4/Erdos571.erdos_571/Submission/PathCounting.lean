import FormalConjecturesUtil

/-!
# Finite path counting and disjoint selection

Elementary finite combinatorics for the degree-only fan argument in
`anchored_allk_reservoir_certificate.md`. This module is independent of the
extremal-graph statements in the other Submission files.

Hyperedges are indexed by an arbitrary finite family, so different indices may
have the same support. In particular no distinct-terminal hypothesis is built
into the incidence estimates.
-/

open scoped BigOperators

namespace PathCounting

section FiniteHypergraph

variable {ι V : Type*} [DecidableEq V]

/-- A finite cover bounds total nonnegative weight by the sum of the vertex
incidence weights. Weights and capacities here are natural numbers. -/
theorem weight_le_sum_incidence (P : Finset ι) (E : ι → Finset V)
    (weight : ι → ℕ) (F : Finset V)
    (hcover : ∀ p ∈ P, ∃ v ∈ F, v ∈ E p) :
    ∑ p ∈ P, weight p ≤ ∑ v ∈ F, ∑ p ∈ P.filter (fun p => v ∈ E p), weight p := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨v, hv, hvp⟩ := hcover p hp
  calc
    weight p = (if v ∈ E p then weight p else 0) := by simp [hvp]
    _ ≤ ∑ v ∈ F, if v ∈ E p then weight p else 0 :=
      Finset.single_le_sum (f := fun v => if v ∈ E p then weight p else 0)
        (fun _ _ => Nat.zero_le _) hv

/-- Weighted cover bound with a uniform vertex-incidence capacity. -/
theorem weight_le_card_mul_capacity (P : Finset ι) (E : ι → Finset V)
    (weight : ι → ℕ) (F : Finset V) (C : ℕ)
    (hcover : ∀ p ∈ P, ∃ v ∈ F, v ∈ E p)
    (hcap : ∀ v ∈ F, ∑ p ∈ P.filter (fun p => v ∈ E p), weight p ≤ C) :
    ∑ p ∈ P, weight p ≤ F.card * C := by
  exact (weight_le_sum_incidence P E weight F hcover).trans
    (Finset.sum_le_card_nsmul _ _ _ hcap)

/-- The unweighted finite cover inequality. -/
theorem card_le_card_mul_capacity (P : Finset ι) (E : ι → Finset V)
    (F : Finset V) (C : ℕ)
    (hcover : ∀ p ∈ P, ∃ v ∈ F, v ∈ E p)
    (hcap : ∀ v ∈ F, (P.filter (fun p => v ∈ E p)).card ≤ C) :
    P.card ≤ F.card * C := by
  simpa using weight_le_card_mul_capacity P E (fun _ => 1) F C hcover
    (by simpa using hcap)

/-- At most `|F| C` members of a family of capacity `C` meet a forbidden set `F`. -/
theorem card_meeting_le (P : Finset ι) (E : ι → Finset V) (F : Finset V) (C : ℕ)
    (hcap : ∀ v ∈ F, (P.filter (fun p => v ∈ E p)).card ≤ C) :
    (P.filter (fun p => ¬ Disjoint (E p) F)).card ≤ F.card * C := by
  classical
  apply card_le_card_mul_capacity _ E F C
  · intro p hp
    obtain ⟨v, hvp, hvF⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
    exact ⟨v, hvF, hvp⟩
  · intro v hv
    apply le_trans (Finset.card_le_card ?_) (hcap v hv)
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩

/-- The basic greedy step: more than `|F| C` objects leave one avoiding `F`. -/
theorem exists_disjoint_of_card_gt (P : Finset ι) (E : ι → Finset V)
    (F : Finset V) (C : ℕ)
    (hcap : ∀ v ∈ F, (P.filter (fun p => v ∈ E p)).card ≤ C)
    (hsize : F.card * C < P.card) :
    ∃ p ∈ P, Disjoint (E p) F := by
  classical
  by_contra h
  have hall : ∀ p ∈ P, ¬ Disjoint (E p) F := by simpa using h
  have heq : P.filter (fun p => ¬ Disjoint (E p) F) = P :=
    Finset.filter_eq_self.mpr hall
  have := card_meeting_le P E F C hcap
  rw [heq] at this
  omega

/-- Greedy maximal disjoint selection. Its union is a vertex cover of the
original family, provided all its supports are nonempty. -/
theorem exists_disjoint_subfamily_cover (P : Finset ι) (E : ι → Finset V)
    (hne : ∀ p ∈ P, (E p).Nonempty) :
    ∃ M ⊆ P, (M : Set ι).PairwiseDisjoint E ∧
      ∀ p ∈ P, ∃ v ∈ M.biUnion E, v ∈ E p := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a P ha ih =>
    obtain ⟨M, hMP, hM, hcover⟩ := ih (fun p hp => hne p (Finset.mem_insert_of_mem hp))
    by_cases hdis : Disjoint (E a) (M.biUnion E)
    · refine ⟨insert a M, Finset.insert_subset_insert a hMP, ?_, ?_⟩
      · simpa only [Finset.coe_insert] using hM.insert
          (fun p hp _ => (Finset.disjoint_biUnion_right _ _ _).mp hdis p hp)
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · obtain ⟨v, hv⟩ := hne p (Finset.mem_insert_self _ _)
          exact ⟨v, Finset.mem_biUnion.mpr ⟨p, Finset.mem_insert_self _ _, hv⟩, hv⟩
        · obtain ⟨v, hv, hvp⟩ := hcover p hp
          rcases Finset.mem_biUnion.mp hv with ⟨q, hq, hvq⟩
          exact ⟨v, Finset.mem_biUnion.mpr ⟨q, Finset.mem_insert_of_mem hq, hvq⟩, hvp⟩
    · refine ⟨M, hMP.trans (Finset.subset_insert _ _), hM, ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · obtain ⟨v, hvp, hvM⟩ := Finset.not_disjoint_iff.mp hdis
        exact ⟨v, hvM, hvp⟩
      · exact hcover p hp

/-- Weighted matching/cover inequality: a disjoint subfamily of rank at most
`r` covers the total weight with cost at most `|M| r C`. -/
theorem exists_disjoint_subfamily_weight (P : Finset ι) (E : ι → Finset V)
    (weight : ι → ℕ) (r C : ℕ)
    (hne : ∀ p ∈ P, (E p).Nonempty)
    (hrank : ∀ p ∈ P, (E p).card ≤ r)
    (hcap : ∀ v, ∑ p ∈ P.filter (fun p => v ∈ E p), weight p ≤ C) :
    ∃ M ⊆ P, (M : Set ι).PairwiseDisjoint E ∧
      (∀ p ∈ P, ∃ v ∈ M.biUnion E, v ∈ E p) ∧
      ∑ p ∈ P, weight p ≤ M.card * r * C := by
  obtain ⟨M, hMP, hM, hcover⟩ := exists_disjoint_subfamily_cover P E hne
  refine ⟨M, hMP, hM, hcover, ?_⟩
  calc
    ∑ p ∈ P, weight p ≤ (M.biUnion E).card * C :=
      weight_le_card_mul_capacity P E weight _ C hcover (fun v _ => hcap v)
    _ ≤ M.card * r * C := Nat.mul_le_mul_right C
      (Finset.card_biUnion_le_card_mul M E r (fun p hp => hrank p (hMP hp)))

/-- Unweighted matching/cover inequality, retaining the actual covering set. -/
theorem exists_disjoint_subfamily_card (P : Finset ι) (E : ι → Finset V)
    (r C : ℕ) (hne : ∀ p ∈ P, (E p).Nonempty)
    (hrank : ∀ p ∈ P, (E p).card ≤ r)
    (hcap : ∀ v, (P.filter (fun p => v ∈ E p)).card ≤ C) :
    ∃ M ⊆ P, (M : Set ι).PairwiseDisjoint E ∧
      (∀ p ∈ P, ∃ v ∈ M.biUnion E, v ∈ E p) ∧
      P.card ≤ M.card * r * C := by
  simpa using exists_disjoint_subfamily_weight P E (fun _ => 1) r C hne hrank
    (by simpa using hcap)

/-- A useful threshold form: a family larger than `t r C` has a matching
of more than `t` edges. -/
theorem exists_large_disjoint_subfamily (P : Finset ι) (E : ι → Finset V)
    (r C t : ℕ) (hne : ∀ p ∈ P, (E p).Nonempty)
    (hrank : ∀ p ∈ P, (E p).card ≤ r)
    (hcap : ∀ v, (P.filter (fun p => v ∈ E p)).card ≤ C)
    (hsize : t * r * C < P.card) :
    ∃ M ⊆ P, (M : Set ι).PairwiseDisjoint E ∧ t < M.card := by
  obtain ⟨M, hMP, hM, _, hbound⟩ := exists_disjoint_subfamily_card P E r C hne hrank hcap
  refine ⟨M, hMP, hM, ?_⟩
  by_contra h
  have := Nat.mul_le_mul_right C (Nat.mul_le_mul_right r (Nat.le_of_not_gt h))
  omega

/-- Greedy simultaneous selection from several families. Each chosen support
avoids `F`, and supports chosen for different indices are disjoint. The same
object may occur in several input families; no disjointness of those families
is assumed. The slack `N r` bounds all previously reserved supports. -/
theorem exists_disjoint_representatives {κ : Type*} [Nonempty ι]
    (I : Finset κ) (P : κ → Finset ι) (E : ι → Finset V) (F : Finset V)
    (N r C : ℕ) (hI : I.card ≤ N)
    (hrank : ∀ i ∈ I, ∀ p ∈ P i, (E p).card ≤ r)
    (hcap : ∀ i ∈ I, ∀ v, ((P i).filter (fun p => v ∈ E p)).card ≤ C)
    (hsize : ∀ i ∈ I, (F.card + N * r) * C < (P i).card) :
    ∃ f : κ → ι, (∀ i ∈ I, f i ∈ P i ∧ Disjoint (E (f i)) F) ∧
      (I : Set κ).PairwiseDisjoint (fun i => E (f i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice ‹Nonempty ι›, by simp, by simp⟩
  | @insert a I ha ih =>
    have hI' : I.card ≤ N := (Finset.card_le_card (Finset.subset_insert a I)).trans hI
    obtain ⟨f, hf, hdis⟩ := ih hI'
      (fun i hi => hrank i (Finset.mem_insert_of_mem hi))
      (fun i hi => hcap i (Finset.mem_insert_of_mem hi))
      (fun i hi => hsize i (Finset.mem_insert_of_mem hi))
    have hU : (F ∪ I.biUnion (fun i => E (f i))).card ≤ F.card + N * r := by
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add_left
      exact (Finset.card_biUnion_le_card_mul I _ r (fun i hi =>
        hrank i (Finset.mem_insert_of_mem hi) (f i) (hf i hi).1)).trans
        (Nat.mul_le_mul_right r hI')
    obtain ⟨p, hp, hpdis⟩ := exists_disjoint_of_card_gt (P a) E
      (F ∪ I.biUnion (fun i => E (f i))) C
      (fun v _ => hcap a (Finset.mem_insert_self _ _) v)
      ((Nat.mul_le_mul_right C hU).trans_lt (hsize a (Finset.mem_insert_self _ _)))
    have hpF : Disjoint (E p) F := (Finset.disjoint_union_right.mp hpdis).1
    have hpI : ∀ i ∈ I, Disjoint (E p) (E (f i)) :=
      (Finset.disjoint_biUnion_right _ _ _).mp (Finset.disjoint_union_right.mp hpdis).2
    refine ⟨Function.update f a p, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using And.intro hp hpF
      · have hia : i ≠ a := by intro h; subst i; exact ha hi
        simpa [Function.update_of_ne hia] using hf i hi
    · rw [Finset.coe_insert]
      apply Set.PairwiseDisjoint.insert
      · intro i hi j hj hij
        have hia : i ≠ a := by intro h; subst i; exact ha hi
        have hja : j ≠ a := by intro h; subst j; exact ha hj
        simpa [Function.onFun, Function.update_of_ne hia, Function.update_of_ne hja]
          using hdis hi hj hij
      · intro i hi hai
        simpa [Function.update_of_ne hai.symm] using hpI i hi

/-- A mass above the contribution of `q-1` large fibers and all small fibers
forces at least `q` fibers above the small-fiber threshold. -/
theorem many_large_fibers {κ : Type*} (S : Finset κ) (f : κ → ℕ) (A B q : ℕ)
    (hbound : ∀ i ∈ S, f i ≤ A)
    (hmass : (q - 1) * A + S.card * B < ∑ i ∈ S, f i) :
    q ≤ (S.filter (fun i => B < f i)).card := by
  classical
  have hsum : ∑ i ∈ S, f i ≤ (S.filter (fun i => B < f i)).card * A + S.card * B := by
    calc
      ∑ i ∈ S, f i ≤ ∑ i ∈ S, ((if B < f i then A else 0) + B) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : B < f i
        · simpa [h] using (hbound i hi).trans (Nat.le_add_right A B)
        · simpa [h] using Nat.le_of_not_gt h
      _ = (S.filter (fun i => B < f i)).card * A + S.card * B := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp
  by_contra h
  have hcard : (S.filter (fun i => B < f i)).card ≤ q - 1 := by omega
  have hmul := Nat.mul_le_mul_right A hcard
  omega

end FiniteHypergraph

section Tuples

variable {V : Type*} (G : SimpleGraph V)

/-- A length-`l` walk, represented by its `l+1` vertices in order. -/
def IsWalkTuple {l : ℕ} (p : Fin (l + 1) → V) : Prop :=
  ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

/-- Simple paths are exactly injective adjacent vertex tuples. -/
def IsSimplePath {l : ℕ} (p : Fin (l + 1) → V) : Prop :=
  IsWalkTuple G p ∧ Function.Injective p

@[simp] theorem isWalkTuple_cons {l : ℕ} (z : V) (p : Fin (l + 1) → V) :
    IsWalkTuple G (Fin.cons z p) ↔ G.Adj z (p 0) ∧ IsWalkTuple G p := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    intro i
    simpa only [Fin.castSucc_succ, Fin.cons_succ] using h i.succ
  · rintro ⟨h0, h⟩ i
    cases i using Fin.cases with
    | zero => simpa using h0
    | succ i => simpa only [Fin.castSucc_succ, Fin.cons_succ] using h i

variable [DecidableEq V]

/-- All vertices, including both endpoints. -/
def vertices {l : ℕ} (p : Fin (l + 1) → V) : Finset V := Finset.univ.image p

/-- Vertices after the start, including the terminal vertex. -/
def tailVertices {l : ℕ} (p : Fin (l + 1) → V) : Finset V :=
  Finset.univ.image (fun i : Fin l => p i.succ)

@[simp] theorem mem_vertices {l : ℕ} (p : Fin (l + 1) → V) (w : V) :
    w ∈ vertices p ↔ ∃ i, p i = w := by simp [vertices]

@[simp] theorem mem_tailVertices {l : ℕ} (p : Fin (l + 1) → V) (w : V) :
    w ∈ tailVertices p ↔ ∃ i : Fin l, p i.succ = w := by simp [tailVertices]

theorem card_tailVertices_le {l : ℕ} (p : Fin (l + 1) → V) :
    (tailVertices p).card ≤ l := by
  simpa [tailVertices] using Finset.card_image_le (s := (Finset.univ : Finset (Fin l)))
    (f := fun i => p i.succ)

theorem card_tailVertices {l : ℕ} {p : Fin (l + 1) → V}
    (hp : Function.Injective p) : (tailVertices p).card = l := by
  have hinj : Function.Injective (fun i : Fin l => p i.succ) :=
    hp.comp (Fin.succ_injective l)
  rw [tailVertices, Finset.card_image_of_injective _ hinj]
  simp

theorem start_not_mem_tailVertices {l : ℕ} {p : Fin (l + 1) → V}
    (hp : Function.Injective p) : p 0 ∉ tailVertices p := by
  simp only [mem_tailVertices]
  rintro ⟨i, hi⟩
  exact Fin.succ_ne_zero i (hp hi)

theorem mem_tailVertices_of_ne_start {l : ℕ} {p : Fin (l + 1) → V} {w : V}
    (hne : w ≠ p 0) (hw : w ∈ vertices p) : w ∈ tailVertices p := by
  obtain ⟨i, hi⟩ := (mem_vertices p w).mp hw
  cases i using Fin.cases with
  | zero => exact (hne hi.symm).elim
  | succ i => exact (mem_tailVertices p w).mpr ⟨i, hi⟩

end Tuples

section PathCounts

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finite set of all oriented length-`l` walk tuples starting at `z`.
The recursive definition is useful for degree bounds; `mem_walksFrom` gives
its intrinsic adjacency characterization. -/
def walksFrom : (l : ℕ) → V → Finset (Fin (l + 1) → V)
  | 0, z => {fun _ => z}
  | l + 1, z => (G.neighborFinset z).biUnion fun v =>
      (walksFrom l v).image (Fin.cons z)

@[simp] theorem mem_walksFrom {l : ℕ} {z : V} {p : Fin (l + 1) → V} :
    p ∈ walksFrom G l z ↔ p 0 = z ∧ IsWalkTuple G p := by
  induction l generalizing z with
  | zero =>
    constructor
    · intro hp
      simp only [walksFrom, Finset.mem_singleton] at hp
      subst p
      exact ⟨rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨hp, _⟩
      simp only [walksFrom, Finset.mem_singleton]
      funext i
      have hi : i = 0 := by apply Fin.ext; omega
      simpa only [hi] using hp
  | succ l ih =>
    simp only [walksFrom, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset,
      Finset.mem_image, ih]
    constructor
    · rintro ⟨v, hv, q, ⟨hq0, hq⟩, rfl⟩
      exact ⟨by simp, (isWalkTuple_cons G z q).mpr ⟨hq0.symm ▸ hv, hq⟩⟩
    · rintro ⟨hp0, hp⟩
      refine ⟨p 1, ?_, Fin.tail p, ⟨rfl, ?_⟩, ?_⟩
      · simpa [hp0] using hp 0
      · intro i
        simpa only [Fin.tail, Fin.castSucc_succ] using hp i.succ
      · rw [← hp0]
        exact Fin.cons_self_tail p

/-- The finite set of all oriented simple paths of the given length and start. -/
def simplePathsFrom (l : ℕ) (z : V) : Finset (Fin (l + 1) → V) :=
  (walksFrom G l z).filter Function.Injective

@[simp] theorem mem_simplePathsFrom {l : ℕ} {z : V} {p : Fin (l + 1) → V} :
    p ∈ simplePathsFrom G l z ↔ p 0 = z ∧ IsSimplePath G p := by
  classical
  simp only [simplePathsFrom, Finset.mem_filter, mem_walksFrom, IsSimplePath]
  tauto

/-- The degree-only bound for walks from a fixed start. -/
theorem card_walksFrom_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (l : ℕ) (z : V) :
    (walksFrom G l z).card ≤ Δ ^ l := by
  induction l generalizing z with
  | zero => simp [walksFrom]
  | succ l ih =>
    calc
      (walksFrom G (l + 1) z).card ≤ (G.neighborFinset z).card * Δ ^ l :=
        Finset.card_biUnion_le_card_mul _ _ _
          (fun v _ => Finset.card_image_le.trans (ih v))
      _ ≤ Δ * Δ ^ l := Nat.mul_le_mul_right _ (hdeg z)
      _ = Δ ^ (l + 1) := (pow_succ' Δ l).symm

/-- In particular, the number of simple paths is at most `Δ^l`. -/
theorem card_simplePathsFrom_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l : ℕ) (z : V) : (simplePathsFrom G l z).card ≤ Δ ^ l := by
  classical
  exact (Finset.card_filter_le _ _).trans (card_walksFrom_le G Δ hdeg l z)

/-- Fixing any positive position saves one degree factor. This stronger
statement holds for walks, without simplicity or distinctness assumptions. -/
theorem card_walksFrom_at_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l : ℕ) (z w : V) : ∀ i : Fin l,
    ((walksFrom G l z).filter (fun p => p i.succ = w)).card ≤ Δ ^ (l - 1) := by
  induction l generalizing z with
  | zero => intro i; exact Fin.elim0 i
  | succ l ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      have hsub : (walksFrom G (l + 1) z).filter (fun p => p (0 : Fin (l + 1)).succ = w)
          ⊆ (walksFrom G l w).image (Fin.cons z) := by
        intro p hp
        obtain ⟨hp, hpw⟩ := Finset.mem_filter.mp hp
        obtain ⟨v, _, hp⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have hq0 := (mem_walksFrom G).mp hq |>.1
        have hvw : v = w := hq0.symm.trans (by simpa using hpw)
        exact Finset.mem_image.mpr ⟨q, hvw ▸ hq, rfl⟩
      simpa using (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (card_walksFrom_le G Δ hdeg l w))
    | succ i =>
      rw [walksFrom, Finset.filter_biUnion]
      simp only [Finset.filter_image, Fin.cons_succ]
      have hl : 0 < l := Nat.zero_lt_of_lt i.isLt
      calc
        _ ≤ (G.neighborFinset z).card * Δ ^ (l - 1) :=
          Finset.card_biUnion_le_card_mul _ _ _
            (fun v _ => Finset.card_image_le.trans (ih v i))
        _ ≤ Δ * Δ ^ (l - 1) := Nat.mul_le_mul_right _ (hdeg z)
        _ = Δ ^ (l + 1 - 1) := by
          rw [← pow_succ']
          congr 1
          omega

/-- Vertex-incidence capacity for the vertices after the start. Terminal
vertices are included; different paths may have the same terminal. -/
theorem card_walksFrom_tail_containing_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l : ℕ) (z w : V) :
    ((walksFrom G l z).filter (fun p => w ∈ tailVertices p)).card ≤ l * Δ ^ (l - 1) := by
  classical
  have hsub : (walksFrom G l z).filter (fun p => w ∈ tailVertices p) ⊆
      Finset.univ.biUnion (fun i : Fin l => (walksFrom G l z).filter (fun p => p i.succ = w)) := by
    intro p hp
    obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨i, hi⟩ := (mem_tailVertices p w).mp hw
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
  exact (Finset.card_le_card hsub).trans (by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ
      (fun i : Fin l => (walksFrom G l z).filter (fun p => p i.succ = w))
      (Δ ^ (l - 1)) (fun i _ => card_walksFrom_at_le G Δ hdeg l z w i))

/-- The incidence capacity inherited by an arbitrary subfamily of simple paths. -/
theorem card_pathFamily_tail_containing_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l : ℕ) (z : V) (P : Finset (Fin (l + 1) → V))
    (hP : P ⊆ simplePathsFrom G l z) (w : V) :
    (P.filter (fun p => w ∈ tailVertices p)).card ≤ l * Δ ^ (l - 1) := by
  classical
  apply le_trans (Finset.card_le_card ?_) (card_walksFrom_tail_containing_le G Δ hdeg l z w)
  intro p hp
  obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mp (hP hp) |>.1, hw⟩

/-- The certificate's fixed-vertex estimate, including the terminal position:
for `w ≠ z`, at most `l Δ^(l-1)` simple `l`-paths from `z` contain `w`. -/
theorem card_simplePathsFrom_containing_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l : ℕ) (z w : V) (hwz : w ≠ z) :
    ((simplePathsFrom G l z).filter (fun p => w ∈ vertices p)).card ≤ l * Δ ^ (l - 1) := by
  classical
  apply le_trans (Finset.card_le_card ?_)
    (card_pathFamily_tail_containing_le G Δ hdeg l z _ (Finset.Subset.refl _) w)
  intro p hp
  obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hp, mem_tailVertices_of_ne_start ?_ hw⟩
  simpa [(mem_simplePathsFrom G).mp hp |>.1] using hwz

/-- A path subfamily has a path avoiding any forbidden set whose collision
budget is smaller than the family. Only vertices after the start are tested. -/
theorem exists_path_avoiding (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l : ℕ) (z : V) (P : Finset (Fin (l + 1) → V))
    (hP : P ⊆ simplePathsFrom G l z) (F : Finset V)
    (hsize : F.card * (l * Δ ^ (l - 1)) < P.card) :
    ∃ p ∈ P, Disjoint (tailVertices p) F := by
  classical
  exact exists_disjoint_of_card_gt P tailVertices F _
    (fun v _ => card_pathFamily_tail_containing_le G Δ hdeg l z P hP v) hsize

/-- A disjoint family of positive-length paths, with intersections allowed
only at their common start. -/
theorem exists_large_path_matching (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l : ℕ) (hl : 0 < l) (z : V) (P : Finset (Fin (l + 1) → V))
    (hP : P ⊆ simplePathsFrom G l z) (t : ℕ)
    (hsize : t * l * (l * Δ ^ (l - 1)) < P.card) :
    ∃ M ⊆ P, (M : Set (Fin (l + 1) → V)).PairwiseDisjoint tailVertices ∧ t < M.card := by
  classical
  apply exists_large_disjoint_subfamily P tailVertices l (l * Δ ^ (l - 1)) t
    ?_ (fun p _ => card_tailVertices_le p)
    (fun v => card_pathFamily_tail_containing_le G Δ hdeg l z P hP v) hsize
  intro p hp
  apply Finset.card_pos.mp
  rw [card_tailVertices ((mem_simplePathsFrom G).mp (hP hp)).2.2]
  exact hl

/-- Deleting the first vertex of a simple path gives a simple path. -/
theorem tail_mem_simplePathsFrom {l : ℕ} {b : V} {p : Fin (l + 2) → V}
    (hp : p ∈ simplePathsFrom G (l + 1) b) :
    Fin.tail p ∈ simplePathsFrom G l (p 1) := by
  obtain ⟨_, hadj, hinj⟩ := (mem_simplePathsFrom G).mp hp
  apply (mem_simplePathsFrom G).mpr
  refine ⟨rfl, ?_, hinj.comp (Fin.succ_injective (l + 1))⟩
  intro i
  simpa only [Fin.tail, Fin.castSucc_succ] using hadj i.succ

/-- The deleted start is absent from the entire tail, including its terminal. -/
theorem start_not_mem_vertices_tail {l : ℕ} {b : V} {p : Fin (l + 2) → V}
    (hp : p ∈ simplePathsFrom G (l + 1) b) : b ∉ vertices (Fin.tail p) := by
  obtain ⟨hp0, _, hinj⟩ := (mem_simplePathsFrom G).mp hp
  simp only [mem_vertices]
  rintro ⟨i, hi⟩
  exact Fin.succ_ne_zero i (hinj (hi.trans hp0.symm))

/-- Tails in the part with first neighbor `z`. Membership remembers that the
full path, with `b` prepended, belongs to the original family. -/
def legFamily (l : ℕ) (b : V) (P : Finset (Fin (l + 2) → V))
    (z : V) : Finset (Fin (l + 1) → V) :=
  (simplePathsFrom G l z).filter (fun p => Fin.cons b p ∈ P)

@[simp] theorem mem_legFamily {l : ℕ} {b z : V} {P : Finset (Fin (l + 2) → V)}
    {p : Fin (l + 1) → V} : p ∈ legFamily G l b P z ↔
    p ∈ simplePathsFrom G l z ∧ Fin.cons b p ∈ P := by
  classical
  simp [legFamily]

/-- Partitioning by the first neighbor, with tails retained as distinct tuples. -/
theorem card_le_sum_legFamily (l : ℕ) (b : V) (P : Finset (Fin (l + 2) → V))
    (hP : P ⊆ simplePathsFrom G (l + 1) b) :
    P.card ≤ ∑ z ∈ G.neighborFinset b, (legFamily G l b P z).card := by
  classical
  have hsub : P ⊆ (G.neighborFinset b).biUnion
      (fun z => (legFamily G l b P z).image (Fin.cons b)) := by
    intro p hp
    have hp0 := ((mem_simplePathsFrom G).mp (hP hp)).1
    have hcons : Fin.cons b (Fin.tail p) = p := by
      rw [← hp0]
      exact Fin.cons_self_tail p
    refine Finset.mem_biUnion.mpr ⟨p 1, ?_, Finset.mem_image.mpr ⟨Fin.tail p, ?_, hcons⟩⟩
    · apply (G.mem_neighborFinset b _).mpr
      simpa [hp0] using ((mem_simplePathsFrom G).mp (hP hp)).2.1 0
    · apply (mem_legFamily G).mpr
      exact ⟨tail_mem_simplePathsFrom G (hP hp), hcons ▸ hp⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))

/-- The large-part step in the degree-only fan argument. Here `l` is the leg
length, so the original paths have length `l+1`. -/
theorem exists_fan_centers (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l q : ℕ) (hl : 0 < l) (b : V) (P : Finset (Fin (l + 2) → V))
    (hP : P ⊆ simplePathsFrom G (l + 1) b)
    (hsize : (q - 1 + l * (q + l * q ^ 2)) * Δ ^ l < P.card) :
    ∃ S ⊆ G.neighborFinset b, S.card = q ∧
      ∀ z ∈ S, (l * (q + l * q ^ 2)) * Δ ^ (l - 1) < (legFamily G l b P z).card := by
  classical
  let D := l * (q + l * q ^ 2)
  have hpow : Δ * Δ ^ (l - 1) = Δ ^ l := by
    rw [← pow_succ']
    congr 1
    omega
  have hbudget : (q - 1) * Δ ^ l + (G.neighborFinset b).card * (D * Δ ^ (l - 1)) ≤
      (q - 1 + D) * Δ ^ l := by
    calc
      _ ≤ (q - 1) * Δ ^ l + Δ * (D * Δ ^ (l - 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (hdeg b)) _
      _ = (q - 1) * Δ ^ l + D * (Δ * Δ ^ (l - 1)) := by ring
      _ = (q - 1 + D) * Δ ^ l := by rw [hpow]; ring
  have hlarge := many_large_fibers (G.neighborFinset b)
    (fun z => (legFamily G l b P z).card) (Δ ^ l) (D * Δ ^ (l - 1)) q
    (fun z _ => (Finset.card_filter_le _ _).trans (card_simplePathsFrom_le G Δ hdeg l z))
    (hbudget.trans_lt (hsize.trans_le (card_le_sum_legFamily G l b P hP)))
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hlarge
  exact ⟨S, fun z hz => (Finset.mem_filter.mp (hS hz)).1, hcard,
    fun z hz => (Finset.mem_filter.mp (hS hz)).2⟩

/-- An explicit fan certificate. Each center has `q` legs of length `l`.
All full paths are members of the input family. The supports after the centers
are globally disjoint and avoid every center; the full legs avoid the root.
In particular the terminal map on the `q²` slots is injective. -/
structure DegreeFan (l q : ℕ) (b : V) (P : Finset (Fin (l + 2) → V)) where
  centers : Finset V
  card_centers : centers.card = q
  centers_adj : ∀ z ∈ centers, G.Adj b z
  leg : centers → Fin q → Fin (l + 1) → V
  leg_mem : ∀ (z : centers) i, leg z i ∈ simplePathsFrom G l (z : V)
  full_mem : ∀ z i, Fin.cons b (leg z i) ∈ P
  avoids_root : ∀ z i, b ∉ vertices (leg z i)
  avoids_centers : ∀ z i, Disjoint (tailVertices (leg z i)) centers
  disjoint_tails : Pairwise fun a a' : centers × Fin q =>
    Disjoint (tailVertices (leg a.1 a.2)) (tailVertices (leg a'.1 a'.2))
  distinct_terminals : Function.Injective
    (fun a : centers × Fin q => leg a.1 a.2 (Fin.last l))

/-- Degree-only fan lemma with exactly the coefficient in Section 2.2 of the
certificate (put `h = l+1`). No condition on the input terminal multiplicities
is needed, and `Δ = 0` is allowed as well. -/
theorem exists_degree_fan (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l q : ℕ) (hl : 0 < l) (b : V) (P : Finset (Fin (l + 2) → V))
    (hP : P ⊆ simplePathsFrom G (l + 1) b)
    (hsize : (q - 1 + l * (q + l * q ^ 2)) * Δ ^ l < P.card) :
    Nonempty (DegreeFan G l q b P) := by
  classical
  obtain ⟨S, hS, hcard, hlarge⟩ := exists_fan_centers G Δ hdeg l q hl b P hP hsize
  let : Nonempty (Fin (l + 1) → V) := ⟨fun _ => b⟩
  obtain ⟨f, hf, hdis⟩ := exists_disjoint_representatives
    (Finset.univ : Finset (S × Fin q)) (fun a => legFamily G l b P a.1)
    tailVertices S (q ^ 2) l (l * Δ ^ (l - 1))
    (by simp [hcard, pow_two])
    (fun _ _ p _ => card_tailVertices_le p)
    (fun a _ v => card_pathFamily_tail_containing_le G Δ hdeg l a.1 _
      (Finset.filter_subset _ _) v)
    (fun a _ => by
      calc
        (S.card + q ^ 2 * l) * (l * Δ ^ (l - 1)) =
            (l * (q + l * q ^ 2)) * Δ ^ (l - 1) := by rw [hcard]; ring
        _ < (legFamily G l b P a.1).card := hlarge a.1 a.1.property)
  have hmem (a : S × Fin q) := (mem_legFamily G).mp (hf a (Finset.mem_univ _)).1
  have hpair : Pairwise fun a a' : S × Fin q =>
      Disjoint (tailVertices (f a)) (tailVertices (f a')) :=
    fun a a' h => hdis (Finset.mem_univ a) (Finset.mem_univ a') h
  have hlast (p : Fin (l + 1) → V) : p (Fin.last l) ∈ tailVertices p := by
    apply (mem_tailVertices p _).mpr
    refine ⟨⟨l - 1, by omega⟩, ?_⟩
    congr 1
    apply Fin.ext
    simp
    omega
  refine ⟨{
    centers := S
    card_centers := hcard
    centers_adj := fun z hz => (G.mem_neighborFinset b z).mp (hS hz)
    leg := fun z i => f (z, i)
    leg_mem := fun z i => (hmem (z, i)).1
    full_mem := fun z i => (hmem (z, i)).2
    avoids_root := ?_
    avoids_centers := fun z i => (hf (z, i) (Finset.mem_univ _)).2
    disjoint_tails := hpair
    distinct_terminals := ?_
  }⟩
  · intro z i
    have := start_not_mem_vertices_tail G (hP (hmem (z, i)).2)
    simpa using this
  · intro a a' heq
    by_contra hne
    change f a (Fin.last l) = f a' (Fin.last l) at heq
    exact Finset.disjoint_left.mp (hpair hne) (hlast (f a))
      (by rw [heq]; exact hlast (f a'))

/-- A fan inherits any terminal palette imposed on its original full paths. -/
theorem DegreeFan.terminal_mem {l q : ℕ} {b : V} {P : Finset (Fin (l + 2) → V)}
    (fan : DegreeFan G l q b P) (Y : Finset V)
    (hY : ∀ p ∈ P, p (Fin.last (l + 1)) ∈ Y) (z : fan.centers) (i : Fin q) :
    fan.leg z i (Fin.last l) ∈ Y := by
  simpa using hY _ (fan.full_mem z i)

end PathCounts

end PathCounting
