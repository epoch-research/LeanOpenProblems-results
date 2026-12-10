import Submission.Proof.CoreGlobal
import Submission.Proof.CoreNumerics

/-! R97 §4: disjoint actual subset-cores and a context-multiplicity-free incidence bill.
This module is still a weighted set theorem; graph realization is separate. -/
open Finset
open scoped BigOperators

namespace TripleCore
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Finset (Finset V)} {w : Finset V → ℝ} {R : ℕ} {μ : ℝ}

/-- A candidate is a triple contained in an occurring set, not a literal context. -/
def GoodCore (F : Finset (Finset V)) (w : Finset V → ℝ) (R : ℕ) (μ : ℝ)
    (x : V) (T : Finset V) : Prop :=
  T.card = 3 ∧ x ∈ T ∧ (∃ C ∈ F, T ⊆ C) ∧
    load F w x - coreMass F w T ≤ 4 * multiplicity R * localEnergy F w x / load F w x ∧
    3 * μ / 4 ≤ coreMass F w T

/-- Existence is derived from the dominant-triple theorem, not assumed as model data. -/
theorem exists_goodCore (hw : ∀ C ∈ F, 0 ≤ w C) (hR : 3 ≤ R)
    (hr : ∀ C ∈ F, C.card ≤ R) (hμ : 0 < μ) {x : V}
    (hx : x ∈ goodVertices F w R μ) : ∃ T, GoodCore F w R μ x T := by
  obtain ⟨hdl, hdu, hE⟩ := mem_goodVertices.mp hx
  have hrr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hmm : (1 : ℝ) ≤ multiplicity R := by exact_mod_cast multiplicity_one_le hR
  have hd : 0 < load F w x := by linarith
  have hs := good_energy_threshold hμ hrr hmm hdl hE
  obtain ⟨T, hT, hxT, hactual, hb⟩ := dominant_triple
    (F := containing F {x}) (w := w) (fun C hC => hw C (mem_containing.mp hC).1)
    (fun C hC => singleton_subset_iff.mp (mem_containing.mp hC).2) hR
    (fun C hC => hr C (mem_containing.mp hC).1) hd hs
  change load F w x - coreMass (containing F {x}) w T ≤
    4 * multiplicity R * localEnergy F w x / load F w x at hb
  rw [coreMass_local hxT] at hb
  refine ⟨T, hT, hxT, ?_, hb, ?_⟩
  · obtain ⟨C, hC, ht⟩ := hactual
    exact ⟨C, (mem_containing.mp hC).1, ht⟩
  · exact good_core_heavy hμ hrr hmm hdl (localEnergy_nonneg hw x) hE hb

/-- Simultaneous choice, with the empty set at nongood vertices. -/
theorem exists_goodCore_choice (hw : ∀ C ∈ F, 0 ≤ w C) (hR : 3 ≤ R)
    (hr : ∀ C ∈ F, C.card ≤ R) (hμ : 0 < μ) :
    ∃ τ : V → Finset V, ∀ x ∈ goodVertices F w R μ, GoodCore F w R μ x (τ x) := by
  classical
  have he : ∀ x : V, ∃ T : Finset V, x ∈ goodVertices F w R μ → GoodCore F w R μ x T := by
    intro x
    by_cases hx : x ∈ goodVertices F w R μ
    · obtain ⟨T, ht⟩ := exists_goodCore hw hR hr hμ hx
      exact ⟨T, fun _ => ht⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  exact ⟨fun x => Classical.choose (he x), fun x => Classical.choose_spec (he x)⟩

/-- Any two heavy actual triples overlapping at a good vertex agree. -/
theorem good_overlap_eq (hw : ∀ C ∈ F, 0 ≤ w C) (hR : 3 ≤ R) (hμ : 0 < μ)
    {T U : Finset V} {z : V} (hT : T.card = 3) (hU : U.card = 3)
    (hTa : 3 * μ / 4 ≤ coreMass F w T) (hUa : 3 * μ / 4 ≤ coreMass F w U)
    (hz : z ∈ goodVertices F w R μ) (hzT : z ∈ T) (hzU : z ∈ U) : T = U := by
  by_contra hne
  have hbig := four_le_union_of_distinct_triples hT hU hne
  have hsq := large_core_sq_le_localEnergy hw (mem_union_left U hzT) hbig
  have hu := coreMass_union_lower hw hzT hzU
  have hrr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hmm : (1 : ℝ) ≤ multiplicity R := by exact_mod_cast multiplicity_one_le hR
  exact good_overlap_contradiction hμ hrr hmm (mem_goodVertices.mp hz).2.1 hTa hUa hu hsq
    (mem_goodVertices.mp hz).2.2

/-- Retain all distinct candidate triples whose vertices are all good. -/
def selected (G : Finset V) (τ : V → Finset V) : Finset (Finset V) :=
  (G.filter (fun x => τ x ⊆ G)).image τ

def covered (P : Finset (Finset V)) : Finset V := P.biUnion id

def uncovered (P : Finset (Finset V)) : Finset V := univ \ covered P

/-- Unmatched incidence load, before any graph interpretation. -/
noncomputable def badLoad (F : Finset (Finset V)) (w : Finset V → ℝ)
    (P : Finset (Finset V)) : ℝ :=
  (∑ x ∈ uncovered P, load F w x) +
    ∑ T ∈ P, ∑ x ∈ T, (load F w x - coreMass F w T)

omit [Fintype V] in
@[simp] theorem mem_covered {P : Finset (Finset V)} {x : V} :
    x ∈ covered P ↔ ∃ T ∈ P, x ∈ T := by simp [covered]

omit [Fintype V] in
theorem selected_subset (G : Finset V) (τ : V → Finset V) {T : Finset V}
    (hT : T ∈ selected G τ) : T ⊆ G := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hT
  exact (mem_filter.mp hx).2

omit [Fintype V] in
theorem covered_selected_subset (G : Finset V) (τ : V → Finset V) :
    covered (selected G τ) ⊆ G := by
  intro x hx
  obtain ⟨T, hT, hxT⟩ := mem_covered.mp hx
  exact selected_subset G τ hT hxT

theorem selected_core_property {τ : V → Finset V}
    (hτ : ∀ x ∈ goodVertices F w R μ, GoodCore F w R μ x (τ x))
    {T : Finset V} (hT : T ∈ selected (goodVertices F w R μ) τ) :
    T.card = 3 ∧ (∃ C ∈ F, T ⊆ C) ∧ 3 * μ / 4 ≤ coreMass F w T := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hT
  have hp := hτ x (mem_filter.mp hx).1
  exact ⟨hp.1, hp.2.2.1, hp.2.2.2.2⟩

theorem selected_pairwise_disjoint (hw : ∀ C ∈ F, 0 ≤ w C) (hR : 3 ≤ R) (hμ : 0 < μ)
    {τ : V → Finset V} (hτ : ∀ x ∈ goodVertices F w R μ, GoodCore F w R μ x (τ x)) :
    (selected (goodVertices F w R μ) τ : Set (Finset V)).PairwiseDisjoint id := by
  intro T hT U hU hne
  apply disjoint_left.mpr
  intro z hzT hzU
  obtain ⟨hTc, _, hTa⟩ := selected_core_property hτ hT
  obtain ⟨hUc, _, hUa⟩ := selected_core_property hτ hU
  exact hne (good_overlap_eq hw hR hμ hTc hUc hTa hUa
    (selected_subset _ _ hT hzT) hzT hzU)

/-- Each selected vertex has its own dominant-core estimate, not just the seed's. -/
theorem selected_vertex_core (hw : ∀ C ∈ F, 0 ≤ w C) (hR : 3 ≤ R) (hμ : 0 < μ)
    {τ : V → Finset V} (hτ : ∀ x ∈ goodVertices F w R μ, GoodCore F w R μ x (τ x))
    {T : Finset V} (hT : T ∈ selected (goodVertices F w R μ) τ) {x : V} (hxT : x ∈ T) :
    GoodCore F w R μ x T := by
  have hx := selected_subset _ _ hT hxT
  have hp := hτ x hx
  obtain ⟨hTc, _, hTa⟩ := selected_core_property hτ hT
  have he : T = τ x := good_overlap_eq hw hR hμ hTc hp.1 hTa hp.2.2.2.2 hx hxT hp.2.1
  exact he ▸ hp

/-- Good uncovered vertices have a petal outside the good set. -/
theorem uncovered_meets_bad {τ : V → Finset V}
    (hτ : ∀ x ∈ goodVertices F w R μ, GoodCore F w R μ x (τ x))
    {x : V} (hx : x ∈ goodVertices F w R μ \ covered (selected (goodVertices F w R μ) τ)) :
    (τ x ∩ (univ \ goodVertices F w R μ)).Nonempty := by
  have hxg := (mem_sdiff.mp hx).1
  have hxp := (hτ x hxg).2.1
  have hn : ¬ τ x ⊆ goodVertices F w R μ := by
    intro ht
    apply (mem_sdiff.mp hx).2
    exact mem_covered.mpr ⟨τ x, mem_image.mpr ⟨x, mem_filter.mpr ⟨hxg, ht⟩, rfl⟩, hxp⟩
  obtain ⟨z, hz, hzg⟩ := not_subset.mp hn
  exact ⟨z, mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨mem_univ _, hzg⟩⟩⟩

/-- Original-vertex load of the bad set, with the exact §4 constants. -/
theorem bad_vertex_load_bound (hw : ∀ C ∈ F, 0 ≤ w C) (hR : 3 ≤ R)
    (hr : ∀ C ∈ F, C.card ≤ R) (hμ : 0 < μ) :
    (∑ x ∈ univ \ goodVertices F w R μ, load F w x) ≤
      (72 * variance F w μ + 27 * (R : ℝ)^2 * (multiplicity R : ℝ)^2 * unsignedEnergy F w) / μ := by
  have hrr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hmm : (1 : ℝ) ≤ multiplicity R := by exact_mod_cast multiplicity_one_le hR
  have hpt (x : V) (hx : x ∈ univ \ goodVertices F w R μ) :
      load F w x * μ ≤ 72 * (load F w x - μ)^2 +
        27 * R * (multiplicity R : ℝ)^2 * localEnergy F w x := by
    have he0 := localEnergy_nonneg hw x
    have hcoef : 0 ≤ 27 * (R : ℝ) * (multiplicity R : ℝ)^2 := by positivity
    by_cases hn : 7 * μ / 8 ≤ load F w x ∧ load F w x ≤ 9 * μ / 8
    · have he : μ^2 / (24 * R * (multiplicity R : ℝ)^2) < localEnergy F w x := by
        by_contra h
        exact (mem_sdiff.mp hx).2 (mem_goodVertices.mpr ⟨hn.1, hn.2, le_of_not_gt h⟩)
      have he' := energy_exception hμ hrr hmm hn.2 he
      nlinarith [sq_nonneg (load F w x - μ)]
    · have hdeg := degree_exception hμ (show load F w x < 7 * μ / 8 ∨ 9 * μ / 8 < load F w x from by
        by_cases hl : 7 * μ / 8 ≤ load F w x
        · exact Or.inr (lt_of_not_ge (fun hu => hn ⟨hl, hu⟩))
        · exact Or.inl (lt_of_not_ge hl))
      nlinarith [mul_nonneg hcoef he0]
  have hs : (∑ x ∈ univ \ goodVertices F w R μ, load F w x) * μ ≤
      72 * variance F w μ + 27 * R * (multiplicity R : ℝ)^2 * ∑ x : V, localEnergy F w x := by
    rw [sum_mul]
    calc
      _ ≤ ∑ x ∈ univ \ goodVertices F w R μ,
          (72 * (load F w x - μ)^2 + 27 * R * (multiplicity R : ℝ)^2 * localEnergy F w x) :=
        sum_le_sum hpt
      _ ≤ ∑ x : V,
          (72 * (load F w x - μ)^2 + 27 * R * (multiplicity R : ℝ)^2 * localEnergy F w x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun x _ _ => by have := localEnergy_nonneg hw x; positivity)
      _ = _ := by simp only [sum_add_distrib, ← mul_sum, variance]
  apply (le_div_iff₀ hμ).mpr
  have he := mul_le_mul_of_nonneg_left (sum_localEnergy_le hw hr)
    (show 0 ≤ 27 * (R : ℝ) * (multiplicity R : ℝ)^2 by positivity)
  nlinarith

/-- The selected-vertex part of the incidence bill. -/
theorem selected_deficit_bound (hw : ∀ C ∈ F, 0 ≤ w C) (hR : 3 ≤ R)
    (hr : ∀ C ∈ F, C.card ≤ R) (hμ : 0 < μ) {τ : V → Finset V}
    (hτ : ∀ x ∈ goodVertices F w R μ, GoodCore F w R μ x (τ x)) :
    (∑ T ∈ selected (goodVertices F w R μ) τ, ∑ x ∈ T,
      (load F w x - coreMass F w T)) ≤ 5 * R * multiplicity R * unsignedEnergy F w / μ := by
  let P := selected (goodVertices F w R μ) τ
  have hdis := selected_pairwise_disjoint hw hR hμ hτ
  have hcoef : 0 ≤ 5 * (multiplicity R : ℝ) / μ := by positivity
  calc
    _ ≤ ∑ T ∈ P, ∑ x ∈ T, (5 * multiplicity R / μ) * localEnergy F w x := by
      apply sum_le_sum
      intro T hT
      apply sum_le_sum
      intro x hx
      have hp := selected_vertex_core hw hR hμ hτ hT hx
      have hgood := selected_subset _ _ hT hx
      have hb := deficit_five hμ (Nat.cast_nonneg (multiplicity R)) (localEnergy_nonneg hw x)
        (mem_goodVertices.mp hgood).1 hp.2.2.2.1
      simpa only [div_mul_eq_mul_div] using hb
    _ = ∑ x ∈ covered P, (5 * multiplicity R / μ) * localEnergy F w x :=
      (sum_biUnion hdis).symm
    _ ≤ ∑ x : V, (5 * multiplicity R / μ) * localEnergy F w x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => mul_nonneg hcoef (localEnergy_nonneg hw x))
    _ = (5 * multiplicity R / μ) * ∑ x : V, localEnergy F w x := (mul_sum ..).symm
    _ ≤ (5 * multiplicity R / μ) * (R * unsignedEnergy F w) :=
      mul_le_mul_of_nonneg_left (sum_localEnergy_le hw hr) hcoef
    _ = _ := by ring

/-- The uncovered good-vertex load costs only 3R/2 times bad-vertex load. -/
theorem uncovered_good_load_bound (hw : ∀ C ∈ F, 0 ≤ w C)
    (hr : ∀ C ∈ F, C.card ≤ R) {τ : V → Finset V}
    (hτ : ∀ x ∈ goodVertices F w R μ, GoodCore F w R μ x (τ x)) :
    (∑ x ∈ goodVertices F w R μ \ covered (selected (goodVertices F w R μ) τ), load F w x) ≤
      (3 * (R : ℝ) / 2) * ∑ z ∈ univ \ goodVertices F w R μ, load F w z := by
  let W := goodVertices F w R μ \ covered (selected (goodVertices F w R μ) τ)
  have hc := petal_incidence_charge hw hr W (univ \ goodVertices F w R μ) τ
    (fun x hx => (hτ x (mem_sdiff.mp hx).1).2.1) (fun _ hx => uncovered_meets_bad hτ hx)
  calc
    _ ≤ ∑ x ∈ W, (3 / 2 : ℝ) * coreMass F w (τ x) := by
      apply sum_le_sum
      intro x hx
      have hg := (mem_sdiff.mp hx).1
      have hh := (hτ x hg).2.2.2.2
      have hd := (mem_goodVertices.mp hg).2.1
      linarith
    _ = (3 / 2 : ℝ) * ∑ x ∈ W, coreMass F w (τ x) := (mul_sum ..).symm
    _ ≤ (3 / 2 : ℝ) * (R * ∑ z ∈ univ \ goodVertices F w R μ, load F w z) := by linarith
    _ = _ := by ring

/-- The exact unmatched-incidence identity for disjoint triples. -/
theorem badLoad_identity {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    badLoad F w P = (∑ x : V, load F w x) - 3 * ∑ T ∈ P, coreMass F w T := by
  have hs := sum_sdiff (subset_univ (covered P)) (f := load F w)
  have hcov : (∑ x ∈ covered P, load F w x) = ∑ T ∈ P, ∑ x ∈ T, load F w x := sum_biUnion hdis
  have hdef : (∑ T ∈ P, ∑ x ∈ T, (load F w x - coreMass F w T)) =
      (∑ T ∈ P, ∑ x ∈ T, load F w x) - 3 * ∑ T ∈ P, coreMass F w T := by
    simp_rw [sum_sub_distrib]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro T hT
    simp [hthree T hT]
  rw [badLoad, hdef]
  change (∑ x ∈ univ \ covered P, load F w x) + _ = _
  rw [hcov] at hs
  linarith

/-- Full multiplicity-free weighted set-selection theorem, with explicit constants. -/
theorem exists_disjoint_cores (hw : ∀ C ∈ F, 0 ≤ w C) (hR : 3 ≤ R)
    (hr : ∀ C ∈ F, C.card ≤ R) (hμ : 0 < μ) :
    ∃ P : Finset (Finset V),
      (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ T ∈ P, T.card = 3 ∧ (∃ C ∈ F, T ⊆ C)) ∧
      covered P ⊆ goodVertices F w R μ ∧
      badLoad F w P ≤ (incidenceA R * variance F w μ + incidenceB R * unsignedEnergy F w) / μ := by
  classical
  obtain ⟨τ, hτ⟩ := exists_goodCore_choice hw hR hr hμ
  let G := goodVertices F w R μ
  let P := selected G τ
  refine ⟨P, selected_pairwise_disjoint hw hR hμ hτ, ?_, covered_selected_subset G τ, ?_⟩
  · intro T hT
    have hp := selected_core_property hτ hT
    exact ⟨hp.1, hp.2.1⟩
  · have hU : uncovered P = (univ \ G) ∪ (G \ covered P) := by
      ext x
      simp only [uncovered, mem_sdiff, mem_univ, true_and, mem_union]
      have hcov := covered_selected_subset G τ
      constructor
      · intro hx
        by_cases hg : x ∈ G
        · exact Or.inr ⟨hg, hx⟩
        · exact Or.inl hg
      · rintro (hg | ⟨_, hx⟩)
        · exact fun hx => hg (hcov hx)
        · exact hx
    have hdis : Disjoint (univ \ G) (G \ covered P) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
    have hbad := bad_vertex_load_bound hw hR hr hμ
    have hW := uncovered_good_load_bound hw hr hτ
    have hdef := selected_deficit_bound hw hR hr hμ hτ
    rw [badLoad, hU, sum_union hdis]
    have hcoeff : 0 ≤ 1 + 3 * (R : ℝ) / 2 := by positivity
    have hb' := mul_le_mul_of_nonneg_left hbad hcoeff
    change (∑ x ∈ univ \ G, load F w x) + (∑ x ∈ G \ covered P, load F w x) + _ ≤ _
    have halg : (1 + 3 * (R : ℝ) / 2) *
        ((72 * variance F w μ + 27 * (R : ℝ)^2 * (multiplicity R : ℝ)^2 * unsignedEnergy F w) / μ) +
        5 * R * multiplicity R * unsignedEnergy F w / μ =
        (incidenceA R * variance F w μ + incidenceB R * unsignedEnergy F w) / μ := by
      unfold incidenceA incidenceB
      ring
    rw [← halg]
    change (∑ x ∈ G \ covered P, load F w x) ≤ _ at hW
    change (∑ T ∈ P, ∑ x ∈ T, (load F w x - coreMass F w T)) ≤ _ at hdef
    change (1 + 3 * (R : ℝ) / 2) * (∑ x ∈ univ \ G, load F w x) ≤ _ at hb'
    nlinarith

end TripleCore
