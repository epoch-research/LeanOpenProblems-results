import FormalConjecturesUtil

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Oriented dependent random choice

A dense relation `R h z` on a finite type contains any prescribed finite incidence pattern
of point degree at most three. Point and line labels are placed injectively and disjointly
in the *same* type; neither symmetry nor looplessness of `R` is assumed.

`exists_placements` takes finite sets of required lines; `exists_sum_embedding` takes an
incidence predicate and returns a single embedding of points plus lines. Both require
`n ^ 5 * densityCoeff p ℓ < (edgeCount R) ^ 3`, where `densityCoeff p ℓ = (p + ℓ + 1) ^ 3 + ℓ`.

We count ordered samples of three hubs with replacement, but delete one line per bad
*unordered* triple. All estimates are in `ℕ`, with no division by the host size.
-/

namespace Route713.DRC

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] (R : V → V → Prop)

/-- Number of ordered arcs, counting `(h,z)` precisely when `R h z`. -/
noncomputable def edgeCount : ℕ := (univ.filter fun hz : V × V => R hz.1 hz.2).card

/-- Rewrite the classical count using the caller's decidability instance. -/
theorem edgeCount_eq_card_filter [DecidableRel R] :
    edgeCount R = (univ.filter fun hz : V × V => R hz.1 hz.2).card := by
  apply congrArg Finset.card
  ext hz
  simp

/-- The hubs which send an arc to every member of `T`. -/
noncomputable def commonHubs (T : Finset V) : Finset V :=
  univ.filter fun h => ∀ z ∈ T, R h z

@[simp] theorem mem_commonHubs {T : Finset V} {h : V} :
    h ∈ commonHubs R T ↔ ∀ z ∈ T, R h z := by simp [commonHubs]

private theorem commonHubs_antitone {T U : Finset V} (hTU : T ⊆ U) :
    commonHubs R U ⊆ commonHubs R T := fun _ h =>
  (mem_commonHubs R).2 fun z hz => (mem_commonHubs R).1 h z (hTU hz)

/-- Row-count form for a lower bound coming from the number of lines at each hub. -/
theorem edgeCount_eq_sum_rows [DecidableRel R] :
    edgeCount R = ∑ h, (univ.filter (R h)).card := by
  rw [edgeCount_eq_card_filter R]
  simp only [card_filter, Fintype.sum_prod_type]

private theorem edgeCount_eq_sum_columns : edgeCount R = ∑ z, (commonHubs R {z}).card := by
  simp only [edgeCount, commonHubs, mem_singleton, forall_eq, card_filter, Fintype.sum_prod_type_right]

/-- The common targets of the ordered sample `a`; its three entries need not be distinct. -/
private noncomputable def targets (a : Fin 3 → V) : Finset V :=
  univ.filter fun z => ∀ j, R (a j) z

private theorem mem_targets {a : Fin 3 → V} {z : V} :
    z ∈ targets R a ↔ ∀ j, R (a j) z := by simp [targets]

/-- The number of samples seeing all of `T` is the cube of its number of common hubs. -/
private theorem card_samples (T : Finset V) :
    (univ.filter fun a : Fin 3 → V => T ⊆ targets R a).card = (commonHubs R T).card ^ 3 := by
  rw [← Fintype.card_piFinset_const]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_commonHubs]
  exact ⟨fun h j z hz => (mem_targets R).1 (h hz) j,
    fun h z hz => (mem_targets R).2 (fun j => h j z hz)⟩

/-- Count the common targets by columns, then apply the power-sum inequality. -/
private theorem cube_le_sample_mass :
    edgeCount R ^ 3 ≤ Fintype.card V ^ 2 * ∑ a, (targets R a).card := by
  have hm : (∑ a, (targets R a).card) = ∑ z, (commonHubs R {z}).card ^ 3 := calc
    _ = ∑ z, (univ.filter fun a : Fin 3 → V => ∀ j, R (a j) z).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (a : Fin 3 → V) z => ∀ j, R (a j) z)
    _ = _ := sum_congr rfl fun z _ => by
      simpa only [singleton_subset_iff, mem_targets] using card_samples R {z}
  rw [hm, edgeCount_eq_sum_columns]
  exact pow_sum_le_card_mul_sum_pow (fun _ _ => Nat.zero_le _) 2

/-- Three-element sets of lines having fewer than `k` common hubs. -/
private noncomputable def badTriples (k : ℕ) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard 3).filter fun T => (commonHubs R T).card < k

/-- Bad triples wholly contained in this sample's targets. -/
private noncomputable def present (k : ℕ) (a : Fin 3 → V) : Finset (Finset V) :=
  (badTriples R k).filter fun T => T ⊆ targets R a

private theorem mem_present {k : ℕ} {a : Fin 3 → V} {T : Finset V} :
    T ∈ present R k a ↔ T.card = 3 ∧ (commonHubs R T).card < k ∧ T ⊆ targets R a := by
  simp [present, badTriples, and_assoc]

/-- In total there are at most `n³ k³` bad-triple occurrences across all samples. -/
private theorem sum_present_le (k : ℕ) :
    (∑ a, (present R k a).card) ≤ Fintype.card V ^ 3 * k ^ 3 := calc
  _ = ∑ T ∈ badTriples R k, (univ.filter fun a : Fin 3 → V => T ⊆ targets R a).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a T => T ⊆ targets R a)
  _ = ∑ T ∈ badTriples R k, (commonHubs R T).card ^ 3 := sum_congr rfl fun T _ => card_samples R T
  _ ≤ ∑ _T ∈ badTriples R k, k ^ 3 := sum_le_sum fun _ hT =>
    Nat.pow_le_pow_left (le_of_lt (mem_filter.mp hT).2) 3
  _ = (badTriples R k).card * k ^ 3 := by simp
  _ ≤ _ := by
    apply Nat.mul_le_mul_right
    exact (card_filter_le ..).trans (by rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow ..)

private theorem exists_sample {ℓ k : ℕ}
    (hd : Fintype.card V ^ 5 * (k ^ 3 + ℓ) < edgeCount R ^ 3) :
    ∃ a, (present R k a).card + ℓ ≤ (targets R a).card := by
  by_contra! ha
  have hsum : (∑ a, (targets R a).card) ≤ Fintype.card V ^ 3 * (k ^ 3 + ℓ) := calc
    _ ≤ ∑ a, ((present R k a).card + ℓ) := sum_le_sum fun a _ => (ha a).le
    _ = (∑ a, (present R k a).card) + Fintype.card V ^ 3 * ℓ := by
      rw [sum_add_distrib]; simp
    _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_right (sum_present_le R k) _
  apply hd.not_ge
  calc
    edgeCount R ^ 3 ≤ _ := cube_le_sample_mass R
    _ ≤ Fintype.card V ^ 2 * (Fintype.card V ^ 3 * (k ^ 3 + ℓ)) := Nat.mul_le_mul_left _ hsum
    _ = _ := by ring

/-- DRC extraction: choose exactly `ℓ` line labels such that every set of at most three of
those labels has at least `k` common incoming hubs. -/
theorem exists_line_set {ℓ k : ℕ} (hℓ : 3 ≤ ℓ)
    (hd : Fintype.card V ^ 5 * (k ^ 3 + ℓ) < edgeCount R ^ 3) :
    ∃ S : Finset V, S.card = ℓ ∧ ∀ T ⊆ S, T.card ≤ 3 → k ≤ (commonHubs R T).card := by
  obtain ⟨a, ha⟩ := exists_sample R hd
  let B := present R k a
  have hne (T : B) : T.val.Nonempty := card_pos.mp (by rw [((mem_present R).1 T.property).1]; decide)
  choose x hx using hne
  let D := B.attach.image x
  have hD : D.card ≤ B.card := card_image_le.trans B.card_attach.le
  have hroom : ℓ ≤ (targets R a \ D).card := by
    have := card_le_card_sdiff_add_card (s := targets R a) (t := D)
    change B.card + ℓ ≤ _ at ha
    omega
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hroom
  refine ⟨S, hcard, fun T hTS hT => ?_⟩
  obtain ⟨U, hTU, hUS, hU⟩ := exists_subsuperset_card_eq hTS hT (hℓ.trans_eq hcard.symm)
  have hgood : k ≤ (commonHubs R U).card := by
    by_contra! hbad
    have hB : U ∈ B := (mem_present R).2 ⟨hU, hbad, hUS.trans (hS.trans sdiff_subset)⟩
    let b : B := ⟨U, hB⟩
    have hxU : x b ∈ U := hx b
    exact (mem_sdiff.mp (hS (hUS hxU))).2 (mem_image_of_mem x (B.mem_attach b))
  exact hgood.trans (card_le_card (commonHubs_antitone R hTU))

omit [Fintype V] in
/-- If each of `n` lists has at least `n` choices, pick distinct representatives. At a
successor step, first place the tail and then avoid its occupied vertices. -/
private theorem greedy_fin {n : ℕ} (A : Fin n → Finset V) (hA : ∀ i, n ≤ (A i).card) :
    ∃ f : Fin n ↪ V, ∀ i, f i ∈ A i := by
  induction n with
  | zero => exact ⟨.ofIsEmpty, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih (fun i => A i.succ) (fun i => (Nat.le_succ n).trans (hA i.succ))
    have hlt : (univ.map f).card < (A 0).card := by
      simpa only [card_map, card_univ, Fintype.card_fin] using Nat.lt_of_succ_le (hA 0)
    obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hr : v ∉ Set.range f := fun ⟨i, he⟩ => hv' (he ▸ mem_map_of_mem f (mem_univ i))
    exact ⟨Fin.Embedding.cons f hr, Fin.forall_fin_succ.2 ⟨hv, hf⟩⟩

variable {P L : Type*} [Fintype P] [Fintype L]

/-- Place the abstract lines in `S`. For each point, delete all placed lines from its
common hubs and choose a representative, distinct from those used for the other points. -/
theorem exists_placements_of_line_set (neighbors : P → Finset L)
    (hdeg : ∀ u, (neighbors u).card ≤ 3) {S : Finset V} (hsize : Fintype.card L ≤ S.card)
    (hgood : ∀ T ⊆ S, T.card ≤ 3 → Fintype.card P + Fintype.card L ≤ (commonHubs R T).card) :
    ∃ (l : L ↪ V) (h : P ↪ V), Disjoint (Set.range h) (Set.range l) ∧
      ∀ u i, i ∈ neighbors u → R (h u) (l i) := by
  obtain ⟨g⟩ : Nonempty (L ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  let l := g.trans (Function.Embedding.subtype (· ∈ S))
  let A (u : P) := commonHubs R ((neighbors u).map l) \ univ.map l
  have hA (u : P) : Fintype.card P ≤ (A u).card := by
    have ht : (neighbors u).map l ⊆ S := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := mem_map.mp hz
      exact (g i).property
    have hm := hgood _ ht (by simpa only [card_map] using hdeg u)
    have hd := card_le_card_sdiff_add_card (s := commonHubs R ((neighbors u).map l)) (t := univ.map l)
    rw [card_map, card_univ] at hd
    exact Nat.le_of_add_le_add_right (hm.trans hd)
  let e := Fintype.equivFin P
  obtain ⟨f, hf⟩ := greedy_fin (fun i => A (e.symm i)) (fun i => hA (e.symm i))
  let h := e.toEmbedding.trans f
  have hh (u : P) : h u ∈ A u := by simpa [h] using hf (e u)
  refine ⟨l, h, Set.disjoint_range_iff.2 (fun u i he => ?_), fun u i hi => ?_⟩
  · exact (mem_sdiff.mp (hh u)).2 (he ▸ mem_map_of_mem l (mem_univ i))
  · exact (mem_commonHubs R).1 (mem_sdiff.mp (hh u)).1 _ (mem_map_of_mem l hi)

/-- Coefficient of `n⁵` in the strict lower bound on the cube of the number of arcs. -/
def densityCoeff (p ℓ : ℕ) : ℕ := (p + ℓ + 1) ^ 3 + ℓ

/-- A rough-cap estimate with any larger common-hub budget `k` suffices. -/
theorem densityCoeff_le {p ℓ k : ℕ} (hk : p + ℓ + 1 ≤ k) : densityCoeff p ℓ ≤ k ^ 3 + ℓ :=
  Nat.add_le_add_right (Nat.pow_le_pow_left hk 3) ℓ

/-- Oriented finite DRC embedding with two disjoint physical ranges. A point with no
required line is allowed, and there is no constraint on the degree of a line. -/
theorem exists_placements (neighbors : P → Finset L) (hℓ : 3 ≤ Fintype.card L)
    (hdeg : ∀ u, (neighbors u).card ≤ 3)
    (hd : Fintype.card V ^ 5 * densityCoeff (Fintype.card P) (Fintype.card L) < edgeCount R ^ 3) :
    ∃ (l : L ↪ V) (h : P ↪ V), Disjoint (Set.range h) (Set.range l) ∧
      ∀ u i, i ∈ neighbors u → R (h u) (l i) := by
  obtain ⟨S, hcard, hS⟩ := exists_line_set R hℓ (k := Fintype.card P + Fintype.card L + 1) hd
  exact exists_placements_of_line_set R neighbors hdeg hcard.ge fun T hT hc =>
    (Nat.le_succ _).trans (hS T hT hc)

/-- Sum-type interface for a directed incidence predicate, as in the one-sided lock
skeleton. The one embedding includes *all* point and line labels. -/
theorem exists_sum_embedding (inc : P → L → Prop) [DecidableRel inc] (hℓ : 3 ≤ Fintype.card L)
    (hdeg : ∀ u, (univ.filter (inc u)).card ≤ 3)
    (hd : Fintype.card V ^ 5 * densityCoeff (Fintype.card P) (Fintype.card L) < edgeCount R ^ 3) :
    ∃ C : P ⊕ L ↪ V, ∀ u i, inc u i → R (C (.inl u)) (C (.inr i)) := by
  obtain ⟨l, h, hdisj, hR⟩ := exists_placements R (fun u => univ.filter (inc u)) hℓ hdeg hd
  refine ⟨⟨Sum.elim h l, Sum.elim_injective.2 ⟨h.injective, l.injective, Set.disjoint_range_iff.1 hdisj⟩⟩,
    fun u i hi => hR u i (mem_filter.2 ⟨mem_univ i, hi⟩)⟩

end Route713.DRC
