import FormalConjecturesUtil

/-!
# Ordered iteration with fresh finite resource footprints

`exists_schedule` composes a local solver over `Fin m`. Its used set at phase `i`
is exactly `initial ∪ (Finset.Iio i).biUnion (res ∘ f)`, not an independently chosen
mask. Owners and outputs need not be finite or inhabited, and owner banks may
overlap. Resources should be the original resources whose reuse is forbidden;
for graph applications they can, for example, be original edges rather than
vertices or newly introduced edges.

This is scheduling/accounting infrastructure only. The local solver must supply
all application-specific witnesses and guarantees through `A` and `Good`.
-/

namespace FreshPhaseIteration

open scoped BigOperators

variable {R O A I : Type*} [DecidableEq R] {m : ℕ}

/-- Initial resources together with the footprints of the indicated phases. -/
def usedOn (initial : Finset R) (res : A → Finset R) (f : I → A)
    (s : Finset I) : Finset R :=
  initial ∪ s.biUnion (res ∘ f)

/-- The exact used set just before phase `i`. -/
def prior (initial : Finset R) (res : A → Finset R) (f : Fin m → A)
    (i : Fin m) : Finset R :=
  usedOn initial res f (Finset.Iio i)

/-- The exact used set after all phases. -/
def total (initial : Finset R) (res : A → Finset R) (f : Fin m → A) : Finset R :=
  usedOn initial res f Finset.univ

/-- Accounting for a union is valid even when its component footprints overlap. -/
theorem card_biUnion_inter_le (s : Finset I) (r : I → Finset R) (b : Finset R) :
    ((s.biUnion r) ∩ b).card ≤ ∑ i ∈ s, (r i ∩ b).card := by
  rw [Finset.biUnion_inter]
  exact Finset.card_biUnion_le

/-- Initial usage plus individual usage bounds the usage of their union. -/
theorem card_union_biUnion_inter_le (initial : Finset R) (s : Finset I)
    (r : I → Finset R) (b : Finset R) :
    ((initial ∪ s.biUnion r) ∩ b).card ≤
      (initial ∩ b).card + ∑ i ∈ s, (r i ∩ b).card := by
  rw [Finset.union_inter_distrib_right]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_inter_le s r b) _)

/-- Per-phase quotas bound usage on any selected set of phases. -/
theorem card_usedOn_inter_le (initial : Finset R) (res : A → Finset R)
    (f : I → A) (s : Finset I) (b : Finset R) (q : I → ℕ)
    (hq : ∀ i ∈ s, (res (f i) ∩ b).card ≤ q i) :
    (usedOn initial res f s ∩ b).card ≤ (initial ∩ b).card + ∑ i ∈ s, q i := by
  exact (card_union_biUnion_inter_le initial s (res ∘ f) b).trans
    (Nat.add_le_add_left (Finset.sum_le_sum hq) _)

theorem initial_subset_usedOn (initial : Finset R) (res : A → Finset R)
    (f : I → A) (s : Finset I) : initial ⊆ usedOn initial res f s :=
  Finset.subset_union_left

/-- Footprints lying in `Banks` keep every used mask inside `initial ∪ Banks`. -/
theorem usedOn_subset (initial Banks : Finset R) (res : A → Finset R)
    (f : I → A) (s : Finset I) (h : ∀ i ∈ s, res (f i) ⊆ Banks) :
    usedOn initial res f s ⊆ initial ∪ Banks := by
  exact Finset.union_subset_union_right ((Finset.biUnion_subset).2 h)

/-- Enlarging the set of executed phases can only enlarge the used set. -/
theorem usedOn_mono (initial : Finset R) (res : A → Finset R) (f : I → A)
    {s t : Finset I} (h : s ⊆ t) :
    usedOn initial res f s ⊆ usedOn initial res f t := by
  exact Finset.union_subset_union_right
    (Finset.biUnion_subset_biUnion_of_subset_left (res ∘ f) h)

/-- Actual ordered prefixes are monotone. -/
theorem prior_mono (initial : Finset R) (res : A → Finset R) (f : Fin m → A) :
    Monotone (prior initial res f) := by
  intro i j hij
  exact usedOn_mono initial res f (Finset.Iio_subset_Iio hij)

theorem prior_subset_total (initial : Finset R) (res : A → Finset R)
    (f : Fin m → A) (i : Fin m) :
    prior initial res f i ⊆ total initial res f :=
  usedOn_mono initial res f (Finset.subset_univ _)

/-- Each earlier phase's entire footprint is present in the current used set. -/
theorem footprint_subset_prior (initial : Finset R) (res : A → Finset R)
    (f : Fin m → A) {i j : Fin m} (hij : i < j) :
    res (f i) ⊆ prior initial res f j := by
  exact (Finset.subset_biUnion_of_mem (res ∘ f) (Finset.mem_Iio.mpr hij)).trans
    Finset.subset_union_right

/-- Prefix freshness gives disjointness from the initial mask. -/
theorem disjoint_initial_of_fresh (initial : Finset R) (res : A → Finset R)
    (f : Fin m → A) (hfresh : ∀ i, Disjoint (res (f i)) (prior initial res f i))
    (i : Fin m) : Disjoint (res (f i)) initial :=
  (hfresh i).mono_right (initial_subset_usedOn initial res f _)

/-- Prefix freshness gives pairwise disjointness of the exact footprints. -/
theorem pairwise_disjoint_of_fresh (initial : Finset R) (res : A → Finset R)
    (f : Fin m → A) (hfresh : ∀ i, Disjoint (res (f i)) (prior initial res f i)) :
    Pairwise (fun i j => Disjoint (res (f i)) (res (f j))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact ((hfresh j).mono_right (footprint_subset_prior initial res f hij)).symm
  · exact (hfresh i).mono_right (footprint_subset_prior initial res f hji)

/-- Conversely, disjoint initial resources and pairwise footprints imply freshness. -/
theorem fresh_of_pairwise_disjoint (initial : Finset R) (res : A → Finset R)
    (f : Fin m → A) (hinit : ∀ i, Disjoint (res (f i)) initial)
    (hpair : Pairwise (fun i j => Disjoint (res (f i)) (res (f j))))
    (i : Fin m) : Disjoint (res (f i)) (prior initial res f i) := by
  apply Finset.disjoint_union_right.mpr
  refine ⟨hinit i, (Finset.disjoint_biUnion_right _ _ _).mpr ?_⟩
  intro j hj
  exact hpair (ne_of_gt (Finset.mem_Iio.mp hj))

/-- Appending an output does not change any earlier phase's actual prefix. -/
@[simp] theorem prior_snoc_castSucc (initial : Finset R) (res : A → Finset R)
    (f : Fin m → A) (x : A) (i : Fin m) :
    prior initial res (Fin.snoc f x) i.castSucc = prior initial res f i := by
  unfold prior usedOn
  rw [← Fin.finsetImage_castSucc_Iio, Finset.image_biUnion]
  simp only [Function.comp_def, Fin.snoc_castSucc]

/-- The last phase sees exactly all the previously executed phases. -/
@[simp] theorem prior_snoc_last (initial : Finset R) (res : A → Finset R)
    (f : Fin m → A) (x : A) :
    prior initial res (Fin.snoc f x) (Fin.last m) = total initial res f := by
  unfold prior total usedOn
  rw [Fin.Iio_last_eq_map, Finset.map_eq_image, Finset.image_biUnion]
  simp only [Function.comp_def, Fin.coe_castSuccEmb, Fin.snoc_castSucc]

/-- Exact union/intersection accounting when footprints are disjoint. No
separation between different owner banks is involved. -/
theorem card_usedOn_inter_eq (initial : Finset R) (res : A → Finset R)
    (f : I → A) (s : Finset I) (b : Finset R)
    (hinit : ∀ i ∈ s, Disjoint (res (f i)) initial)
    (hpair : (s : Set I).PairwiseDisjoint (res ∘ f)) :
    (usedOn initial res f s ∩ b).card =
      (initial ∩ b).card + ∑ i ∈ s, (res (f i) ∩ b).card := by
  have hdis : Disjoint initial (s.biUnion (res ∘ f)) := by
    apply (Finset.disjoint_biUnion_right _ _ _).mpr
    intro i hi
    exact (hinit i hi).symm
  rw [usedOn, Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint (hdis.mono Finset.inter_subset_left Finset.inter_subset_left),
    Finset.biUnion_inter]
  congr 1
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact (hpair hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left

/-- A completed schedule, including the masks actually supplied to `Good`.

There is no disjointness requirement on `bank`, no coverage requirement relating
`bank` to `Banks`, and no requirement that `initial ⊆ Banks`. -/
structure Schedule (initial Banks : Finset R) (bank : O → Finset R)
    (quota : Fin m → O → ℕ) (res : A → Finset R)
    (Good : Fin m → Finset R → A → Prop) (f : Fin m → A) : Prop where
  good : ∀ i, Good i (prior initial res f i) (f i)
  footprint_subset : ∀ i, res (f i) ⊆ Banks
  fresh : ∀ i, Disjoint (res (f i)) (prior initial res f i)
  phase_usage : ∀ i o, (res (f i) ∩ bank o).card ≤ quota i o
  disjoint_initial : ∀ i, Disjoint (res (f i)) initial
  pairwise_disjoint : Pairwise (fun i j => Disjoint (res (f i)) (res (f j)))
  prefix_usage : ∀ i o, (prior initial res f i ∩ bank o).card ≤
    (initial ∩ bank o).card + ∑ j ∈ Finset.Iio i, quota j o
  total_usage : ∀ o, (total initial res f ∩ bank o).card ≤
    (initial ∩ bank o).card + ∑ j, quota j o

/-- The induction core retains exactly the local guarantees at actual prefixes. -/
private theorem exists_prefix_schedule (initial Banks : Finset R) (bank : O → Finset R)
    (quota : Fin m → O → ℕ) (res : A → Finset R)
    (Good : Fin m → Finset R → A → Prop)
    (step : ∀ (i : Fin m) (U : Finset R),
      initial ⊆ U → U ⊆ initial ∪ Banks →
      (∀ o, (U ∩ bank o).card ≤
        (initial ∩ bank o).card + ∑ j ∈ Finset.Iio i, quota j o) →
      ∃ x, Good i U x ∧ res x ⊆ Banks ∧ Disjoint (res x) U ∧
        ∀ o, (res x ∩ bank o).card ≤ quota i o) :
    ∃ f : Fin m → A, ∀ i,
      Good i (prior initial res f i) (f i) ∧ res (f i) ⊆ Banks ∧
      Disjoint (res (f i)) (prior initial res f i) ∧
      ∀ o, (res (f i) ∩ bank o).card ≤ quota i o := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih (fun i => quota i.castSucc) (fun i => Good i.castSucc) (by
      intro i U hinit hBanks hquota
      apply step i.castSucc U hinit hBanks
      intro o
      simpa only [Fin.sum_Iio_castSucc] using hquota o)
    have hquota : ∀ o, (total initial res f ∩ bank o).card ≤
        (initial ∩ bank o).card + ∑ j ∈ Finset.Iio (Fin.last n), quota j o := by
      intro o
      simpa only [total, Fin.Iio_last_eq_map, Finset.sum_map, Fin.coe_castSuccEmb] using
        card_usedOn_inter_le initial res f Finset.univ (bank o)
          (fun j => quota j.castSucc o) (fun j _ => (hf j).2.2.2 o)
    obtain ⟨x, hx⟩ := step (Fin.last n) (total initial res f)
      (initial_subset_usedOn initial res f _)
      (usedOn_subset initial Banks res f _ (fun i _ => (hf i).2.1)) hquota
    refine ⟨Fin.snoc f x, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [prior_snoc_last, Fin.snoc_last] using hx
    · simpa only [prior_snoc_castSucc, Fin.snoc_castSucc] using hf j

/-- Compose a local solver in phase order, always using the exact previous
footprints as its mask. The solver is invoked only at masks satisfying its
containment and cumulative quota preconditions.

`A` is arbitrary: it may package graph/decomposition witnesses, and it need not
be inhabited. In particular, the zero-phase case works even for an empty `A`.
The theorem proves existence from the callback; it does not take a completed
schedule as an assumption. -/
theorem exists_schedule (initial Banks : Finset R) (bank : O → Finset R)
    (quota : Fin m → O → ℕ) (res : A → Finset R)
    (Good : Fin m → Finset R → A → Prop)
    (step : ∀ (i : Fin m) (U : Finset R),
      initial ⊆ U → U ⊆ initial ∪ Banks →
      (∀ o, (U ∩ bank o).card ≤
        (initial ∩ bank o).card + ∑ j ∈ Finset.Iio i, quota j o) →
      ∃ x, Good i U x ∧ res x ⊆ Banks ∧ Disjoint (res x) U ∧
        ∀ o, (res x ∩ bank o).card ≤ quota i o) :
    ∃ f : Fin m → A, Schedule initial Banks bank quota res Good f := by
  obtain ⟨f, hf⟩ := exists_prefix_schedule initial Banks bank quota res Good step
  have hfresh : ∀ i, Disjoint (res (f i)) (prior initial res f i) :=
    fun i => (hf i).2.2.1
  refine ⟨f, {
    good := fun i => (hf i).1
    footprint_subset := fun i => (hf i).2.1
    fresh := hfresh
    phase_usage := fun i => (hf i).2.2.2
    disjoint_initial := disjoint_initial_of_fresh initial res f hfresh
    pairwise_disjoint := pairwise_disjoint_of_fresh initial res f hfresh
    prefix_usage := ?_
    total_usage := ?_ }⟩
  · intro i o
    exact card_usedOn_inter_le initial res f (Finset.Iio i) (bank o)
      (fun j => quota j o) (fun j _ => (hf j).2.2.2 o)
  · intro o
    exact card_usedOn_inter_le initial res f Finset.univ (bank o)
      (fun j => quota j o) (fun j _ => (hf j).2.2.2 o)

namespace Schedule

variable {initial Banks : Finset R} {bank : O → Finset R}
  {quota : Fin m → O → ℕ} {res : A → Finset R}
  {Good : Fin m → Finset R → A → Prop} {f : Fin m → A}

/-- A schedule satisfies the quota bound on any subset of phases. -/
theorem usage_on_le (h : Schedule initial Banks bank quota res Good f)
    (s : Finset (Fin m)) (o : O) :
    (usedOn initial res f s ∩ bank o).card ≤
      (initial ∩ bank o).card + ∑ i ∈ s, quota i o :=
  card_usedOn_inter_le initial res f s (bank o) (fun i => quota i o)
    (fun i _ => h.phase_usage i o)

/-- Exact accounting counts actual usage, rather than possibly slack quotas. -/
theorem usage_on_eq (h : Schedule initial Banks bank quota res Good f)
    (s : Finset (Fin m)) (o : O) :
    (usedOn initial res f s ∩ bank o).card =
      (initial ∩ bank o).card + ∑ i ∈ s, (res (f i) ∩ bank o).card :=
  card_usedOn_inter_eq initial res f s (bank o)
    (fun i _ => h.disjoint_initial i) (fun _ _ _ _ hij => h.pairwise_disjoint hij)

/-- Zero quota prevents usage of that owner's bank, even if banks overlap. It
does not assert an empty footprint when `Banks` has resources in no owner bank. -/
theorem disjoint_bank_of_zero_quota (h : Schedule initial Banks bank quota res Good f)
    {i : Fin m} {o : O} (hzero : quota i o = 0) :
    Disjoint (res (f i)) (bank o) := by
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  apply Finset.card_eq_zero.mp
  exact Nat.eq_zero_of_le_zero (by simpa only [hzero] using h.phase_usage i o)

end Schedule

end FreshPhaseIteration
