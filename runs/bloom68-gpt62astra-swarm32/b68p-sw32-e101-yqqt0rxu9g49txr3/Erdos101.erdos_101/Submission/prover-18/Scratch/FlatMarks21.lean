import Submission.Scratch.RelativeStable21

/-! Borel finite witnesses, countable ray spans, and equivariant marked subspaces. -/
noncomputable section
open Filter MeasureTheory Set Function TopologicalSpace
open scoped ENNReal Topology
namespace E101Flat

abbrev Bits := ℕ → Bool
variable {X : Type*} {V k : Type*} [Field k] [AddCommGroup V] [Module k V]

def spanOf (k : Type*) {V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (q : ℕ → V) (S : Set ℕ) : Submodule k V := Submodule.span k (q '' S)

theorem spanOf_le {q : ℕ → V} {S : Set ℕ} {W : Submodule k V} :
    spanOf k q S ≤ W ↔ ∀ i ∈ S, q i ∈ W := by
  rw [spanOf, Submodule.span_le, image_subset_iff]; rfl

theorem mem_spanOf (q : ℕ → V) {S : Set ℕ} {i : ℕ} (hi : i ∈ S) : q i ∈ spanOf k q S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem spanOf_mono (q : ℕ → V) {S T : Set ℕ} (h : S ⊆ T) : spanOf k q S ≤ spanOf k q T :=
  spanOf_le.2 fun _ hi => mem_spanOf _ (h hi)

@[simp] theorem spanOf_empty (q : ℕ → V) : spanOf k q ∅ = ⊥ := by simp [spanOf]

variable [FiniteDimensional k V] [Countable V]

theorem countable_flat : Countable (Submodule k V) := by
  classical
  let f (s : Finset V) := Submodule.span k (s : Set V)
  exact (show Function.Surjective f from IsNoetherian.noetherian).countable

omit [Countable V] in
/-- A finite tuple of actual indices witnesses the full span, even for infinite mark sets. -/
theorem finite_span_witness (q : ℕ → V) (S : Set ℕ) :
    ∃ F : Finset ℕ, ↑F ⊆ S ∧ spanOf k q F = spanOf k q S := by
  obtain ⟨T, hT, -, heq, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn k (q '' S)
  obtain ⟨U, hU, finU, hTU⟩ := T.finite_toSet.exists_subset_finite_image_eq hT
  use finU.toFinset
  simpa [spanOf, hTU] using And.intro hU (show Submodule.span k (q '' U) = _ from hTU ▸ heq)

section Measurable
variable [MeasurableSpace X]

/-- The topology/realization of the rays does not enter measurability. It is enough
to test membership at every (countably many) field-flat. -/
theorem measurable_spanOf {q : X → ℕ → V} (hq : ∀ i (W : Submodule k V), MeasurableSet {x | q x i ∈ W})
    (S : X → Set ℕ) (hS : ∀ i, MeasurableSet {x | i ∈ S x}) [MeasurableSpace (Submodule k V)] :
    Measurable (fun x => spanOf k (q x) (S x)) := by
  classical
  let : Countable (Submodule k V) := countable_flat
  let σ (x : X) := spanOf k (q x) (S x)
  have hle (W : Submodule k V) : MeasurableSet {x | σ x ≤ W} := by
    have he : {x | σ x ≤ W} = ⋂ i, ({x | i ∈ S x}ᶜ ∪ {x | q x i ∈ W}) := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, σ, spanOf_le]
      exact forall_congr' (fun _ => imp_iff_not_or)
    rw [he]; exact MeasurableSet.iInter fun i => (hS i).compl.union (hq i W)
  apply measurable_to_countable'
  intro W
  have he : (fun x => spanOf k (q x) (S x)) ⁻¹' {W} =
      {x | σ x ≤ W} \ ⋃ U : {U : Submodule k V // U < W}, {x | σ x ≤ U.1} := by
    ext x
    change (σ x = W) ↔ σ x ≤ W ∧ ¬ _
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨le_rfl, fun ⟨U, hu⟩ => U.2.not_ge hu⟩
    · rintro ⟨h,hn⟩; by_contra hne; exact hn ⟨⟨_,lt_of_le_of_ne h hne⟩, le_rfl⟩
  rw [he]; exact (hle W).diff (MeasurableSet.iUnion fun U => hle U.1)

variable (q : X → ℕ → V) (I : X → Finset ℕ) (τ : ℝ)

/-- Failure test for the most-loaded proper flat. No prior measurable ordering of
flats is needed: finite subsets of the (labelled) physical roster are enough. -/
def qualifies (x : X) (F : Finset ℕ) : Prop := F ⊆ I x ∧ spanOf k (q x) F ≠ ⊤ ∧ τ ≤ F.card

def heavy : Set X := {x | ∃ F : Finset ℕ, qualifies (k:=k) q I τ x F}

omit [FiniteDimensional k V] [Countable V] [MeasurableSpace X] in
theorem heavy_iff {x : X} : x ∈ heavy (k := k) q I τ ↔ ∃ W : Submodule k V, W ≠ ⊤ ∧
    ∃ F ⊆ I x, (∀ i ∈ F, q x i ∈ W) ∧ τ ≤ F.card := by
  constructor
  · rintro ⟨F, hF, hp, hτ⟩; exact ⟨_,hp,F,hF,fun i hi => mem_spanOf _ hi,hτ⟩
  · rintro ⟨W,hW,F,hF,hq,ht⟩; refine ⟨F,hF,?_,ht⟩
    exact fun he => hW (top_unique <| he ▸ spanOf_le.2 hq)

variable {q I τ}

theorem measurableSet_qualifies (hq : ∀ i (W : Submodule k V), MeasurableSet {x | q x i ∈ W})
    (hI : Measurable I) (F : Finset ℕ) : MeasurableSet {x | qualifies (k:=k) q I τ x F} := by
  classical
  let : MeasurableSpace (Submodule k V) := ⊤
  have he : Measurable (fun x => spanOf k (q x) F) := measurable_spanOf hq (fun _ => (F : Set ℕ))
    (fun _ => MeasurableSet.const _)
  exact (hI (t := {I' | F ⊆ I'}) (Set.to_countable _).measurableSet).inter
    ((he (t := {U | U ≠ ⊤}) MeasurableSet.of_discrete).inter (MeasurableSet.const _))

theorem measurableSet_heavy (hq : ∀ i (W : Submodule k V), MeasurableSet {x | q x i ∈ W})
    (hI : Measurable I) : MeasurableSet (heavy (k:=k) q I τ) := by
  unfold heavy
  rw [ofPred_exists]
  exact MeasurableSet.iUnion (measurableSet_qualifies hq hI)

/-- Select one finite witness on heavy roots and the empty set elsewhere. -/
theorem exists_roster_choice [Nontrivial V]
    (hq : ∀ i (W : Submodule k V), MeasurableSet {x | q x i ∈ W}) (hI : Measurable I) :
    ∃ S : X → Finset ℕ, Measurable S ∧ (∀ x, S x ⊆ I x ∧ spanOf k (q x) (S x) ≠ ⊤) ∧
      (∀ x ∈ heavy (k:=k) q I τ, τ ≤ (S x).card) := by
  classical
  obtain ⟨F, hF⟩ := exists_surjective_nat (Finset ℕ)
  let pred (n : ℕ) (x : X) := if x ∈ heavy (k:=k) q I τ then qualifies (k:=k) q I τ x (F n) else F n = ∅
  have hex (x : X) : ∃ n, pred n x := by
    by_cases h : x ∈ heavy (k:=k) q I τ
    · obtain ⟨U,hU⟩ := (show ∃ _, _ from h); obtain ⟨n,rfl⟩ := hF U; exact ⟨n, by simpa [pred,h] using hU⟩
    · obtain ⟨n,hn⟩ := hF ∅; exact ⟨n, by simpa [pred,h] using hn⟩
  let S (x : X) := F (Nat.find (hex x))
  have hS (x : X) : pred (Nat.find (hex x)) x := Nat.find_spec (hex x)
  refine ⟨S, Measurable.find (fun _ => measurable_const) ?_ hex, ?_, ?_⟩
  · intro n
    have heq : {x | pred n x} = (heavy (k:=k) q I τ).ite {x | qualifies (k:=k) q I τ x (F n)} {x : X | F n = ∅} := by
      ext x; by_cases h : x ∈ heavy (k:=k) q I τ <;> simp [Set.ite, pred, h]
    rw [heq]; exact (measurableSet_heavy hq hI).ite (measurableSet_qualifies hq hI _) (MeasurableSet.const _)
  · intro x
    by_cases h : x ∈ heavy (k:=k) q I τ
    · have hx : qualifies (k:=k) q I τ x (S x) := by simpa [pred,h,S] using hS x
      exact ⟨hx.1,hx.2.1⟩
    · have hx : S x = ∅ := by simpa [pred,h,S] using hS x
      simp [hx]
  · intro x h
    have hx : qualifies (k:=k) q I τ x (S x) := by simpa [pred,h,S] using hS x
    exact hx.2.2

end Measurable

/-- The transported Borel mark at a new label `j` is the bit of its actual parent
`π j`, not an independent resampling. -/
def bitSkew (base : X → X) (π : X → Equiv.Perm ℕ) (z : X × Bits) : X × Bits :=
  (base z.1, fun j => z.2 (π z.1 j))

def markedSpan (q : X → ℕ → V) (z : X × Bits) : Submodule k V :=
  spanOf k (q z.1) {i | z.2 i = true}

omit [FiniteDimensional k V] [Countable V] in
theorem markedSpan_transport {q : X → ℕ → V} {base : X → X} {π : X → Equiv.Perm ℕ}
    (T : X → Submodule k V ≃o Submodule k V)
    (hq : ∀ x i W, q (base x) i ∈ T x W ↔ q x (π x i) ∈ W) (z : X × Bits) :
    markedSpan q (bitSkew base π z) = T z.1 (markedSpan q z) := by
  apply le_antisymm
  · apply spanOf_le.mpr; exact fun i hi => (hq _ _ _).mpr <| mem_spanOf _ hi
  · apply (T _).le_symm_apply.mp
    apply spanOf_le.mpr; intro i hi
    let j := (π z.1).symm i
    have hj : π z.1 j = i := Equiv.apply_symm_apply _ _
    rw [← hj]; apply (hq _ _ _).mp
    rw [OrderIso.apply_symm_apply]
    exact mem_spanOf _ (show (bitSkew base π z).2 j = true by simpa [bitSkew, hj] using hi)

end E101Flat
