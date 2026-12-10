import Mathlib
import Submission.P6Aux.CurveTriangle

/-! Turning a robust cycle of at most five hues into the canonical approximate angle palettes. -/
noncomputable section
namespace HNShape
open SimpleGraph Set MeasureTheory Function Filter
open scoped Topology

abbrev Hue := Fin 5
abbrev Palette := Finset Hue

inductive Kind where | tri | quad | pent
  deriving DecidableEq, Inhabited

instance : Fintype Kind := ⟨{.tri, .quad, .pent}, by intro k; cases k <;> decide⟩

def Kind.size : Kind → ℕ
  | .tri => 3 | .quad => 4 | .pent => 5

lemma Kind.size_le (k : Kind) : k.size ≤ 5 := by cases k <;> decide

def Kind.emb (k : Kind) : Fin k.size ↪ Hue := Fin.castLEEmb k.size_le

def Kind.edges : Kind → Finset (Hue × Hue)
  | .tri => {(0,1),(1,2),(2,0)}
  | .quad => {(0,1),(1,2),(2,3),(3,0)}
  | .pent => {(0,1),(1,2),(2,3),(3,4),(4,0)}

lemma Kind.card_edges (k : Kind) : k.edges.card = k.size := by cases k <;> decide

/-- A normalized occurrence of a cycle; `σ` sends canonical labels to actual hues. -/
def HasCycle (G : SimpleGraph Hue) (k : Kind) (σ : Equiv.Perm Hue) : Prop :=
  ∀ e ∈ k.edges, G.Adj (σ e.1) (σ e.2)

private lemma hasCycle_of_copy {G : SimpleGraph Hue} (k : Kind) (d : Copy (cycleGraph k.size) G) :
    ∃ σ, HasCycle G k σ := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair k.emb d.toHom k.emb.injective d.injective
  have hcheck : ∀ k : Kind, ∀ e ∈ k.edges, ∃ i j : Fin k.size,
      k.emb i = e.1 ∧ k.emb j = e.2 ∧ (cycleGraph k.size).Adj i j := by decide
  refine ⟨σ, fun e he => ?_⟩
  obtain ⟨i,j,hi,hj,h⟩ := hcheck k e he
  rw [← hi, ← hj, hσ, hσ]
  exact d.toHom.map_adj h

/-- Any nonforest on five vertices contains one of the three possible cycles, after relabeling. -/
theorem exists_cycle {G : SimpleGraph Hue} (hG : ¬ G.IsAcyclic) :
    ∃ k σ, HasCycle G k σ := by
  classical
  simp only [isAcyclic_iff_free_cycleGraph, SimpleGraph.Free, not_forall, not_not] at hG
  obtain ⟨n,hn,⟨d⟩⟩ := hG
  have h : n ≤ 5 := by simpa using Fintype.card_le_of_injective _ d.injective
  interval_cases n
  · exact ⟨.tri, hasCycle_of_copy .tri d⟩
  · exact ⟨.quad, hasCycle_of_copy .quad d⟩
  · exact ⟨.pent, hasCycle_of_copy .pent d⟩

lemma HasCycle.incident {G : SimpleGraph Hue} {k : Kind} {σ : Equiv.Perm Hue} (h : HasCycle G k σ)
    {i : Hue} (hi : i.val < k.size) : ∃ j, G.Adj (σ i) j := by
  have hh : ∀ k : Kind, ∀ i : Hue, i.val < k.size → ∃ j, (i,j) ∈ k.edges := by decide
  obtain ⟨j,hj⟩ := hh k i hi
  exact ⟨σ j,h (i,j) hj⟩

/-- Canonical labels for a palette in the coordinates where the cycle is 0,1,...,k-1. -/
def canon (σ : Equiv.Perm Hue) (P : Palette) : Palette := P.map σ.symm.toEmbedding

def label (σ : Equiv.Perm Hue) (P : Palette) : Palette := P.map σ.toEmbedding

lemma mem_canon (σ : Equiv.Perm Hue) (P : Palette) (i : Hue) : i ∈ canon σ P ↔ σ i ∈ P := by
  simp [canon]
lemma mem_label (σ : Equiv.Perm Hue) (P : Palette) (i : Hue) : i ∈ label σ P ↔ σ.symm i ∈ P := by
  simp [label]
@[simp] lemma label_canon (σ : Equiv.Perm Hue) (P : Palette) : label σ (canon σ P) = P := by
  ext; simp only [mem_label,mem_canon,Equiv.apply_symm_apply]
@[simp] lemma canon_label (σ : Equiv.Perm Hue) (P : Palette) : canon σ (label σ P) = P := by
  ext; simp only [mem_label,mem_canon,Equiv.symm_apply_apply]
@[simp] lemma canon_card (σ : Equiv.Perm Hue) (P : Palette) : (canon σ P).card = P.card := by simp [canon]
@[simp] lemma label_single (σ : Equiv.Perm Hue) (i : Hue) : label σ {i} = {σ i} := by simp [label]
@[simp] lemma label_pair (σ : Equiv.Perm Hue) (i j : Hue) : label σ {i,j} = {σ i,σ j} := by simp [label]

/-- Greedy measurable subchoice (the empty palette denotes an exceptional angle).
In the 5-cycle case no trimming is used. -/
def pick : Kind → Palette → Palette
  | .tri, p => if 3 ∈ p then {3} else if 4 ∈ p then {4} else ∅
  | .quad, p => if 4 ∈ p then {4} else if {0,2} ⊆ p then {0,2} else if {1,3} ⊆ p then {1,3} else ∅
  | .pent, p => p

def permits : Kind → Palette → Prop
  | .tri, p => p = {3} ∨ p = {4}
  | .quad, p => p = {4} ∨ p = {0,2} ∨ p = {1,3}
  | .pent, p => p.card = 2

instance (k : Kind) (p : Palette) : Decidable (permits k p) := by cases k <;> unfold permits <;> infer_instance

theorem pick_subset : ∀ k p, pick k p ⊆ p := by decide
lemma permits_or_empty : ∀ k p, k ≠ .pent → permits k (pick k p) ∨ pick k p = ∅ := by decide

private theorem finite_classify : ∀ k : Kind, ∀ p : Palette, 0 < p.card → p.card ≤ 2 →
    (∀ i : Hue, i.val < k.size → p ≠ {i}) →
    (∀ e ∈ k.edges, p ≠ {e.1,e.2}) → permits k (pick k p) := by decide

private theorem finite_pent : ∀ p : Palette, 0 < p.card → p.card ≤ 2 →
    (∀ i : Hue, p ≠ {i}) → p.card = 2 := by decide

/-- Canonical sublabels extracted from the actual palette. -/
def select (k : Kind) (σ : Equiv.Perm Hue) (P : Palette) : Palette := pick k (canon σ P)

lemma label_select_subset (k : Kind) (σ : Equiv.Perm Hue) (P : Palette) :
    label σ (select k σ P) ⊆ P := by
  intro i hi
  have := (pick_subset k _) ((mem_label ..).mp hi)
  simpa using (mem_canon σ P _).mp this

lemma disjoint_select {σ : Equiv.Perm Hue} {k : Kind} {p q : Palette} (h : Disjoint p q) :
    Disjoint (select k σ p) (select k σ q) := by
  apply Finset.disjoint_left.mpr; intro i hip hiq
  exact Finset.disjoint_left.mp h ((mem_canon σ p i).mp (pick_subset k _ hip))
    ((mem_canon σ q i).mp (pick_subset k _ hiq))

lemma aemeasurable_select {X : Type*} [MeasurableSpace X] (μ : Measure X) {P : X → Palette}
    (h : AEMeasurable P μ) (k : Kind) (σ : Equiv.Perm Hue) : AEMeasurable (select k σ ∘ P) μ :=
  (measurable_of_countable _).comp_aemeasurable h

/-- Inputs from a single annular profile. `double` is an angular-measure (not pointwise)
exception. No assumption about singleton labels at isolated graph vertices is used. -/
structure Trace {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : SimpleGraph Hue) (P : X → Palette) (δ : ℝ) : Prop where
  size : ∀ᵐ x ∂μ, 0 < (P x).card ∧ (P x).card ≤ 2
  single : ∀ i j, G.Adj i j → ∀ᵐ x ∂μ, P x ≠ {i}
  double : ∀ i j, G.Adj i j → μ.real {x | P x = {i,j}} ≤ δ

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {G : SimpleGraph Hue} {P : X → Palette} {δ : ℝ}

def errors (k : Kind) (σ : Equiv.Perm Hue) (P : X → Palette) : Set X :=
  {x | ¬ permits k (select k σ (P x))}

omit [IsFiniteMeasure μ] in
private lemma ae_not_single {k : Kind} {σ : Equiv.Perm Hue} (hG : HasCycle G k σ)
    (T : Trace μ G P δ) : ∀ᵐ x ∂μ, ∀ i : Hue, i.val < k.size → canon σ (P x) ≠ {i} := by
  apply ae_all_iff.mpr; intro i
  by_cases hi : i.val < k.size
  · obtain ⟨j,hj⟩ := hG.incident hi
    filter_upwards [T.single _ j hj] with x hx
    intro _ h; apply hx
    simpa only [label_canon,label_single] using congrArg (label σ) h
  · exact ae_of_all _ fun _ h => (hi h).elim

omit [IsFiniteMeasure μ] in
/-- In a 5-cycle every hue is an active vertex, excluding every singleton, regardless
of how many angular directions have a bad pair score. -/
theorem all_double_of_pent {σ : Equiv.Perm Hue} (T : Trace μ G P δ) (hG : HasCycle G .pent σ) :
    ∀ᵐ x ∂μ, (P x).card = 2 := by
  filter_upwards [ae_not_single hG T, T.size] with x hx hsz
  have h := finite_pent (canon σ (P x)) (by simpa using hsz.1) (by simpa using hsz.2)
    (fun i => hx i i.isLt)
  simpa using h

/-- A robust cycle produces the claimed palette shape away from the union of at most
five exceptional edge sets. In the pentagon case the shape holds a.e. by
`all_double_of_pent`; for triangles and quadrilaterals the bad set is exactly the
empty subchoice. -/
theorem measure_errors_le {k : Kind} {σ : Equiv.Perm Hue} (T : Trace μ G P δ)
    (hG : HasCycle G k σ) : μ.real (errors k σ P) ≤ k.size * δ := by
  let B := fun e : Hue × Hue => {x : X | P x = {σ e.1,σ e.2}}
  let A := ⋃ e ∈ k.edges, B e
  have h : errors k σ P ≤ᵐ[μ] A := by
    filter_upwards [ae_not_single hG T, T.size] with x hx hsz
    intro he; by_contra hn
    apply he
    apply finite_classify k (canon σ (P x)) (by simpa using hsz.1) (by simpa using hsz.2) hx
    intro e he hpe; apply hn
    apply mem_iUnion₂.mpr ⟨e,he,?_⟩
    change P x = {σ e.1,σ e.2}
    simpa only [label_pair,label_canon] using congrArg (label σ) hpe
  calc μ.real (errors k σ P) ≤ μ.real A := ENNReal.toReal_mono (measure_ne_top μ A) (measure_mono_ae h)
       _ ≤ ∑ e ∈ k.edges, μ.real (B e) := measureReal_biUnion_finset_le ..
       _ ≤ ∑ _e ∈ k.edges, δ := Finset.sum_le_sum fun e he => T.double _ _ (hG e he)
       _ = k.size * δ := by simp [k.card_edges]

/-- One classification at each prescribed angular error. -/
theorem classify (T : Trace μ G P δ) (hG : ¬ G.IsAcyclic) :
    ∃ k σ, HasCycle G k σ ∧ μ.real (errors k σ P) ≤ k.size * δ ∧
      (k = .pent → ∀ᵐ x ∂μ, (P x).card = 2) := by
  obtain ⟨k,σ,h⟩ := exists_cycle hG
  exact ⟨k,σ,h,measure_errors_le T h,fun hk => all_double_of_pent T (hk ▸ h)⟩

private lemma constant_seq {Y : Type*} [Finite Y] (F : ℕ → Y) :
    ∃ y : Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, F (φ n) = y := by
  obtain ⟨y,hy⟩ := Finite.exists_infinite_fiber F
  have : Infinite (F ⁻¹' {y}) := hy
  let B := Nat.Subtype.orderIsoOfNat (F ⁻¹' {y})
  exact ⟨y,fun n => (B n).val, B.strictMono, fun n => (B n).property⟩

/-- One fixed cyclic order of the original hues and palette shape persist on a subsequence
as the allowed angular error tends to zero. The selected palettes themselves may vary. -/
theorem classify_seq {G : ℕ → SimpleGraph Hue} {P : ℕ → X → Palette} {δ : ℕ → ℝ}
    (Ts : ∀ n, Trace μ (G n) (P n) (δ n)) (hGs : ∀ n, ¬(G n).IsAcyclic)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ k σ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, HasCycle (G (φ n)) k σ) ∧
      Tendsto (fun n => μ.real (errors k σ (P (φ n)))) atTop (𝓝 0) ∧
      (k = .pent → ∀ n, ∀ᵐ x ∂μ, (P (φ n) x).card = 2) := by
  choose K S hcycle hmeas hp using fun n => classify (Ts n) (hGs n)
  obtain ⟨⟨k,σ⟩,φ,hφ,hks⟩ := constant_seq (fun n => (K n, S n))
  have hk (n) : K (φ n) = k := congrArg Prod.fst (hks n)
  have hs (n) : S (φ n) = σ := congrArg Prod.snd (hks n)
  refine ⟨k,σ,φ,hφ,fun n => hk n ▸ hs n ▸ hcycle (φ n),?_,fun h n => hp (φ n) ((hk n).trans h)⟩
  have H := (hδ.comp hφ.tendsto_atTop).const_mul (k.size:ℝ)
  rw [mul_zero] at H
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ H
  intro n; change μ.real (errors k σ (P (φ n))) ≤ k.size * δ (φ n)
  simpa only [hk n,hs n] using hmeas (φ n)

end HNShape
