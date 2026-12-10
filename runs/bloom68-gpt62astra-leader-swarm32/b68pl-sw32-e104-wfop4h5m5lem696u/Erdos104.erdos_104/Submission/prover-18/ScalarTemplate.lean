import FormalConjecturesUtil

/-! # Stabilizing scalar decoder templates

Variable identifications cannot increase the sum of the individual variable
degrees. Use this to compile one bounded-width decoder with the seed variables
literally among the output coordinates, along cofinally many genuine snapshots.
-/
noncomputable section
open MvPolynomial Finset Filter
namespace Erdos104.ScalarTemplate

section Degrees
variable {α β k : Type*} [CommSemiring k] [Fintype α]

open Classical in
/-- Coordinatewise upper bound; no injectivity is required of the leaf map. -/
theorem rename_degree_fiber (p : MvPolynomial α k) (f : α → β) (i : β) :
    (rename f p).degreeOf i ≤ ∑ j ∈ univ.filter (f · = i), p.degreeOf j := by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨d,rfl,hd⟩ := coeff_rename_ne_zero f p m (mem_support_iff.mp hm)
  have h : d.mapDomain f i = ∑ j ∈ d.support.filter (f · = i), d j := by
    simp [Finsupp.mapDomain,Finsupp.sum,Finsupp.single_apply,Finset.sum_ite]
  rw [h]
  calc
    _ ≤ ∑ j ∈ d.support.filter (f · = i), p.degreeOf j :=
      sum_le_sum (fun j _ => le_degreeOf_of_mem_support _ (mem_support_iff.mpr hd))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _)) (fun _ _ _ => Nat.zero_le _)

/-- Sum of the entire coordinate-degree box, not total degree. -/
abbrev width (p : MvPolynomial α k) := ∑ i, p.degreeOf i

theorem width_rename [Fintype β] (p : MvPolynomial α k) (f : α → β) :
    width (rename f p) ≤ width p := by
  classical
  exact (sum_le_sum (fun i _ => rename_degree_fiber p f i)).trans_eq <|
    sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=f) (fun _ _ => mem_univ _) (p.degreeOf ·)

@[simp] lemma width_X [Nontrivial k] (i : α) : width (X i : MvPolynomial α k)=1 := by
  classical
  simp [width,degreeOf_X]

@[simp] lemma width_one : width (1 : MvPolynomial α k)=0 := by simp [width]
end Degrees

section Bank
variable {k V R : Type*} [Field k] [Fintype V] [Fintype R]
/-- Uniform budget before any original roster, seed subset or time is chosen. -/
def budget (N₀ D₀ : R → MvPolynomial V k) : ℕ := 1 + univ.sup (fun r => width (N₀ r) + width (D₀ r))

lemma budget_pos (N₀ D₀ : R → MvPolynomial V k) : 1 ≤ budget N₀ D₀ := Nat.le_add_right ..
lemma le_budget (N₀ D₀ : R → MvPolynomial V k) (r : R) : width (N₀ r) + width (D₀ r) ≤ budget N₀ D₀ :=
  (le_sup (f:=fun r => width (N₀ r) + width (D₀ r)) (mem_univ r)).trans (Nat.le_add_left ..)
end Bank

variable {I k V R Z : Type*} [Field k]

abbrev Seeds (s : Finset I) := ↥s × Bool
/-- Every seed coordinate is the restriction of one *particular* original coordinate. -/
abbrev owner (s : Finset I) (a : Seeds s) : I × Bool := (a.1.1,a.2)
abbrev values (s : Finset I) (z : I × Bool → k) := z ∘ owner s

/-- Finite menu condition at a single snapshot. No formula requested at seeds;
the compiled chart uses `X j/1` there regardless of other formulas that may hold. -/
def Covered (N₀ D₀ : R → MvPolynomial V k) (s : Finset I) (z : I × Bool → k) : Prop :=
  ∀ a : I × Bool, a.1 ∉ s → ∃ r : R, ∃ ℓ : V → Seeds s,
    eval (values s z ∘ ℓ) (D₀ r) ≠ 0 ∧ eval (values s z ∘ ℓ) (N₀ r) / eval (values s z ∘ ℓ) (D₀ r) = z a

/-- Actual scalar decoders on one small original seed set, including pinned variables. -/
structure Chart (s : Finset I) (k : Type*) [Field k] (M : ℕ) where
  N : I × Bool → MvPolynomial (Seeds s) k
  D : I × Bool → MvPolynomial (Seeds s) k
  seed_N : ∀ j : Seeds s, N (owner s j)=X j
  seed_D : ∀ j : Seeds s, D (owner s j)=1
  box : ∀ a, width (N a) + width (D a) ≤ M

/-- Evaluation at precisely the original seed data. -/
def Chart.Matches {s : Finset I} {M} (A : Chart s k M) (z : I × Bool → k) : Prop :=
  ∀ a, eval (values s z) (A.D a) ≠ 0 ∧ eval (values s z) (A.N a) / eval (values s z) (A.D a) = z a

lemma Chart.box_sum {s : Finset I} {M} (A : Chart s k M) (a : I × Bool) :
    (∑ j : Seeds s, ((A.N a).degreeOf j + (A.D a).degreeOf j)) ≤ M := by
  rw [sum_add_distrib]; exact A.box _

/-- Producer variant with a leaf map in ambient site coordinates and membership
witnesses, rather than one already restricted to the seed subtype. -/
theorem covered_of_ambient {N₀ D₀ : R → MvPolynomial V k} {s : Finset I} {z : I × Bool → k}
    (h : ∀ a : I × Bool, a.1∉s → ∃ r : R, ∃ ℓ : V → I × Bool, (∀ j, (ℓ j).1 ∈ s) ∧
      eval (z ∘ ℓ) (D₀ r) ≠ 0 ∧ eval (z ∘ ℓ) (N₀ r) / eval (z ∘ ℓ) (D₀ r) = z a) : Covered N₀ D₀ s z := by
  intro a ha
  obtain ⟨r,ℓ,hℓ,hval⟩ := h a ha
  exact ⟨r,(fun j => (⟨(ℓ j).1,hℓ j⟩,(ℓ j).2)),hval⟩

variable [Fintype V] [Fintype R]
private abbrev Off (s : Finset I) := {a : I × Bool // a.1 ∉ s}
private abbrev ListOf (s : Finset I) (R V : Type*) := Off s → R × (V → Seeds s)

private def good (N₀ D₀ : R → MvPolynomial V k) (s : Finset I) (L : ListOf s R V) (z : I × Bool → k) : Prop :=
  ∀ a : Off s, eval (values s z ∘ (L a).2) (D₀ (L a).1) ≠ 0 ∧
    eval (values s z ∘ (L a).2) (N₀ (L a).1) / eval (values s z ∘ (L a).2) (D₀ (L a).1)=z a

omit [Fintype V] [Fintype R] in
private lemma covered_iff (N₀ D₀ : R → MvPolynomial V k) (s : Finset I) (z : I × Bool → k) :
    Covered N₀ D₀ s z ↔ ∃ L : ListOf s R V, good N₀ D₀ s L z := by
  constructor
  · intro h
    choose r ℓ he using fun a : Off s => h a a.2
    exact ⟨fun a => (r a,ℓ a),he⟩
  · rintro ⟨L,h⟩ a ha
    exact ⟨_,_,h ⟨a,ha⟩⟩

open Classical in
private def formula (N₀ : R → MvPolynomial V k) (s : Finset I) (L : ListOf s R V)
    (seed : Seeds s → MvPolynomial (Seeds s) k) (a : I × Bool) : MvPolynomial (Seeds s) k :=
  if h : a.1 ∈ s then seed (⟨a.1,h⟩,a.2) else rename (L ⟨a,h⟩).2 (N₀ (L ⟨a,h⟩).1)

private def compile (N₀ D₀ : R → MvPolynomial V k) (s : Finset I) (L : ListOf s R V) :
    Chart s k (budget N₀ D₀) := by
  classical
  refine ⟨formula N₀ s L X,formula D₀ s L (fun _=>1),?_,?_,?_⟩
  · rintro ⟨i,b⟩; simp [formula]
  · rintro ⟨i,b⟩; simp [formula]
  · intro a
    by_cases h : a.1∈s
    · simpa [formula,h] using budget_pos N₀ D₀
    · simp only [formula,dif_neg h]
      exact (Nat.add_le_add (width_rename _ _) (width_rename _ _)).trans (le_budget N₀ D₀ _)

private theorem compiles (N₀ D₀ : R → MvPolynomial V k) (s : Finset I) (L : ListOf s R V) (z : I × Bool → k)
    (h : good N₀ D₀ s L z) : (compile N₀ D₀ s L).Matches z := by
  classical
  intro a
  by_cases ha : a.1 ∈ s
  · simp [compile,formula,ha,values,owner]
  · simpa only [compile,formula,dif_neg ha,eval_rename] using h (⟨a,ha⟩ : Off s)

/-- One entire small seed roster and one entire decoder (with all leaf choices
fixed) recur cofinally. No cardinal lost to pigeonholing and no dependence of the
budget on the number of original sites or the number of seeds. -/
theorem freeze [Finite I] (N₀ D₀ : R → MvPolynomial V k) (small : Finset I → Prop)
    (F : Filter Z) (z : Z → I × Bool → k) (h : ∃ᶠ t in F, ∃ s, small s ∧ Covered N₀ D₀ s (z t)) :
    ∃ s, small s ∧ ∃ A : Chart s k (budget N₀ D₀), ∃ᶠ t in F, A.Matches (z t) := by
  classical
  obtain ⟨s,hs⟩ := frequently_exists.mp h
  obtain ⟨_,hsmall,_⟩ := hs.exists
  have hL : ∃ᶠ t in F, ∃ l : ListOf s R V, good N₀ D₀ s l (z t) :=
    hs.mono (fun t ht => (covered_iff N₀ D₀ s (z t)).mp ht.2)
  obtain ⟨l,hl⟩ := frequently_exists.mp hL
  exact ⟨s,hsmall,compile N₀ D₀ s l,hl.mono (fun t => compiles N₀ D₀ s l (z t))⟩

/-- Along a specified ultrafilter the fixed chart is valid eventually. -/
theorem ultra [Finite I] (N₀ D₀ : R → MvPolynomial V k) (small : Finset I → Prop)
    (U : Ultrafilter Z) (z : Z → I × Bool → k) (h : ∀ᶠ t in U, ∃ s, small s ∧ Covered N₀ D₀ s (z t)) :
    ∃ s, small s ∧ ∃ A : Chart s k (budget N₀ D₀), ∀ᶠ t in U, A.Matches (z t) := by
  obtain ⟨s,hs,A,hA⟩ := freeze N₀ D₀ small U z h.frequently
  exact ⟨s,hs,A,Ultrafilter.frequently_iff_eventually.mp hA⟩

/-- For a sequence of actual snapshots one can retain a strictly monotone
subsequence on which all decoded values and all denominator guards hold at all times. -/
theorem subsequence [Finite I] (N₀ D₀ : R → MvPolynomial V k) (small : Finset I → Prop)
    (z : ℕ → I × Bool → k) (h : ∃ᶠ t in atTop, ∃ s, small s ∧ Covered N₀ D₀ s (z t)) :
    ∃ s, small s ∧ ∃ A : Chart s k (budget N₀ D₀), ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ t, A.Matches (z (u t)) := by
  obtain ⟨s,hs,A,hA⟩ := freeze N₀ D₀ small atTop z h
  exact ⟨s,hs,A,extraction_of_frequently_atTop hA⟩

end Erdos104.ScalarTemplate
