import Submission.Posterior
import Submission.Collision

/-!
# A three-stage random trial for bipartite embeddings

The first stage supplies a shared pilot label for each group. The second chooses
a row for each site, based on a small collection of pilots. For a column at a
site, only the incident rows are observed. Its own pilot is then redrawn from
the corresponding conditional distribution, using fresh independent randomness.
-/

noncomputable section
namespace Erdos181
open Finset Function Law

/-- A site has a pilot key, a list of incident row sites, and a row distribution
depending only on pilot labels in a specified set. -/
structure Trial (A I X Y : Type) [Fintype X] [Fintype Y] (n : ℕ) where
  key : A → I
  nbr : A → Fin n ↪ A
  scope : A → Finset I
  prior : Law Y
  row : A → (I → Y) → Law X
  local_row : ∀ a z z', (∀ i ∈ scope a, z i = z' i) → row a z = row a z'
  rel : X → Y → Prop
  h : ℝ

namespace Trial

abbrev Seeds (A I X Y : Type) :=
  (I → Y) × (A → (I → Y) → X) × (A → (I → Y) × (A → X) → Y)

variable {A I X Y : Type} [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq I]
  {n : ℕ} (t : Trial A I X Y n)

def pilots [Fintype I] := pi fun _ : I ↦ t.prior

def rows [Fintype A] (z : I → Y) := pi fun a ↦ t.row a z

/-- Observation given a replacement `y` for the distinguished pilot. -/
def view (v : A) (z : I → Y) (y : Y) : Law (Fin n → X) :=
  pi fun j ↦ t.row (t.nbr v j) (update z (t.key v) y)

def column (v : A) (z : I → Y) (x : A → X) : Law Y :=
  post t.prior (t.view v z) (x ∘ t.nbr v)

def cols [Fintype A] (z : I → Y) (x : A → X) := pi fun a ↦ t.column a z x

/-- The output fails if an edge is missing, or if the resampled label has
large conditional probability. -/
def failure (v : A) (z : I → Y) (x : A → X) (y : Y) :=
  (¬∀ j, t.rel (x (t.nbr v j)) y) ∨ t.h < (t.column v z x).mass y

/-- Redrawing after observing just the neighbours preserves the marginal. -/
lemma col_output [Fintype A] [Fintype I] (v : A) (f : Y → (Fin n → X) → ℝ) :
    t.pilots.E (fun z ↦ (t.rows z).E fun x ↦ (t.column v z x).E fun y ↦ f y (x ∘ t.nbr v)) =
      t.pilots.E (fun z ↦ (t.rows z).E fun x ↦ f (z (t.key v)) (x ∘ t.nbr v)) := by
  have haux (z : I → Y) (a : Y) : t.view v (update z (t.key v) a) = t.view v z := by
    funext b
    simp only [view, update_idem]
  unfold pilots
  rw [E_resample _ (t.key v), E_resample (g := fun z ↦
    (t.rows z).E fun x ↦ f (z (t.key v)) (x ∘ t.nbr v)) _ (t.key v)]
  apply E_congr
  intro z
  calc
    _ = t.prior.E (fun a ↦ (t.view v z a).E (fun x ↦ (post t.prior (t.view v z) x).E
          fun b ↦ f b x)) := by
      apply E_congr
      intro a
      simp only [column, haux]
      exact E_restrict (fun i ↦ t.row i (update z (t.key v) a)) (t.nbr v)
        (fun x ↦ (post t.prior (t.view v z) x).E fun b ↦ f b x)
    _ = _ := by
      rw [resample]
      refine E_congr (fun a ↦ ?_)
      rw [update_self]
      exact (E_restrict (fun i ↦ t.row i (update z (t.key v) a)) (t.nbr v) (f a)).symm

/-- Rows used in the record for `v`. -/
def sites (v : A) : Finset A := insert v (univ.map (t.nbr v))

/-- Pilot keys used in the record for `v`. -/
def needs (v : A) : Finset I := (t.sites v).biUnion (fun a ↦ insert (t.key a) (t.scope a))

omit [DecidableEq I] in
lemma self_site (v : A) : v ∈ t.sites v := mem_insert_self _ _
omit [DecidableEq I] in
lemma nbr_site (v : A) (j : Fin n) : t.nbr v j ∈ t.sites v :=
  mem_insert_of_mem <| mem_map.mpr ⟨j, mem_univ _, rfl⟩
lemma key_needed {v a : A} (ha : a ∈ t.sites v) : t.key a ∈ t.needs v :=
  mem_biUnion.mpr ⟨a,ha,mem_insert_self _ _⟩
lemma scope_needed {v a : A} (ha : a ∈ t.sites v) : t.scope a ⊆ t.needs v :=
  fun _ hi ↦ mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem hi⟩

variable [Nonempty X] [Nonempty Y]

section Tables
variable [DecidableEq X] [DecidableEq Y]

variable [Fintype A] [Fintype I]

/-- Mask unused inputs so the independent random tables have local dependence. -/
def mask {U V : Type} [DecidableEq U] [Nonempty V] (s : Finset U) (f : U → V) (i : U) : V :=
  if i ∈ s then f i else Classical.choice ‹Nonempty V›

lemma mask_eq {U V : Type} [DecidableEq U] [Nonempty V] {s : Finset U} {f g : U → V}
    (h : ∀ i ∈ s, f i = g i) : mask s f = mask s g := by
  funext i
  unfold mask
  split
  · exact h _ ‹_›
  · rfl

def law : Law (Seeds A I X Y) :=
  t.pilots.pair <| (pi fun a ↦ pi <| t.row a).pair <|
    pi fun a ↦ pi fun p : (I → Y) × (A → X) ↦ t.column a p.1 p.2

def sampleX (w : Seeds A I X Y) (a : A) := w.2.1 a (mask (t.scope a) w.1)

def sampleY (w : Seeds A I X Y) (a : A) :=
  w.2.2 a (mask (t.needs a) w.1, mask (t.sites a) (t.sampleX w))

def bad (a : A) (w : Seeds A I X Y) := t.failure a w.1 (t.sampleX w) (t.sampleY w a)

omit [Nonempty X] [Nonempty Y] [Fintype A] [Fintype I] [DecidableEq X] [DecidableEq Y] in
lemma column_congr (v : A) {z z' : I → Y} {x x' : A → X}
    (hz : ∀ i ∈ t.needs v, z i = z' i) (hx : ∀ i ∈ t.sites v, x i = x' i) :
    t.column v z x = t.column v z' x' := by
  have he : x ∘ t.nbr v = x' ∘ t.nbr v := funext fun i ↦ hx _ (t.nbr_site _ i)
  have hv : t.view v z = t.view v z' := by
    funext y
    unfold view
    refine congrArg Law.pi (funext fun j ↦ t.local_row _ _ _ fun i hi ↦ ?_)
    by_cases h : i = t.key v
    · simp [h]
    · simp only [update_of_ne h, hz i (t.scope_needed (t.nbr_site v j) hi)]
  simp only [column, hv, he]

lemma sample (f : (I → Y) → (A → X) → (A → Y) → ℝ) :
    t.law.E (fun w ↦ f w.1 (t.sampleX w) (t.sampleY w)) =
    t.pilots.E fun z ↦ (t.rows z).E fun x ↦ (t.cols z x).E (f z x) := by
  rw [law, E_pair]
  apply E_congr
  intro z
  rw [E_pair]
  have hrow : (fun a ↦ t.row a (mask (t.scope a) z)) = (fun a ↦ t.row a z) := by
    funext a
    exact t.local_row _ _ _ fun i hi ↦ if_pos hi
  have hcol (x : A → X) (a : A) :
      t.column a (mask (t.needs a) z) (mask (t.sites a) x) = t.column a z x :=
    t.column_congr a (fun _ hi ↦ if_pos hi) (fun _ hi ↦ if_pos hi)
  simp only [rows, ← hrow]
  rw [← E_queries t.row (fun a ↦ mask (t.scope a) z)]
  apply E_congr
  intro r
  let x : A → X := fun i ↦ r i (mask (t.scope i) z)
  refine (E_queries (fun a (p : (I → Y) × (A → X)) ↦ t.column a p.1 p.2)
    (fun a ↦ (mask (t.needs a) z, mask (t.sites a) x)) (f z x)).trans ?_
  simp only [hcol, cols]
  rfl

end Tables
end Trial
end Erdos181
