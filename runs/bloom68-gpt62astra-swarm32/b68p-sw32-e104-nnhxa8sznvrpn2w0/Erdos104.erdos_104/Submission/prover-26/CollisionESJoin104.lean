import Submission.ClassTrim104
import Submission.ESRealization104

/-!
# From trimmed polynomial-labeled collisions to the two-field realization

The sampled type on stage `i` is the subtype of a finset of the original witnesses,
not a coordinate image. The two class equations are the normalized factor itself and
one right section at a retained anchor. Both are set to zero at unused labels.
Only the density lower bound needs a trim certificate at the requested scale: on
exceptional stages we may take the empty trim certificate at scale zero.
-/

namespace Erdos104.CollisionESJoin

open Finset Filter MvPolynomial ClassTrim CollisionFactors ESCapture

noncomputable section

section Records

variable {I W K L : Type*}

/-- Point slots `(x,x')` on side zero, query slots `(y,y')` on side one. -/
def scalar (B : Batch W K L) (w : W) (s : Slot) : K :=
  if s.1 = 0 then B.point w s.2 else B.query w s.2

@[simp] theorem scalar_point (B : Batch W K L) (w : W) (j : Fin 2) :
    scalar B w (0,j) = B.point w j := rfl

@[simp] theorem scalar_query (B : Batch W K L) (w : W) (j : Fin 2) :
    scalar B w (1,j) = B.query w j := rfl

open scoped Classical in
/-- Four distinct image bounds. No common scalar alphabet is required. -/
structure Axes (B : Batch W K L) (n : ℕ) : Prop where
  point : ∀ j, (B.hits.image fun w => B.point w j).card ≤ n
  query : ∀ j, (B.hits.image fun w => B.query w j).card ≤ n

/-- In particular the two sides may come from different alphabets. -/
theorem axes_of_support (B : Batch W K L) {n : ℕ} (X Y : Finset K)
    (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (hp : ∀ w ∈ B.hits, ∀ j, B.point w j ∈ X) (hq : ∀ w ∈ B.hits, ∀ j, B.query w j ∈ Y) :
    Axes B n := by
  classical
  exact ⟨fun j => (card_le_card (image_subset_iff.mpr fun w hw => hp w hw j)).trans hX,
    fun j => (card_le_card (image_subset_iff.mpr fun w hw => hq w hw j)).trans hY⟩

/-- Keep all witnesses, including multiplicities of every coordinate tuple. -/
def array {L : I → Type*} (B : ∀ i, Batch W K (L i)) :
    CollisionArray I K (fun i => ↥(B i).hits) L where
  coord i w := scalar (B i) w.val
  label i w := (B i).label w.val

open scoped Classical in
private theorem image_records {T : Type*} (t : Finset W) (f : W → T) :
    (univ.image fun w : ↥t => f w.val) = t.image f := by
  ext x
  simp

open scoped Classical in
private theorem omit_le (B : Batch W K L) {M : ℕ} (hc : B.TriCap M) (a : Slot)
    (u : {j : Slot // j ≠ a} → K) :
    (B.hits.filter fun w => (fun j : {j : Slot // j ≠ a} => scalar B w j.val) = u).card ≤ M := by
  classical
  obtain ⟨s,t⟩ := a
  have hr : t.rev ≠ t := by fin_cases t <;> decide
  fin_cases s
  · let x := u ⟨(0,t.rev), by simpa using hr⟩
    let q (j : Fin 2) := u ⟨(1,j), by simp⟩
    refine (card_le_card ?_).trans (hc.query t.rev x q)
    intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw, congrFun he ⟨(0,t.rev), by simpa using hr⟩,
      funext fun j => congrFun he ⟨(1,j), by simp⟩⟩
  · let y := u ⟨(1,t.rev), by simpa using hr⟩
    let p (j : Fin 2) := u ⟨(0,j), by simp⟩
    refine (card_le_card ?_).trans (hc.point t.rev y p)
    intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw, congrFun he ⟨(1,t.rev), by simpa using hr⟩,
      funext fun j => congrFun he ⟨(0,j), by simp⟩⟩

/-- The same conversion works before there is any polynomial label (take `L i := Unit`). -/
theorem tripleBounds {L : I → Type*} (B : ∀ i, Batch W K (L i)) (i : I) {n M : ℕ}
    (ha : Axes (B i) n) (hc : (B i).TriCap M) : (array B).TripleBounds i n M := by
  classical
  apply (array B).tripleBounds_of_omit
  · rintro ⟨s,j⟩
    change (univ.image fun w : ↥(B i).hits => scalar (B i) w.val (s,j)).card ≤ n
    rw [image_records (B i).hits (fun v => scalar (B i) v (s,j))]
    fin_cases s
    · exact ha.point j
    · exact ha.query j
  · intro a u
    let f (v : W) := (fun j : {j : Slot // j ≠ a} => scalar (B i) v j.val) = u
    apply Eq.trans_le _ (omit_le (B i) hc a u)
    convert card_subtype_filter (B i).hits f using 1 <;>
      exact congrArg Finset.card (Finset.ext fun _ => by simp only [mem_filter]; rfl)

end Records

section Select

variable {I W K : Type*} [Field K] {B : I → Type*} {D : ℕ}

/-- An actual `TrimResult` at *every* stage. The effective scale may be zero where no
certificate at the requested scale exists. All kept witnesses are therefore genuine. -/
structure Groups (J : ∀ i, Input W K (B i) D) (N : I → ℕ) (A C cap : ℕ) where
  scale : I → ℕ
  scale_le : ∀ i, scale i ≤ N i
  trim : ∀ i, (J i).TrimResult (scale i) A C cap

variable (J : ∀ i, Input W K (B i) D) (N : I → ℕ) (A C cap : ℕ)

private def emptyTrim {B₀ : Type*} (T : Input W K B₀ D) (A C cap : ℕ) : T.TrimResult 0 A C cap where
  kept := ∅
  sub := empty_subset _
  large := by simp
  palette := by simp
  mixed := by simp
  anchor := by simp

open scoped Classical in
private def pick {B₀ : Type*} (T : Input W K B₀ D) (n A C cap : ℕ) :
    Σ m : {v : ℕ // v ≤ n}, T.TrimResult m.val A C cap :=
  if h : Nonempty (T.TrimResult n A C cap) then ⟨⟨n,le_rfl⟩, h.some⟩ else
    ⟨⟨0,Nat.zero_le n⟩, emptyTrim T A C cap⟩

/-- Make one classical selection at good stages and take no records at bad stages. -/
def select : Groups J N A C cap where
  scale i := (pick (J i) (N i) A C cap).1.val
  scale_le i := (pick (J i) (N i) A C cap).1.property
  trim i := (pick (J i) (N i) A C cap).2

variable {J N A C cap}

theorem select_full {i : I} (h : Nonempty ((J i).TrimResult (N i) A C cap)) :
    (select J N A C cap).scale i = N i := by simp [select, pick, h]

theorem select_empty {i : I} (h : ¬ Nonempty ((J i).TrimResult (N i) A C cap)) :
    ((select J N A C cap).trim i).kept = ∅ := by
  change (pick (J i) (N i) A C cap).snd.kept = ∅
  rw [pick, dif_neg h]
  rfl

end Select

namespace Groups

variable {I W K : Type*} [Field K] {B : I → Type*} {D A C cap : ℕ}
    {J : ∀ i, Input W K (B i) D} {N : I → ℕ} (G : Groups J N A C cap)

abbrev kept (i : I) : Finset W := (G.trim i).kept
abbrev Record (i : I) := ↥(G.kept i)

theorem sub (i : I) : G.kept i ⊆ (J i).hits := (G.trim i).sub

/-- The collision array with the *actual polynomial* as class label. -/
abbrev arr : CollisionArray I K G.Record (fun _ => Poly K) :=
  array fun i => (J i).batch (G.kept i)

open scoped Classical in
/-- Representative supplied by the retained trim certificate, only at a used label. -/
def anchor (i : I) (l : Poly K) (hl : l ∈ (G.kept i).image (J i).label) : W :=
  ((G.trim i).anchor l hl).choose

open scoped Classical in
theorem anchor_spec (i : I) (l : Poly K) (hl : l ∈ (G.kept i).image (J i).label) :
    G.anchor i l hl ∈ G.kept i ∧ (J i).CompanionAt l (G.anchor i l hl) :=
  ((G.trim i).anchor l hl).choose_spec

open scoped Classical in
/-- The two actual equations for every stage and label. No default witness is needed. -/
def polys (j : Sigma (fun _ : I => Poly K)) : Fin 2 → Poly K :=
  if h : j.2 ∈ (G.kept j.1).image (J j.1).label then
    ![j.2, (J j.1).right ((J j.1).point (G.anchor j.1 j.2 h))] else 0

open scoped Classical in
theorem polys_unused {i : I} {l : Poly K} (h : l ∉ (G.kept i).image (J i).label) :
    G.polys ⟨i,l⟩ = 0 := dif_neg h

open scoped Classical in
theorem polys_used {i : I} {l : Poly K} (h : l ∈ (G.kept i).image (J i).label) :
    G.polys ⟨i,l⟩ = ![l, (J i).right ((J i).point (G.anchor i l h))] := dif_pos h

/-- Nonzero, bounded degree and actual vanishing on both projections for *every*
stage, including the vacuous empty ones. -/
theorem relations (i : I) : G.arr.Relations G.polys D i := by
  classical
  intro w s
  let l := (J i).label w.val
  have hl : l ∈ (G.kept i).image (J i).label := mem_image_of_mem _ w.property
  have hw := G.sub i w.property
  have h := (G.anchor_spec i l hl).2
  change let q := G.polys ⟨i,l⟩ s
         q ≠ 0 ∧ q.totalDegree ≤ D ∧ eval (fun t => G.arr.coord i w (s,t)) q = 0
  rw [G.polys_used hl]
  fin_cases s
  · exact ⟨h.component.ne_zero, h.component.degree_le, (J i).eval_label hw⟩
  · exact ⟨h.right_ne_zero, h.right_degree_le, h.query_zero w.val hw rfl⟩

/-- All of the counting inputs to `CollisionArray.realize`, at a single common cap.
The four triple fibers are bounded on the original witnesses; only the mixed fibers
use the thinning certificate. -/
theorem bounds (i : I) {M : ℕ} (ha : Axes ((J i).batch (J i).hits) (N i))
    (hc : ((J i).batch (J i).hits).TriCap M) : G.arr.Bounds i (N i) (max M cap) C := by
  classical
  let : DecidableEq (Poly K) := fun _ _ => Classical.propDecidable _
  let T := (J i).batch (G.kept i)
  have ha' : Axes T (N i) := ⟨fun j => (card_le_card (image_subset_image (G.sub i))).trans
      (ha.point j), fun j => (card_le_card (image_subset_image (G.sub i))).trans (ha.query j)⟩
  have hc' := (J i).triCap_of_subset hc (G.sub i)
  have ht := tripleBounds (fun k => (J k).batch (G.kept k)) i ha' hc'
  refine ⟨⟨ht.unary, fun e u => (ht.triple e u).trans (le_max_left ..)⟩, ?_, ?_⟩
  · change (univ.image fun w : ↥(G.kept i) => (J i).label w.val).card ≤ _
    rw [image_records (G.kept i) (J i).label]
    apply Eq.trans_le _ ((G.trim i).palette.trans (Nat.mul_le_mul_left C (G.scale_le i)))
    exact congrArg Finset.card (Finset.ext fun l => by simp)
  · intro l b u
    let f (w : W) := (J i).label w = l ∧ (J i).point w (b 0) = u 0 ∧ (J i).query w (b 1) = u 1
    have hm := ((G.trim i).mixed l (b 0) (b 1) (u 0) (u 1)).trans (le_max_right M cap)
    refine (card_le_card ?_).trans ((card_subtype_filter (G.kept i) f).trans_le ?_)
    · intro w hw
      obtain ⟨_,hl,he⟩ := mem_filter.mp hw
      apply (@mem_filter _ (fun r : G.Record i => f r.val) (fun r => Classical.propDecidable (f r.val)) _ _).mpr
      exact ⟨mem_univ _,hl,congrFun he 0,congrFun he 1⟩
    · apply Eq.trans_le _ hm
      exact congrArg Finset.card (Finset.ext fun _ => by simp only [mem_filter]; rfl)

variable {U : Ultrafilter I}

/-- Restrict any additional true wire, including a wire whose definition uses its
membership proof. This map retains the stage and the underlying witness definitionally. -/
def trueRecord (r : Sigma G.Record) : Sigma (fun i => ↥(J i).hits) :=
  ⟨r.1, ⟨r.2.val, G.sub r.1 r.2.property⟩⟩

/-- Evaluate a true-record wire in the *same top field* as the four sampled slots. -/
abbrev wire (S : Sampler U N G.Record) (f : Sigma (fun i => ↥(J i).hits) → K) : FieldAt S.V K :=
  S.wire (f ∘ G.trueRecord)

/-- A support or equality known on all true hits (at almost every stage) holds
on the selected collision ultrafilter, without any extra resampling. -/
theorem transfer (S : Sampler U N G.Record) {P : Sigma (fun i => ↥(J i).hits) → Prop}
    (h : ∀ᶠ i in U, ∀ a : ↥(J i).hits, P ⟨i,a⟩) : ∀ᶠ r in S.V, P (G.trueRecord r) :=
  (S.toStage.eventually h).mono fun r hr => hr (G.trueRecord r).2

theorem wire_eq (S : Sampler U N G.Record) {f g : Sigma (fun i => ↥(J i).hits) → K}
    (h : ∀ᶠ i in U, ∀ a : ↥(J i).hits, f ⟨i,a⟩ = g ⟨i,a⟩) : G.wire S f = G.wire S g :=
  Germ.coe_eq.mpr (G.transfer S (P := fun r => f r = g r) h)

/-- Density is required only almost everywhere. The cardinal is that of the record
type, not of an image under the coordinates or the label. -/
theorem density (hf : ∀ᶠ i in U, G.scale i = N i) :
    ∀ᶠ i in U, N i ^ 3 ≤ A * Fintype.card (G.Record i) := by
  filter_upwards [hf] with i hi
  simpa only [hi, Record, Fintype.card_coe] using (G.trim i).large

/-- The standard tower predicate on the actual coefficient germs of `polys`. All
fields are in `Type` when `I`, `W`, `K` are in `Type`. -/
abbrev IsGeneric (S : Sampler U N G.Record) : Prop :=
  letI := S.baseTop K
  letI := G.arr.classTop S
  Generic (FieldAt U K) (FieldAt (G.arr.classU S) K) (FieldAt S.V K)
    (G.arr.z S) (G.arr.equation S G.polys D) D

variable {M : ℕ} (hg : Tendsto N U atTop)
    (ha : ∀ᶠ i in U, Axes ((J i).batch (J i).hits) (N i))
    (hc : ∀ᶠ i in U, ((J i).batch (J i).hits).TriCap M)

include ha hc in
theorem eventually_bounds : ∀ᶠ i in U, G.arr.Bounds i (N i) (max M cap) C :=
  (ha.and hc).mono fun i h => G.bounds i h.1 h.2

include hg ha hc

/-- Realization at an already chosen sampler on the true retained subtype. -/
theorem realize (S : Sampler U N G.Record) : G.IsGeneric S :=
  G.arr.realize S hg (G.eventually_bounds ha hc) G.polys (.of_forall G.relations)

/-- The canonical sampler selected by `CollisionArray.extract`. -/
theorem extract (hf : ∀ᶠ i in U, G.scale i = N i) :
    G.IsGeneric (Sampler.ofDense hg (G.density hf)) :=
  G.arr.extract hg (G.density hf) (G.eventually_bounds ha hc) G.polys (.of_forall G.relations)

end Groups

section Endpoints

variable {I W K : Type*} [Field K] {B : I → Type*} {D A C cap M : ℕ}
    (J : ∀ i, Input W K (B i) D) {N : I → ℕ} {U : Ultrafilter I} (hg : Tendsto N U atTop)
    (htrim : ∀ᶠ i in U, Nonempty ((J i).TrimResult (N i) A C cap))
    (ha : ∀ᶠ i in U, Axes ((J i).batch (J i).hits) (N i))
    (hc : ∀ᶠ i in U, ((J i).batch (J i).hits).TriCap M)

include hg htrim ha hc in
/-- Bundled endpoint with the original trim certificate at every effective scale,
its actual representatives/equations and the generic tower on the retained records. -/
theorem exists_groups : ∃ G : Groups J N A C cap,
    (∀ i, ¬ Nonempty ((J i).TrimResult (N i) A C cap) → G.kept i = ∅) ∧
    (∀ᶠ i in U, G.scale i = N i) ∧ ∃ S : Sampler U N G.Record, G.IsGeneric S := by
  let G := select J N A C cap
  have hf : ∀ᶠ i in U, G.scale i = N i := htrim.mono fun _ hi => select_full hi
  exact ⟨G, fun _ hi => select_empty hi, hf, _, G.extract hg ha hc hf⟩

open scoped Classical in
/-- Flat interface to the two ES inputs. Every used label has a retained true anchor
and both **specified** polynomials, even off the density event. -/
structure Anchored {B₀ : Type*} (T : Input W K B₀ D) (t : Finset W)
    (p : Poly K → Fin 2 → Poly K) : Prop where
  used : ∀ l ∈ t.image T.label, ∃ a ∈ t, T.CompanionAt l a ∧
    p l 0 = l ∧ p l 1 = T.right (T.point a)
  unused : ∀ l ∉ t.image T.label, p l = 0

include hg htrim ha hc in
/-- Explicit existential subfamilies and equations for **all** stages. The sampler is
on `Σ i, ↥(t i)`, so all original true supports, identities and extra wires remain usable. -/
theorem exists_extract : ∃ (t : I → Finset W) (p : Sigma (fun _ : I => Poly K) → Fin 2 → Poly K),
    (∀ i, t i ⊆ (J i).hits) ∧
    (∀ i, ¬ Nonempty ((J i).TrimResult (N i) A C cap) → t i = ∅) ∧
    (∀ᶠ i in U, N i ^ 3 ≤ A * (t i).card) ∧
    (∀ i, Anchored (J i) (t i) (fun l => p ⟨i,l⟩)) ∧
    let E := array fun i => (J i).batch (t i)
    (∀ i, E.Relations p D i) ∧ (∀ᶠ i in U, E.Bounds i (N i) (max M cap) C) ∧
    ∃ S : Sampler U N (fun i => ↥(t i)),
      letI := S.baseTop K
      letI := E.classTop S
      Generic (FieldAt U K) (FieldAt (E.classU S) K) (FieldAt S.V K) (E.z S) (E.equation S p D) D := by
  obtain ⟨G, hbad, hf, S, hs⟩ := exists_groups J hg htrim ha hc
  refine ⟨G.kept, G.polys, G.sub, hbad, ?_, ?_, G.relations, G.eventually_bounds ha hc, S, hs⟩
  · simpa only [Groups.Record, Fintype.card_coe] using G.density hf
  · intro i
    refine ⟨fun l hl => ?_, fun _ hl => G.polys_unused hl⟩
    obtain ⟨hmem, hcert⟩ := G.anchor_spec i l hl
    exact ⟨_, hmem, hcert, congrFun (G.polys_used hl) 0, congrFun (G.polys_used hl) 1⟩

end Endpoints
end
end Erdos104.CollisionESJoin
