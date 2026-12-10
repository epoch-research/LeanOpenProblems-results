import Submission.Proof.Work.RealResection
import Submission.Proof.Work.RQETactic
import Submission.Proof.Work.RQERealRank

/-! # Readout of a fresh real resection

All section rows use the *old*, fixed ambient coordinates. The affine numerators and the
common affine denominator of the readout are arbitrary, even if chosen using the rows.
The dimension is `RealRank.dim` in the *output* slots. The format results concern the
actual real image with the pole and the zero vector excluded, not its closure.

* `dim_sectionImage_le_of_rank` needs no format assumption. Its field enlargement for the
  readout is separate from the section's independence hypothesis.
* `uniform_sectionImage_format` compiles the image and all coordinate-subset projections
  before choosing a common coefficient field, old support of fixed format, or linear data.
* `uniform_resection_charts` combines both results for a finite union: it builds an old
  countable rank field before the matrix, with no dependence on the later readout.
* `mem_sectionImage_of_smul` and `mem_sectionImage_of_old_submodule` cover homogeneous
  marker sites. The `pivotCover` results also accept charts given in deleted-pivot slots.
-/

noncomputable section
namespace Erdos1083.ResectionReadout8
open RealRank RealResection RQE Algebra Set

universe w
variable {I J D P : Type*}

/-- One finite coefficient tuple for both the origin shifts and the linear parts. -/
abbrev Coeff (J D : Type*) := (D × J) ⊕ D ⊕ J ⊕ Unit

def coeffs {R : Type*} (C : D → J → R) (b : D → R) (u : J → R) (t : R) : Coeff J D → R :=
  Sum.elim (Function.uncurry C) (Sum.elim b (Sum.elim u (fun _ => t)))

variable [Fintype J]

def affine (u : J → ℝ) (t : ℝ) (x : J → ℝ) : ℝ := (∑ i, u i * x i) + t

def readout (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ) (x : J → ℝ) : D → ℝ :=
  fun d => affine (C d) (b d) x / affine u t x

def sectionImage (A : I × J → ℝ) (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ)
    (S : Set (J → ℝ)) : Set (D → ℝ) :=
  readout C b u t '' {x ∈ S | x ≠ 0 ∧ Hit A x ∧ affine u t x ≠ 0}

section Rank
variable {K : Type*} [Field K] [Algebra K ℝ]

/-- Enlarging the base after choosing a site cannot increase its coordinate rank. -/
theorem rank_baseChange (F : IntermediateField K ℝ) (x : J → ℝ) :
    trdeg F (PointField F x) ≤ trdeg K (PointField K x) := by
  obtain ⟨T, he, hi⟩ := exists_basis_coords (K := F) x
  rw [he]
  simpa only [Fintype.card_coe] using rank_ge_of_indep (K := K) (x := x) ((↑) : T → J)
    (hi.restrictScalars (algebraMap K F).injective)

/-- An arbitrary rational readout criterion. The post-chosen parameters may be adjoined to
`K` with no independence premise; all output coordinates must lie in `K(a)(x)` at the site.
This is an upper bound, with neither injectivity nor finite fibers required. -/
theorem dim_image_le_of_mem_pointField [Countable K] [Fintype D] [Countable P]
    {S : Set (J → ℝ)} {h : ℕ} (hr : ∀ x ∈ S, trdeg K (PointField K x) ≤ h)
    (a : P → ℝ) (f : (J → ℝ) → D → ℝ)
    (hf : ∀ x ∈ S, ∀ d, f x d ∈ PointField (PointField K a) x) : dim (f '' S) ≤ h := by
  let F := PointField K a
  have : Countable F := countable_pointField _
  apply Finset.sup_le
  intro T hT
  obtain ⟨_, ⟨x, hx, rfl⟩, hlo⟩ := rank_point_of_open (K := F) _ (mem_active.mp hT)
  have hle : PointField F (f x) ≤ PointField F x :=
    IntermediateField.adjoin_le_iff.mpr (fun _ ⟨d, e⟩ => e ▸ hf x hx d)
  have H := hlo.trans ((trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion hle).injective).trans ((rank_baseChange F x).trans (hr x hx)))
  simpa only [Fintype.card_coe, Nat.cast_le] using H

private theorem readout_mem (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ) (x : J → ℝ) (d : D) :
    readout C b u t x d ∈ PointField (PointField K (coeffs C b u t)) x := by
  let F := PointField K (coeffs C b u t)
  let E := PointField F x
  have hc (i : Coeff J D) : coeffs C b u t i ∈ E :=
    E.algebraMap_mem (⟨_, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ : F)
  have hx (i : J) : x i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  apply E.div_mem <;> apply E.add_mem
  · exact E.sum_mem (fun i _ => E.mul_mem (hc (.inl (d,i))) (hx i))
  · exact hc (.inr (.inl d))
  · exact E.sum_mem (fun i _ => E.mul_mem (hc (.inr (.inr (.inl i)))) (hx i))
  · exact hc (.inr (.inr (.inr ())))

variable [Fintype I] [Fintype D]

/-- The codimension debit is taken over `K(A)`, *before* enlarging by the readout.
Only the rows need be independent over the old parameter field `K`. -/
theorem dim_sectionImage_le_of_rank [Countable K] (A : I × J → ℝ) (hi : AlgebraicIndependent K A)
    (S : Set (J → ℝ)) {h : ℕ} (hr : ∀ x ∈ S, trdeg K (PointField K x) ≤ h)
    (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ) :
    dim (sectionImage A C b u t S) ≤ h - Fintype.card I := by
  let F := PointField K A
  have : Countable F := countable_pointField A
  apply dim_image_le_of_mem_pointField (K := F) (a := coeffs C b u t)
  · rintro x ⟨hx, h0, hit, _⟩
    have H := (resection_rank A hi x h0 hit).trans (hr x hx)
    obtain ⟨T,he,_⟩ := exists_basis_coords (K := F) x
    change trdeg F (PointField F x) + Fintype.card I ≤ _ at H
    rw [he] at H ⊢
    have hc : T.card + Fintype.card I ≤ h := by exact_mod_cast H
    exact_mod_cast (show T.card ≤ h - Fintype.card I by omega)
  · exact fun x _ => readout_mem C b u t x

/-- Use projection dictionaries over the OLD field to take `h = dim S`. -/
theorem dim_sectionImage_le [Countable K] (A : I × J → ℝ) (hi : AlgebraicIndependent K A)
    (S : Set (J → ℝ)) (hS : ProjectionDicts K S)
    (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ) :
    dim (sectionImage A C b u t S) ≤ dim S - Fintype.card I :=
  dim_sectionImage_le_of_rank A hi S (fun _ hx => rank_le_dim hS hx) C b u t

/-- Chart-wise bounds do not add and there is no cardinality factor. All old charts use
one base for choosing `A`; no dictionary on the union is needed for this bound. -/
theorem dim_sectionImage_iUnion_le [Countable K] (A : I × J → ℝ) (hi : AlgebraicIndependent K A)
    (S : P → Set (J → ℝ)) {h : ℕ} (hr : ∀ p x, x ∈ S p → trdeg K (PointField K x) ≤ h)
    (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ) :
    dim (sectionImage A C b u t (⋃ p, S p)) ≤ h - Fintype.card I := by
  apply dim_sectionImage_le_of_rank A hi
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  exact hr p x hp

omit [Fintype D] in
/-- Strictly fewer old degrees than independent rows means the actual image is empty,
not just of (truncated natural) dimension zero. -/
theorem sectionImage_eq_empty_of_lt (A : I × J → ℝ) (hi : AlgebraicIndependent K A)
    (S : Set (J → ℝ)) {h : ℕ} (hr : ∀ x ∈ S, trdeg K (PointField K x) ≤ h)
    (hlt : h < Fintype.card I) (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ) :
    sectionImage A C b u t S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro y ⟨x, ⟨hx,h0,hit,_⟩, _⟩
  have H : (Fintype.card I : Cardinal) ≤ h :=
    le_add_self.trans ((resection_rank A hi x h0 hit).trans (hr x hx))
  exact hlt.not_ge (by exact_mod_cast H)

end Rank

section Site

private theorem affine_smul (u x : J → ℝ) (r : ℝ) : affine u 0 (r • x) = r * affine u 0 x := by
  simp only [affine, add_zero, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

/-- A true homogeneous site can use any scalar representative, not only the old pivot. -/
theorem readout_smul (C : D → J → ℝ) (u x : J → ℝ) {r : ℝ} (hr : r ≠ 0) :
    readout C 0 u 0 (r • x) = readout C 0 u 0 x := by
  funext d
  simp only [readout, Pi.zero_apply, affine_smul, mul_div_mul_left _ _ hr]

/-- Marker `m` is on the line of some old representative `x ∈ S`. It suffices to check the
kernel and non-pole conditions on `m`, not on the representative returned by the old chart. -/
theorem mem_sectionImage_of_smul {A : I × J → ℝ} (C : D → J → ℝ) {u x m : J → ℝ}
    {r : ℝ} {S : Set (J → ℝ)} (hx : x ∈ S) (hm : m = r • x) (hit : Hit A m)
    (hu : affine u 0 m ≠ 0) : readout C 0 u 0 m ∈ sectionImage A C 0 u 0 S := by
  subst m
  rw [affine_smul, mul_ne_zero_iff] at hu
  refine ⟨x, ⟨hx, ?_, ?_, hu.2⟩, (readout_smul C u x hu.1).symm⟩
  · rintro rfl
    simp [affine] at hu
  · intro i
    have he := affine_smul (fun j => A (i,j)) x r
    simp only [affine, add_zero, hit i] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hu.1

theorem sites_subset_sectionImage {A : I × J → ℝ} (C : D → J → ℝ) {u : J → ℝ}
    {M S : Set (J → ℝ)} (h : ∀ m ∈ M, ∃ x ∈ S, ∃ r : ℝ, m = r • x)
    (hit : ∀ m ∈ M, Hit A m) (hu : ∀ m ∈ M, affine u 0 m ≠ 0) :
    readout C 0 u 0 '' M ⊆ sectionImage A C 0 u 0 S := by
  rintro _ ⟨m,hm,rfl⟩
  obtain ⟨x,hx,r,he⟩ := h m hm
  exact mem_sectionImage_of_smul C hx he (hit m hm) (hu m hm)

/-- For an actual old carrier `U ⊆ Bad`, normalize a non-pole marker at one of its own
nonzero old coordinates. No conic or normalization hypothesis on the rest of `Bad` is needed. -/
theorem mem_sectionImage_of_old_submodule {A : I × J → ℝ} (C : D → J → ℝ) {u m : J → ℝ}
    {Bad : Set (J → ℝ)} {U : Submodule ℝ (J → ℝ)} (hU : (U : Set (J → ℝ)) ⊆ Bad) (hm : m ∈ U)
    (hit : Hit A m) (hu : affine u 0 m ≠ 0) : readout C 0 u 0 m ∈
      sectionImage A C 0 u 0 (⋃ p : J, Bad ∩ {x | x p = 1}) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp [affine] at hu
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hm0
  change m p ≠ 0 at hp
  let x := (m p)⁻¹ • m
  have hx : x p = 1 := by simp [x, Pi.smul_apply, hp]
  have hS : x ∈ ⋃ q : J, Bad ∩ {v | v q = 1} := mem_iUnion.mpr ⟨p,hU (U.smul_mem _ hm),hx⟩
  exact mem_sectionImage_of_smul (r := m p) C hS (by simp [x, smul_smul, hp]) hit hu

end Site

section Format
variable {ρ R : Type*} [CommRing R]

abbrev Inputs (ρ I J D : Type*) := ρ ⊕ (I × J) ⊕ Coeff J D

def pack {L : Type*} (a : ρ → L) (A : I × J → L) (C : D → J → L) (b : D → L) (u : J → L)
    (t : L) : Inputs ρ I J D → L := Sum.elim a (Sum.elim A (coeffs C b u t))

/-- All old controls, all rows, the shared readout and the new label are free at once.
There is just one real existential witness `x` shared by all of the tests. -/
def sectionFamily (Old : (ρ ⊕ J → ℝ) → Prop) (v : Inputs ρ I J D ⊕ D → ℝ) : Prop :=
  v ∘ Sum.inr ∈ sectionImage (fun ij => v (.inl (.inr (.inl ij))))
    (fun d i => v (.inl (.inr (.inr (.inl (d,i)))))) (fun d => v (.inl (.inr (.inr (.inr (.inl d))))))
    (fun i => v (.inl (.inr (.inr (.inr (.inr (.inl i))))))) (v (.inl (.inr (.inr (.inr (.inr (.inr ())))))))
    (fiberSet Old (fun i => v (.inl (.inl i))))

/-- Exact fiber semantics, also after transport of the input coefficients to the reals. -/
theorem fiber_sectionFamily (g : R →+* ℝ) (Old : (ρ ⊕ J → ℝ) → Prop) (a : ρ → R)
    (A : I × J → R) (C : D → J → R) (b : D → R) (u : J → R) (t : R) :
    fiberSet (sectionFamily Old) (g ∘ pack a A C b u t) =
      sectionImage (g ∘ A) (fun d => g ∘ C d) (g ∘ b) (g ∘ u) (g t) (fiberSet Old (g ∘ a)) := rfl

variable [Finite I] [Finite D]

theorem sectionFamily_sa (g : R →+* ℝ) {Old : (ρ ⊕ J → ℝ) → Prop} (H : Semialgebraic g Old) :
    Semialgebraic g (sectionFamily (I := I) (D := D) Old) := by
  unfold sectionFamily sectionImage
  simp only [mem_image, mem_ofPred_eq, fiberSet, Function.ne_iff, Pi.zero_apply,
    Hit, funext_iff, readout, affine, Function.comp_apply]
  apply Semialgebraic.existsVec
  apply Semialgebraic.and
  · apply Semialgebraic.and
    · apply H.preimage
      rintro (c|j) <;> exact Semiscalar.coord _ _
    · real_semialgebraic
  · real_semialgebraic

/-- Both the full set and each of its actual coordinate images have the same budget. -/
abbrev Format (L : Type*) [Field L] [Algebra L ℝ] (S : Set (D → ℝ)) (B : ℕ) :=
  HasFormat (algebraMap L ℝ) S B ∧ BoundedProjectionDicts L S B

private theorem format_of_projected {L : Type*} [Field L] [Algebra L ℝ] {S : Set (D → ℝ)} {B : ℕ}
    (H : BoundedProjectionDicts L S B) : Format L S B := by
  have h := H.embedding (Function.Embedding.refl D)
  change BoundedDict L (id '' S) B B at h
  exact ⟨hasFormat_iff_boundedDict.mpr (by simpa only [image_id] using h), H⟩

/-- Convenient unbundled geometry, with coefficients supplied in any common field `L`.
Take `L = ℝ` to use arbitrary real arrays without coefficient conversions. -/
abbrev imageOver (L : Type*) [Field L] [Algebra L ℝ] (A : I × J → L) (C : D → J → L) (b : D → L)
    (u : J → L) (t : L) (S : Set (J → ℝ)) : Set (D → ℝ) :=
  sectionImage (algebraMap L ℝ ∘ A) (fun d => algebraMap L ℝ ∘ C d) (algebraMap L ℝ ∘ b)
    (algebraMap L ℝ ∘ u) (algebraMap L ℝ t) S

/-- Compile before choosing even the common coefficient field. No genericity is needed
for format. `uniform_projectDicts` uses QE on the joint family and `uniform_fiberDictionary`.
The rank base for `dim_sectionImage_le_of_rank` need NOT be this coefficient field. -/
theorem uniform_sectionFamily (I D : Type*) [Finite I] [Finite D] {Old : (ρ ⊕ J → ℝ) → Prop}
    (H : Semialgebraic (Int.castRingHom ℝ) Old) :
    ∃ B : ℕ, ∀ (L : Type w) [Field L] [Algebra L ℝ] (a : ρ → L) (A : I × J → L)
      (C : D → J → L) (b : D → L) (u : J → L) (t : L),
      Format L (imageOver L A C b u t (fiberSet Old (algebraMap L ℝ ∘ a))) B := by
  obtain ⟨B,hB⟩ := (sectionFamily_sa (I := I) (D := D) _ H).uniform_projectDicts _
  refine ⟨B, fun L _ _ a A C b u t => format_of_projected ?_⟩
  exact hB L (Int.castRingHom L) (RingHom.ext_int ..) (pack a A C b u t)

/-- Fix only the arities and the OLD sign format, not a formula, truth table, field or
coefficients. The output tests are over the supplied coefficient field; the image is real. -/
theorem uniform_sectionImage_format (I J D : Type*) [Finite I] [Fintype J] [Finite D] (n : ℕ) :
    ∃ B : ℕ, ∀ (L : Type w) [Field L] [Algebra L ℝ] (S : Set (J → ℝ)),
      HasFormat (algebraMap L ℝ) S n → ∀ (A : I × J → L) (C : D → J → L) (b : D → L)
      (u : J → L) (t : L), Format L (imageOver L A C b u t S) B := by
  obtain ⟨B,H⟩ := uniform_sectionFamily I D (semialgebraic_universal J n)
  refine ⟨B, fun L _ _ S hS A C b u t => ?_⟩
  obtain ⟨a,rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  exact H L a A C b u t

end Format

section Charts

/-- A finite list of independently coded old supports in the same ambient slots.
The budget may depend on the chart arity `P`; the dimension debit never does. -/
theorem uniform_sectionImage_iUnion_format (I J D P : Type*) [Finite I] [Fintype J] [Finite D]
    [Finite P] (n : ℕ) : ∃ B : ℕ, ∀ (L : Type w) [Field L] [Algebra L ℝ] (S : P → Set (J → ℝ)),
    (∀ p, HasFormat (algebraMap L ℝ) (S p) n) → ∀ (A : I × J → L) (C : D → J → L) (b : D → L)
    (u : J → L) (t : L), Format L (imageOver L A C b u t (⋃ p, S p)) B := by
  let Old (v : (P × Slots J n) ⊕ J → ℝ) := ∃ p : P, universal J n (Sum.elim (fun c => v (.inl (p,c))) (v ∘ Sum.inr))
  have sa : Semialgebraic (Int.castRingHom ℝ) Old := by
    apply Semialgebraic.finite_ex
    intro p
    apply (semialgebraic_universal J n).preimage
    rintro (c|j) <;> exact Semiscalar.coord _ _
  obtain ⟨B,H⟩ := uniform_sectionFamily I D sa
  refine ⟨B, fun L _ _ S hS A C b u t => ?_⟩
  choose a ha using fun p => (hasFormat_iff_exists_code _ _ _).mp (hS p)
  have he : fiberSet Old (algebraMap L ℝ ∘ Function.uncurry a) = ⋃ p, S p := by
    ext x
    change (∃ p, x ∈ fiberSet (universal J n) (algebraMap L ℝ ∘ a p)) ↔ _
    simp only [ha, mem_iUnion]
  rw [← he]
  exact H L _ A C b u t

/-- Parameter order suitable for old `Bad ∩ {x | grade_p x = 1}` charts: the budget is
fixed first; then choose ONE countable field over the caller's base using *only* old codes.
All future independent rows and arbitrary readouts work, including ones chosen using the sites. -/
theorem uniform_resection_charts (I J D P : Type*) [Fintype I] [Fintype J] [Fintype D] [Finite P]
    (n : ℕ) : ∃ B : ℕ, ∀ (K₀ : Type w) [Field K₀] [Algebra K₀ ℝ] [Countable K₀]
    (S : P → Set (J → ℝ)), (∀ p, HasFormat (RingHom.id ℝ) (S p) n) →
    ∃ F : IntermediateField K₀ ℝ, Countable F ∧ ∀ (h : ℕ), (∀ p, dim (S p) ≤ h) →
      ∀ (A : I × J → ℝ), AlgebraicIndependent F A → ∀ (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ),
      dim (sectionImage A C b u t (⋃ p, S p)) ≤ h - Fintype.card I ∧
      Format ℝ (sectionImage A C b u t (⋃ p, S p)) B := by
  obtain ⟨B,H⟩ := uniform_sectionImage_iUnion_format I J D P n
  refine ⟨B, fun K₀ _ _ _ S hf => ?_⟩
  choose a ha using fun p => (hasFormat_iff_exists_code _ _ _).mp (hf p)
  let F := PointField K₀ (Function.uncurry a)
  have hcount : Countable F := countable_pointField _
  have model (p : P) : HasFormat (algebraMap F ℝ) (S p) n :=
    (hasFormat_iff_exists_code _ _ _).mpr ⟨fun c =>
      ⟨a p c, IntermediateField.subset_adjoin K₀ _ ⟨(p,c),rfl⟩⟩, ha p⟩
  refine ⟨F,hcount,fun h hd A hi C b u t => ⟨?_, H ℝ S hf A C b u t⟩⟩
  apply dim_sectionImage_iUnion_le A hi
  intro p x hx
  obtain ⟨T,hT⟩ := model p
  apply (rank_le_dim hT.semialgebraic.projectionDicts hx).trans
  exact_mod_cast hd p

/-- Deleted slots of an old coordinate chart. -/
abbrev Away (p : J) := {j : J // j ≠ p}

def pivotCover (S : (p : J) → Set (Away p → ℝ)) : Set (J → ℝ) :=
  ⋃ p : J, {x | x p = 1 ∧ x ∘ ((↑) : Away p → J) ∈ S p}

omit [Fintype J] in
/-- Reinserting the unit pivot costs *no* transcendence degree. -/
theorem pointField_pivot (K : Type*) [Field K] [Algebra K ℝ] {p : J} {x : J → ℝ} (hp : x p = 1) :
    PointField K x = PointField K (x ∘ ((↑) : Away p → J)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    by_cases h : j = p
    · rw [h,hp]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨j,h⟩,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨j.val,rfl⟩

theorem dim_pivotCover_sectionImage_le {K : Type*} [Field K] [Algebra K ℝ] [Countable K]
    [Fintype I] [Fintype D] (A : I × J → ℝ) (hi : AlgebraicIndependent K A)
    (S : (p : J) → Set (Away p → ℝ)) {h : ℕ} (hr : ∀ p x, x ∈ S p → trdeg K (PointField K x) ≤ h)
    (C : D → J → ℝ) (b : D → ℝ) (u : J → ℝ) (t : ℝ) :
    dim (sectionImage A C b u t (pivotCover S)) ≤ h - Fintype.card I := by
  apply dim_sectionImage_iUnion_le A hi
  rintro p x ⟨hp,hx⟩
  rw [pointField_pivot K hp]
  exact hr p _ hx

/-- Native deleted-slot codes, one per old pivot. Coordinates are lifted back to `J`
*before* testing the same ambient section matrix and taking the post-graded readout. -/
theorem uniform_pivotCover_sectionImage_format (I J D : Type*) [Finite I] [Fintype J] [Finite D] (n : ℕ) :
    ∃ B : ℕ, ∀ (L : Type w) [Field L] [Algebra L ℝ] (S : (p : J) → Set (Away p → ℝ)),
    (∀ p, HasFormat (algebraMap L ℝ) (S p) n) → ∀ (A : I × J → L) (C : D → J → L) (b : D → L)
    (u : J → L) (t : L), Format L (imageOver L A C b u t (pivotCover S)) B := by
  let Old (v : (Sigma (fun p : J => Slots (Away p) n)) ⊕ J → ℝ) := ∃ p : J, v (.inr p) = 1 ∧
    universal (Away p) n (Sum.elim (fun c => v (.inl ⟨p,c⟩)) (fun i : Away p => v (.inr i.val)))
  have sa : Semialgebraic (Int.castRingHom ℝ) Old := by
    apply Semialgebraic.finite_ex
    intro p
    apply Semialgebraic.and
    · real_semialgebraic
    · apply (semialgebraic_universal (Away p) n).preimage
      rintro (c|j) <;> exact Semiscalar.coord _ _
  obtain ⟨B,H⟩ := uniform_sectionFamily I D sa
  refine ⟨B, fun L _ _ S hS A C b u t => ?_⟩
  choose a ha using fun p => (hasFormat_iff_exists_code _ _ _).mp (hS p)
  let v (s : Sigma (fun p : J => Slots (Away p) n)) := a s.1 s.2
  have he : fiberSet Old (algebraMap L ℝ ∘ v) = pivotCover S := by
    ext x
    change (∃ p, x p = 1 ∧ x ∘ ((↑) : Away p → J) ∈ fiberSet (universal (Away p) n) (algebraMap L ℝ ∘ a p)) ↔ _
    simp only [ha,pivotCover,mem_iUnion,mem_ofPred_eq]
  rw [← he]
  exact H L v A C b u t

end Charts
end Erdos1083.ResectionReadout8
