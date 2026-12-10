import Submission.Proof.Work.SkewCertificate
import Submission.Proof.Work.RealCoordRank
import Submission.Proof.Work.DictFinite

/-! # Projection dimension of the high labels of a real bare wall

`highLabels W` is a set in the original real label coordinates, not a set of
formal generic points. Only `ProjectionDicts K W` is used to bound its dimension.
The projection dictionaries used later for degree bounds can be over a different
field (in particular the specialized parameter field, or `ℝ`).
-/
namespace Erdos1083.BareRankGlue
open RealRank SkewWall MvPolynomial Algebra Set
open scoped Matrix
noncomputable section

variable {ι σ τ J K F : Type*}

/-- An enumerated coordinate projection, as in the real QE rank test. -/
def HasOpen (S : Set (σ → ℝ)) (k : ℕ) : Prop :=
  ∃ f : Fin k ↪ σ, (interior (project f S)).Nonempty

private theorem open_comp [Fintype τ] [Fintype J] {S : Set (σ → ℝ)}
    (f : τ → σ) (e : J ↪ τ) (h : (interior (project f S)).Nonempty) :
    (interior (project (f ∘ e) S)).Nonempty := by
  let L := LinearMap.funLeft ℝ ℝ (e : J → τ)
  have ho : IsOpenMap L := L.isOpenMap_of_finiteDimensional e.injective.surjective_comp_right
  have h' : (interior (project e (project f S))).Nonempty :=
    (h.image L).mono (ho.image_interior_subset _)
  simpa only [project,image_image,Function.comp_def] using h'

lemma HasOpen.of_le {S : Set (σ → ℝ)} {k m : ℕ} (h : HasOpen S m) (hle : k ≤ m) :
    HasOpen S k := by
  obtain ⟨f,hf⟩ := h
  exact ⟨(Fin.castLEEmb hle).trans f, open_comp f (Fin.castLEEmb hle) hf⟩

private def enumRange {k : ℕ} (f : Fin k ↪ σ) : Fin k ≃ Finset.univ.map f :=
  (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := Fin k))).symm.trans (Finset.equivMap f Finset.univ)

private lemma enumRange_inv {k : ℕ} (f : Fin k ↪ σ) :
    (f : Fin k → σ) ∘ (enumRange f).symm = (fun p : Finset.univ.map f ↦ (p : σ)) := by
  funext i
  exact congrArg Subtype.val ((enumRange f).apply_symm_apply i)

/-- The `Fin k ↪ σ` test and the active-finset definition query exactly the same rank,
including rank zero (the empty set has no open projection of size zero). -/
theorem hasOpen_iff_active [Fintype σ] (S : Set (σ → ℝ)) (k : ℕ) :
    HasOpen S k ↔ ∃ I ∈ active S, I.card = k := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    let I := Finset.univ.map f
    refine ⟨I,mem_active.mpr ?_,by simp [I]⟩
    unfold OpenProjection
    rw [← enumRange_inv f]
    exact open_comp f (enumRange f).symm.toEmbedding hf
  · rintro ⟨I,hI,rfl⟩
    let e := I.equivFin.symm.toEmbedding
    exact ⟨e.trans (Function.Embedding.subtype _),open_comp _ e (mem_active.mp hI)⟩

/-- Turn pointwise upper ranks into an upper bound on the projection dimension of ANY set.
No dictionary for that set is required in this direction. -/
theorem dim_le_of_rank [Fintype σ] [Field K] [Algebra K ℝ] [Countable K]
    {S : Set (σ → ℝ)} {h : ℕ} (H : ∀ x ∈ S, trdeg K (PointField K x) ≤ h) : dim S ≤ h := by
  apply Finset.sup_le
  intro I hi
  obtain ⟨x,hx,hI⟩ := rank_point_of_open (K := K) (fun j : I ↦ (j : σ)) (mem_active.mp hi)
  simpa using hI.trans (H x hx)

variable [Fintype ι]

/-- The actual real matrix trace, intersected with the wall before projecting. -/
def Trace (W : Set (ι × ι → ℝ)) (l s : ι → ℝ) : Set (ι × ι → ℝ) :=
  {M | M ∈ W ∧ ∃ w : ι → ℝ, s ⬝ᵥ w = 1 ∧ M = wedge l w}

def Normalized (l s : ι → ℝ) : Prop :=
  l ≠ 0 ∧ l ⬝ᵥ s = 0 ∧ ∃ i, l i = 1 ∨ s i = 1

abbrev halfUp (z : ℕ) := (z+1)/2

/-- `q = Sum.elim l s` is tested in one of the allowed projective normalizations. -/
def highLabelsAt (W : Set (ι × ι → ℝ)) (k : ℕ) : Set (ι ⊕ ι → ℝ) :=
  {q | Normalized (q ∘ Sum.inl) (q ∘ Sum.inr) ∧ HasOpen (Trace W (q ∘ Sum.inl) (q ∘ Sum.inr)) k}

abbrev highLabels (W : Set (ι × ι → ℝ)) := highLabelsAt W (halfUp (dim W))

@[simp] lemma mem_highLabelsAt (W : Set (ι × ι → ℝ)) (k : ℕ) (l s : ι → ℝ) :
    projectCoords l s ∈ highLabelsAt W k ↔ Normalized l s ∧ HasOpen (Trace W l s) k := Iff.rfl

variable {W : Set (ι × ι → ℝ)} {l s : ι → ℝ} {k z : ℕ}
variable [Field K] [Algebra K ℝ]

/-- Select a true witness generic **over the whole fixed label**, not just over `K`. -/
theorem witness_of_openTrace [Countable K] (h : HasOpen (Trace W l s) k) :
    ∃ w, wedge l w ∈ W ∧ s ⬝ᵥ w = 1 ∧ (k : Cardinal) ≤
      trdeg (PointField K (projectCoords l s)) (PointField (PointField K (projectCoords l s)) (wedge l w)) := by
  let L := PointField K (projectCoords l s)
  let : Countable L := countable_pointField (K := K) _
  obtain ⟨f,hf⟩ := h
  obtain ⟨M,⟨hW,w,hw,rfl⟩,hr⟩ := rank_point_of_open (K := L) f hf
  exact ⟨w,hW,hw,by simpa using hr⟩

/-- The relative upper bound uses the *same* field as the generic witness selection. -/
theorem relative_witness_le (hl : l ≠ 0) (he : l ⬝ᵥ s = 0) (w : ι → ℝ) (hw : s ⬝ᵥ w = 1) :
    trdeg (PointField K (projectCoords l s)) (PointField (PointField K (projectCoords l s)) (wedge l w))
      ≤ ((Fintype.card ι - 2 : ℕ) : Cardinal) := by
  classical
  let L := PointField K (projectCoords l s)
  let x (i : ι ⊕ ι) : L := ⟨_,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  let l' := x ∘ Sum.inl
  let s' := x ∘ Sum.inr
  have hl' : l' ≠ 0 := fun h ↦ hl (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  have he' : s' ⬝ᵥ l' = 0 := by
    apply L.val.injective
    simp only [dotProduct,map_zero,map_sum,map_mul]
    exact (dotProduct_comm s l).trans he
  exact witness_rank_le l' s' hl' he' w hw

/-- At and above the root threshold no normalized label can be high, for ANY wall. -/
theorem highLabelsAt_empty (hk : Fintype.card ι - 2 < k) : highLabelsAt W k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro q ⟨⟨hl,he,_⟩,ho⟩
  obtain ⟨w,_,hw,hr⟩ := witness_of_openTrace (K := ℚ) ho
  have H := hr.trans (relative_witness_le (K := ℚ) hl he w hw)
  exact hk.not_ge (by exact_mod_cast H)

theorem highLabels_root (hn : 3 ≤ Fintype.card ι) (hz : 2 * Fintype.card ι - 3 ≤ dim W) :
    highLabels W = ∅ := highLabelsAt_empty (by dsimp [halfUp]; omega)

/-- `z` may be an upper bound, not necessarily the exact wall dimension. The borderline
`z = 2n-4` uses `bare_wall` just as the smaller dimensions do. -/
theorem high_rank [Countable K] (hn : 3 ≤ Fintype.card ι) (hW : ProjectionDicts K W)
    (hz : dim W ≤ z) (q : ι ⊕ ι → ℝ) (hq : q ∈ highLabelsAt W (halfUp z)) :
    trdeg K (PointField K q) ≤ ((2 * Fintype.card ι - 4 : ℕ) : Cardinal) := by
  by_cases hz' : z ≤ 2 * Fintype.card ι - 4
  · let l := q ∘ Sum.inl
    let s := q ∘ Sum.inr
    have hq' : projectCoords l s = q := by funext i; cases i <;> rfl
    obtain ⟨⟨hl,he,hnorm⟩,hopen⟩ := hq
    obtain ⟨w,hM,hw,hr⟩ := witness_of_openTrace (K := K) hopen
    have : CharZero K := (algebraMap K ℝ).charZero
    rw [← hq']
    exact bare_wall hn z hz' l s w hl he hnorm hw ((rank_le_dim hW hM).trans (by exact_mod_cast hz)) hr
  · rw [highLabelsAt_empty (by dsimp [halfUp]; omega)] at hq
    exact hq.elim

/-- Set-level projection dimension. There is no high-locus dictionary hypothesis and no
properness assumption: the locus is empty in the remaining root case. -/
theorem dim_highLabels [Countable K] (hn : 3 ≤ Fintype.card ι) (hW : ProjectionDicts K W) :
    dim (highLabels W) ≤ 2 * Fintype.card ι - 4 :=
  dim_le_of_rank (high_rank hn hW le_rfl)

/-- An open enumerated projection is counted by `RealRank.dim`. -/
lemma HasOpen.le_dim [Fintype σ] {S : Set (σ → ℝ)} {m : ℕ} (hm : HasOpen S m) : m ≤ dim S := by
  obtain ⟨I,hI,rfl⟩ := (hasOpen_iff_active S m).mp hm
  exact Finset.le_sup (f := Finset.card) hI

/-- A non-high trace has dimension strictly below a positive threshold. The condition
`0 < k` is necessary here since `dim ∅ = 0`. It is not needed for the vanisher below. -/
lemma dim_lt_of_not_hasOpen [Fintype σ] {S : Set (σ → ℝ)} (hk : 0 < k) (h : ¬ HasOpen S k) :
    dim S < k := by
  suffices H : dim S ≤ k-1 by omega
  apply Finset.sup_le
  intro I hI
  have H := (hasOpen_iff_active S I.card).mpr ⟨I,hI,rfl⟩
  have := mt H.of_le h
  omega

section Vanishers
variable [Field F] [Algebra F ℝ] {A D B j : ℕ} {S : Set (σ → ℝ)}

/-- After specialization: one common degree budget for the empty-interior projections.
This is an input format for bounded real elimination, not an assumption about ranks. -/
def RelationsAt (F : Type*) [Field F] [Algebra F ℝ] (S : Set (σ → ℝ)) (k B : ℕ) : Prop :=
  ∀ f : Fin k ↪ σ, interior (project f S) = ∅ → ∃ p : MvPolynomial (Fin k) F,
    p ≠ 0 ∧ p.totalDegree ≤ B ∧ ∀ y ∈ project f S, aeval y p = 0

/-- Separate size and degree bounds on the specialized sign dictionaries suffice. -/
theorem relations_of_dicts
    (H : ∀ f : Fin k ↪ σ, BoundedDict F (project f S) A D) : RelationsAt F S k (A*D) := by
  intro f hi
  obtain ⟨T,hT,hA,hD⟩ := H f
  obtain ⟨p,hp,hd,hz⟩ := vanisher hT (not_nonempty_iff_eq_empty.mpr hi) hD
  exact ⟨p,hp,hd.trans (Nat.mul_le_mul_right _ hA),hz⟩

/-- Use a uniform vanisher on coordinate *subsets* (the real QE `allCoordinateRelations`
interface) without rerunning elimination for an enumeration of those coordinates. -/
theorem relations_of_finsets (H : ∀ I : Finset σ,
    interior (project ((↑) : I → σ) S) = ∅ → ∃ p : MvPolynomial I F, p ≠ 0 ∧ p.totalDegree ≤ B ∧
      ∀ y ∈ project ((↑) : I → σ) S, aeval y p = 0) : RelationsAt F S k B := by
  intro f hf
  let I := Finset.univ.map f
  let e := enumRange f
  obtain ⟨p,hp,hd,hz⟩ := H I (not_nonempty_iff_eq_empty.mp (fun hi ↦
    (not_nonempty_iff_eq_empty.mpr hf) (open_comp ((↑) : I → σ) e.toEmbedding hi)))
  refine ⟨rename e.symm p,(map_ne_zero_iff _ (rename_injective _ e.symm.injective)).mpr hp,
    (totalDegree_rename_le _ _).trans hd,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [aeval_rename,Function.comp_assoc,enumRange_inv]
  exact hz _ ⟨x,hx,rfl⟩

/-- Set version of the real-coefficient finite-sample `Trace.WallDep` contract. -/
def WallDep (S : Set (σ → ℝ)) (j B : ℕ) : Prop := ∀ f : Fin (j+1) ↪ σ,
  ∃ p : MvPolynomial (Fin (j+1)) ℝ, p ≠ 0 ∧ p.totalDegree ≤ B ∧ ∀ x ∈ S, eval (x ∘ f) p = 0

/-- Restrict to samples in an actual coordinate image, e.g. finite points in a Ham chart.
The same degree bound works; this does not bound just the rank of the sample. -/
theorem WallDep.of_subset_project (H : WallDep S j B) (e : τ ↪ σ) {E : Set (τ → ℝ)}
    (hE : E ⊆ project e S) : WallDep E j B := by
  intro f
  obtain ⟨p,hp,hd,hz⟩ := H (f.trans e)
  refine ⟨p,hp,hd,fun y hy ↦ ?_⟩
  obtain ⟨x,hx,rfl⟩ := hE hy
  exact hz x hx

/-- Even when `k=0`, failure of the size-`k` test excludes *all* larger open projections.
Specialization is already done, so the coefficient field need not be countable. -/
theorem wallDep_of_not_hasOpen (hlow : ¬ HasOpen S k) (hj : k ≤ j+1)
    (H : RelationsAt F S (j+1) B) : WallDep S j B := by
  intro f
  obtain ⟨p,hp,hd,hz⟩ := H f (not_nonempty_iff_eq_empty.mp (fun ho ↦
    hlow ((show HasOpen S (j+1) from ⟨f,ho⟩).of_le hj)))
  let g := algebraMap F ℝ
  refine ⟨MvPolynomial.map g p,(map_ne_zero_iff _ (MvPolynomial.map_injective g g.injective)).mpr hp,
    ?_,fun x hx ↦ (eval_map g _ p).trans (hz _ ⟨x,hx,rfl⟩)⟩
  simpa only [totalDegree,support_map_of_injective _ g.injective] using hd

/-- A single bounded polynomial per projection of the entire high-parameter locus. -/
theorem high_wallDep [Countable K] (hn : 3 ≤ Fintype.card ι) (hW : ProjectionDicts K W)
    (H : RelationsAt F (highLabels W) ((2 * Fintype.card ι - 4)+1) B) :
    WallDep (highLabels W) (2 * Fintype.card ι - 4) B :=
  wallDep_of_not_hasOpen (fun ho ↦ (Nat.not_succ_le_self _) (ho.le_dim.trans (dim_highLabels hn hW)))
    le_rfl H

/-- On the exact threshold slots one can keep the polynomial over the specialized field,
even at threshold zero. -/
theorem low_threshold_relation (hN : Normalized l s) (hlow : projectCoords l s ∉ highLabelsAt W k)
    (H : RelationsAt F (Trace W l s) k B) (f : Fin k ↪ ι × ι) :
    ∃ p : MvPolynomial (Fin k) F, p ≠ 0 ∧ p.totalDegree ≤ B ∧ ∀ M ∈ Trace W l s, aeval (M ∘ f) p = 0 := by
  obtain ⟨p,hp,hd,hz⟩ := H f (not_nonempty_iff_eq_empty.mp (fun ho ↦
    hlow ((mem_highLabelsAt ..).mpr ⟨hN,f,ho⟩)))
  exact ⟨p,hp,hd,fun M hM ↦ hz _ ⟨M,hM,rfl⟩⟩

/-- Each normalized low label has an actual projection vanisher on *its whole trace*.
The uniform bound `B` may be supplied before selecting the label, while `F` can vary with it. -/
theorem low_wallDep (hN : Normalized l s) (hlow : projectCoords l s ∉ highLabels W)
    (H : RelationsAt F (Trace W l s) ((halfUp (dim W)-1)+1) B) :
    WallDep (Trace W l s) (halfUp (dim W)-1) B :=
  wallDep_of_not_hasOpen (fun ho ↦ hlow ((mem_highLabelsAt ..).mpr ⟨hN,ho⟩)) (by omega) H

end Vanishers

section Cone
/-- The full real cone (including its vertex), in matrix-entry coordinates. -/
def simpleCone (ι : Type*) : Set (ι × ι → ℝ) := {M | ∃ a b : ι → ℝ, M = wedge a b}

/-- The pivot and its two wings generate all coordinates of a nonzero simple matrix. -/
theorem simple_rank_le (hn : 2 ≤ Fintype.card ι) (a b : ι → ℝ) :
    trdeg K (PointField K (wedge a b)) ≤ ((2 * Fintype.card ι - 3 : ℕ) : Cardinal) := by
  classical
  by_cases h : wedge a b = 0
  · let t (_ : Fin (2 * Fintype.card ι - 3)) := (0 : ℝ)
    simpa only [Fintype.card_fin] using trdeg_le_of_parameters (K := K) (wedge a b) t
      (fun i ↦ by rw [h]; exact isAlgebraic_zero)
  obtain ⟨⟨i,j⟩,hp⟩ := Function.ne_iff.mp h
  change wedge a b (i,j) ≠ 0 at hp
  have hij : i ≠ j := by rintro rfl; simp [wedge] at hp
  let t := wedge a b ∘ pairIndex i j
  let L := PointField K t
  have ht (v : Slots i j) : t v ∈ L := IntermediateField.subset_adjoin _ _ ⟨v,rfl⟩
  have rows (r : ι) : wedge a b (i,r) ∈ L ∧ wedge a b (j,r) ∈ L := by
    by_cases hi : r = i
    · subst r
      rw [show wedge a b (j,i) = -wedge a b (i,j) by simp [wedge]]
      exact ⟨by simp [wedge],L.neg_mem (ht none)⟩
    by_cases hj : r = j
    · subst r
      exact ⟨ht none,by simp [wedge]⟩
    have hr : r ∈ Free i j := by simp [Free,hi,hj]
    exact ⟨ht (some (.inl ⟨r,hr⟩)),ht (some (.inr ⟨r,hr⟩))⟩
  have hmem (r c : ι) : wedge a b (r,c) ∈ L := by
    rw [show wedge a b (r,c) = (wedge a b (i,r) * wedge a b (j,c) -
      wedge a b (i,c) * wedge a b (j,r)) / wedge a b (i,j) by
        apply (eq_div_iff hp).mpr; dsimp [wedge]; ring]
    exact L.div_mem (L.sub_mem (L.mul_mem (rows r).1 (rows c).2) (L.mul_mem (rows c).1 (rows r).2))
      (ht none)
  have H := trdeg_le_of_parameters (K := K) (wedge a b) t
    (fun p ↦ isAlgebraic_algebraMap (⟨_,hmem p.1 p.2⟩ : L))
  rwa [card_slots i j hij,show 2*(Fintype.card ι-2)+1 = 2*Fintype.card ι-3 by omega] at H

/-- Exact root dimension, without dictionaries even for the cone itself. -/
theorem dim_simpleCone (hn : 2 ≤ Fintype.card ι) : dim (simpleCone ι) = 2 * Fintype.card ι - 3 := by
  classical
  apply le_antisymm
  · apply dim_le_of_rank (K := ℚ)
    rintro _ ⟨a,b,rfl⟩
    exact simple_rank_le hn a b
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ι by omega)
  have hinj : Function.Injective (pairIndex i j) := by
    intro u v huv
    by_contra hn'
    let x (r : Slots i j) : ℝ := if r = u then 1 else 2
    obtain ⟨a,b,hab⟩ := realize_slots i j hij x (by dsimp [x]; split <;> norm_num)
    have h : x u = x v := by rw [← hab]; exact congrArg (wedge a b) huv
    norm_num [x,Ne.symm hn'] at h
  let f : Slots i j ↪ ι × ι := ⟨_,hinj⟩
  have ho : (interior (project f (simpleCone ι))).Nonempty := by
    let U := {x : Slots i j → ℝ | x none ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun (continuous_apply none) continuous_const
    have hsub : U ⊆ project f (simpleCone ι) := by
      intro x hx
      obtain ⟨a,b,hab⟩ := realize_slots i j hij x hx
      exact ⟨_,⟨a,b,rfl⟩,hab⟩
    apply Nonempty.mono (interior_mono hsub)
    rw [hU.interior_eq]
    exact ⟨fun _ ↦ 1,one_ne_zero⟩
  let e := (Fintype.equivFin (Slots i j)).symm.toEmbedding
  have h : HasOpen (simpleCone ι) (Fintype.card (Slots i j)) := ⟨e.trans f,open_comp f e ho⟩
  have H := h.le_dim
  rwa [card_slots i j hij,show 2*(Fintype.card ι-2)+1 = 2*Fintype.card ι-3 by omega] at H

theorem highLabels_simpleCone (hn : 3 ≤ Fintype.card ι) : highLabels (simpleCone ι) = ∅ :=
  highLabels_root hn (dim_simpleCone (by omega : 2 ≤ Fintype.card ι)).ge

end Cone
end
end Erdos1083.BareRankGlue
