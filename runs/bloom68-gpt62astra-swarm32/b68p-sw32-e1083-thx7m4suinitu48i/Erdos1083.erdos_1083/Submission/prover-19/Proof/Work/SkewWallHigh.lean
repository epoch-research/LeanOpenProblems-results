import Submission.Proof.Work.SkewWallDim

/-! # Witness and label transcendence degrees at a high trace of a bare wall -/
namespace Erdos1083.SkewWall
open MvPolynomial Algebra Finset
open scoped Matrix
noncomputable section
variable {ι σ τ K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Full parameter rank of a tuple in its own coordinate field gives algebraic
independence of its coordinates *as elements in the ambient field*. -/
theorem independent_of_full_rank [Fintype σ] (t : σ → L)
    (h : (Fintype.card σ : Cardinal) ≤ trdeg K (FieldOf K t)) : AlgebraicIndependent K t := by
  let F := FieldOf K t
  let z (i : σ) : F := ⟨t i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have htop : IntermediateField.adjoin K (Set.range z) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map,← Set.range_comp,← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have hf : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range z)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,htop]
    infer_instance
  have : FaithfulSMul K F := (faithfulSMul_iff_algebraMap_injective K F).mpr (algebraMap K F).injective
  have hh := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K z (by
    simpa only [Cardinal.mk_fintype,Cardinal.lift_natCast,Cardinal.nat_le_lift_iff] using h)
  exact hh.1.map (f := F.val) F.val.injective.injOn

/-- Exchange the order of a pair of finite tuples in the coordinate tower. -/
theorem exchange_trdeg (x : σ → L) (y : τ → L) :
    trdeg K (FieldOf K x) + trdeg (FieldOf K x) (FieldOf (FieldOf K x) y) =
      trdeg K (FieldOf K y) + trdeg (FieldOf K y) (FieldOf (FieldOf K y) x) := by
  let F := FieldOf K x
  let G := FieldOf K y
  let A := FieldOf F y
  let B := FieldOf G x
  have : FaithfulSMul F A := (faithfulSMul_iff_algebraMap_injective F A).mpr (algebraMap F A).injective
  have : FaithfulSMul G B := (faithfulSMul_iff_algebraMap_injective G B).mpr (algebraMap G B).injective
  rw [trdeg_add_eq K F (A := A),trdeg_add_eq K G (A := B)]
  change trdeg K (A.restrictScalars K) = trdeg K (B.restrictScalars K)
  exact congrArg (fun U : IntermediateField K L ↦ trdeg K U)
    (IntermediateField.adjoin_adjoin_comm K (Set.range x) (Set.range y))

private lemma gen_mem (x : σ → L) (i) : x i ∈ FieldOf K x :=
  IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩

private lemma rank_le_card [Fintype σ] (x : σ → L) : trdeg K (FieldOf K x) ≤ Fintype.card σ :=
  trdeg_le_of_parameters _ x (fun i ↦ isAlgebraic_algebraMap (⟨_,gen_mem x i⟩ : FieldOf K x))

abbrev projectCoords (l s : ι → L) : ι ⊕ ι → L := Sum.elim l s

/-- A matching matrix with the true linear fiber equation determines the first
coordinate tuple from the second. The projective scale removes one more degree. -/
theorem label_over_witness [Fintype ι] (M : ι × ι → L) (l s : ι → L)
    (hs : s ≠ 0) (hnorm : ∃ i, l i=1 ∨ s i=1)
    (heq : ∀ i, l i = ∑ j, M (i,j) * s j) :
    trdeg (FieldOf K M) (FieldOf (FieldOf K M) (projectCoords l s)) ≤ ((Fintype.card ι - 1 : ℕ) : Cardinal) := by
  classical
  let F := FieldOf K M
  obtain ⟨p,hp⟩ : ∃ p, s p ≠ 0 := by simpa [Function.ne_iff] using hs
  let c := (s p)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hp
  let I := univ.erase p
  let t (j : I) := c * s j
  let G := FieldOf F t
  have hr (j : ι) : c * s j ∈ G := by
    by_cases hj : j=p
    · rw [hj,show c = _ from rfl,inv_mul_cancel₀ hp]; exact G.one_mem
    · exact gen_mem t (⟨j,mem_erase.mpr ⟨hj, mem_univ _⟩⟩ : I)
  have hd (j : ι) : c * l j ∈ G := by
    rw [heq,Finset.mul_sum]
    apply G.sum_mem
    intro k _
    rw [mul_left_comm]
    exact G.mul_mem (G.algebraMap_mem (⟨M (j,k),gen_mem M _⟩ : F)) (hr k)
  have cc : c ∈ G := by
    obtain ⟨i,hi|hi⟩ := hnorm <;> first | simpa [hi] using hd i | simpa [hi] using hr i
  have hm : ∀ i, projectCoords l s i ∈ G := by
    rintro (j|j) <;> first | exact (by simpa [hc] using G.mul_mem (G.inv_mem cc) (hd j)) |
                             exact (by simpa [hc] using G.mul_mem (G.inv_mem cc) (hr j))
  have hh := trdeg_le_of_parameters (K := F) (projectCoords l s) t (fun i ↦ isAlgebraic_algebraMap (⟨_,hm i⟩ : G))
  simpa [I] using hh

/-- Actual incidence relation on a simple witness provides the hypotheses of the
label dimension lemma. -/
theorem wedge_match [Fintype ι] (l s w : ι → L) (hl : l ⬝ᵥ s=0) (hw : s ⬝ᵥ w=1) (i) :
    l i = ∑ j, wedge l w (i,j) * s j := by
  simp only [wedge, sub_mul,Finset.sum_sub_distrib]
  simp_rw [show ∀ j, (l j * w i) * s j = w i * (l j*s j) by intro; ring, mul_assoc (l i)]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  change l i = l i * (w ⬝ᵥ s) - w i * (l ⬝ᵥ s)
  rw [dotProduct_comm w,hw,hl,mul_one,mul_zero,sub_zero]

/-- The entire lower-wall endpoint: an excess-dimensional witness trace in a
wall of dimension `z<2d-2` forces the normalized label to have codimension two.
Neither irreducibility nor a description of the wall over the moving label field
is assumed; the dimensions are pointwise in ANY extension of the cut field. -/
theorem low_wall_trdeg [Fintype ι] (hn : 3 ≤ Fintype.card ι) (z : ℕ)
    (hz : z ≤ 2 * Fintype.card ι - 5) (M : ι × ι → L) (l s : ι → L)
    (hs : s ≠ 0) (hnorm : ∃ i, l i=1 ∨ s i=1)
    (heq : ∀ i, l i = ∑ j, M (i,j) * s j) (hwall : trdeg K (FieldOf K M) ≤ z)
    (hhigh : (((z+1)/2 : ℕ) : Cardinal) ≤ trdeg (FieldOf K (projectCoords l s))
      (FieldOf (FieldOf K (projectCoords l s)) M)) :
    trdeg K (FieldOf K (projectCoords l s)) ≤ ((2 * Fintype.card ι - 4 : ℕ) : Cardinal) := by
  have ht := exchange_trdeg (K := K) (projectCoords l s) M
  have halg := label_over_witness (K := K) M l s hs hnorm heq
  obtain ⟨q,hq⟩ := Cardinal.lt_aleph0.mp ((rank_le_card (K := K) (projectCoords l s)).trans_lt
    Cardinal.natCast_lt_aleph0)
  have hlim := (add_le_add_right hhigh (trdeg K (FieldOf K (projectCoords l s)))).trans
    (ht.le.trans (add_le_add hwall halg))
  rw [hq] at hlim ⊢
  norm_cast at hlim ⊢
  omega

section Fiber
variable [Fintype ι] [DecidableEq ι]

/-- The standard affine chart of `F_q` sets one displacement-pivot coordinate of `w`
to zero using its kernel line, then solves one coordinate with the level-one equation. -/
abbrev Free (i j : ι) : Finset ι := univ \ {i,j}

private def plain (i j q : ι) : MvPolynomial (Free i j) K :=
  if h : q ∈ Free i j then X ⟨q,h⟩ else 0

private def rowChart (s : ι → K) (i j q : ι) : MvPolynomial (Free i j) K :=
  plain i j q + if q=j then C ((s j)⁻¹) * (1 - ∑ k, C (s k) * plain i j k) else 0

private def matrixChart (l s : ι → K) (i j : ι) (q : ι × ι) : MvPolynomial (Free i j) K :=
  C (l q.1) * rowChart s i j q.2 - C (l q.2) * rowChart s i j q.1

private def gauge (l z : ι → L) (i : ι) := z - (z i / l i) • l

omit [Fintype ι] [DecidableEq ι] in
private lemma gauge_coord (l z : ι → L) (i : ι) (hl : l i ≠ 0) : gauge l z i i = 0 := by
  simp [gauge,hl]

omit [Fintype ι] [DecidableEq ι] in
private lemma wedge_gauge (l z : ι → L) (i : ι) : wedge l (gauge l z i) = wedge l z := by
  funext p; simp [gauge,wedge,smul_eq_mul]; ring

omit [DecidableEq ι] in
private lemma dot_gauge {l s : ι → L} (z : ι → L) (i : ι) (hl : s ⬝ᵥ l = 0) :
    s ⬝ᵥ gauge l z i = s ⬝ᵥ z := by simp [gauge,dotProduct_sub,dotProduct_smul,hl]

private lemma render_row (s : ι → K) (i j : ι) (z : ι → L) (hi : z i=0) (hj : s j ≠ 0)
    (hz : (algebraMap K L ∘ s) ⬝ᵥ z = 1) (q : ι) :
    aeval (fun t : Free i j ↦ z t) (rowChart s i j q) = z q := by
  let f : Finset ι := Free i j
  let s' := algebraMap K L ∘ s
  let u (t : f) := z t
  have hu k : aeval u (plain (K := K) i j k) = (z - Pi.single j (z j) : ι → L) k := by
    by_cases h : k=j
    · subst k; simp [plain,Free]
    by_cases h' : k=i
    · subst k; simp [plain,Free,hi,h]
    · simp [plain,Free,h,h',u]
  have hsum : (∑ k, (algebraMap K L) (s k) * aeval u (plain (K := K) i j k)) =
      1 - s' j * z j := by
    simp_rw [hu]
    change s' ⬝ᵥ (z - Pi.single j (z j)) = _
    rw [dotProduct_sub,dotProduct_single,hz]
  change aeval u _ = _
  rw [rowChart,map_add,hu]
  split_ifs with h
  · subst q
    simp only [Pi.sub_apply,Pi.single_eq_same,sub_self,zero_add,map_mul,map_sub,map_one,map_sum,
      aeval_C,map_inv₀,hsum]
    change (s' j)⁻¹ * (1-(1 - s' j * z j)) = z j
    have hne : s' j ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hj
    field_simp; ring
  · simp [h]

private lemma render_matrix (l s : ι → K) (i j : ι) (hl : l i ≠ 0) (hj : s j ≠ 0)
    (he : (algebraMap K L ∘ s) ⬝ᵥ (algebraMap K L ∘ l) = 0) (z : ι → L)
    (hz : (algebraMap K L ∘ s) ⬝ᵥ z=1) (q : ι × ι) :
    aeval (fun t : Free i j ↦ gauge (algebraMap K L ∘ l) z i t) (matrixChart l s i j q) =
      wedge (algebraMap K L ∘ l) z q := by
  let l' := algebraMap K L ∘ l
  let t := gauge l' z i
  have ht : t i = 0 := gauge_coord l' z i ((map_ne_zero (algebraMap K L)).mpr hl)
  have hz' : (algebraMap K L ∘ s) ⬝ᵥ t = 1 := (dot_gauge z i he).trans hz
  have hr := render_row s i j t ht hj hz'
  change aeval (fun k : Free i j ↦ t k) _ = _
  simp only [matrixChart,map_sub,map_mul,aeval_C,hr]
  exact congrFun (wedge_gauge l' z i) q

private lemma poly_mem_field (x : σ → L) (p : MvPolynomial σ K) : aeval x p ∈ FieldOf K x := by
  let F := FieldOf K x
  let y (i : σ) : F := ⟨_,gen_mem x i⟩
  have hh := AlgHom.congr_fun (comp_aeval y F.val) p
  exact hh ▸ (aeval y p).property

private lemma free_card (i j : ι) (h : i≠j) : Fintype.card (Free i j) = Fintype.card ι-2 := by
  rw [Fintype.card_coe,Free,card_sdiff_of_subset (subset_univ _)]
  simp [h]

/-- At a chart pivot, witness entries are polynomials of only `n-2` free
parameters. This comparison also handles non-generic and smaller walls. -/
private lemma matrix_le_params (l s : ι → K) (i j : ι) (hl : l i ≠ 0) (hj : s j ≠ 0)
    (he : (algebraMap K L ∘ s) ⬝ᵥ (algebraMap K L ∘ l) = 0) (z : ι → L)
    (hz : (algebraMap K L ∘ s) ⬝ᵥ z=1) :
    trdeg K (FieldOf K (wedge (algebraMap K L ∘ l) z)) ≤
      trdeg K (FieldOf K (fun t : Free i j ↦ gauge (algebraMap K L ∘ l) z i t)) := by
  let H := FieldOf K (fun t : Free i j ↦ gauge (algebraMap K L ∘ l) z i t)
  have h : FieldOf K (wedge (algebraMap K L ∘ l) z) ≤ H := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨p,rfl⟩
    rw [← render_matrix l s i j hl hj he z hz p]
    exact poly_mem_field _ _)
  exact trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective

private lemma select_pivots (l s : ι → K) (hl : l ≠ 0) (hs : s ≠ 0) (he : s ⬝ᵥ l = 0) :
    ∃ i j, i ≠ j ∧ l i ≠ 0 ∧ s j ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, l i ≠ 0 := by simpa [Function.ne_iff] using hl
  by_contra! h
  have hn j (hj : j ≠ i) : s j=0 := h i j hj.symm hi
  have hh : s i * l i = 0 := by
    rw [← he, dotProduct,Finset.sum_eq_single i] <;> simp_all
  apply hs
  funext j
  by_cases hj : j=i
  · subst j; exact (mul_eq_zero.mp hh).resolve_right hi
  · exact hn j hj

/-- Projective normalization removes exactly two parameters from `w`: one
kernel line and one independent affine equation. -/
theorem witness_rank_le (l s : ι → K) (hl : l ≠ 0) (he : s ⬝ᵥ l = 0) (z : ι → L)
    (hz : (algebraMap K L ∘ s) ⬝ᵥ z = 1) :
    trdeg K (FieldOf K (wedge (algebraMap K L ∘ l) z)) ≤ ((Fintype.card ι-2 : ℕ) : Cardinal) := by
  have hn : s ≠ 0 := fun h ↦ by simp [h,dotProduct] at hz
  obtain ⟨i,j,hij,hi,hj⟩ := select_pivots l s hl hn he
  have he' : (algebraMap K L ∘ s) ⬝ᵥ (algebraMap K L ∘ l) = 0 := by
    simpa [dotProduct] using congrArg (algebraMap K L) he
  have hh := (matrix_le_params l s i j hi hj he' z hz).trans (rank_le_card _)
  rwa [free_card i j hij] at hh

/-- A witness with the full fiber transcendence degree in `Z(P)` forces
ALL witnesses of its label to belong to `Z(P)`. This replaces a geometric
irreducible-component/dimension inference by an explicit parametrization. -/
theorem fullTrace_of_witness_rank (P : MvPolynomial (ι × ι) K) (l s : ι → K)
    (hl : l ≠ 0) (he : s ⬝ᵥ l = 0) (z : ι → L) (hz : (algebraMap K L ∘ s) ⬝ᵥ z = 1)
    (hP : eval₂Hom (algebraMap K L) (wedge (algebraMap K L ∘ l) z) P = 0)
    (hhigh : ((Fintype.card ι-2 : ℕ) : Cardinal) ≤ trdeg K (FieldOf K (wedge (algebraMap K L ∘ l) z))) :
    FullTrace P (algebraMap K L ∘ l) (algebraMap K L ∘ s) := by
  have hn : s ≠ 0 := fun h ↦ by simp [h,dotProduct] at hz
  obtain ⟨i,j,hij,hi,hj⟩ := select_pivots l s hl hn he
  have he' : (algebraMap K L ∘ s) ⬝ᵥ (algebraMap K L ∘ l) = 0 := by
    simpa [dotProduct] using congrArg (algebraMap K L) he
  let t (z : ι → L) (q : Free i j) := gauge (algebraMap K L ∘ l) z i q
  have hi' : AlgebraicIndependent K (t z) := independent_of_full_rank _
    ((free_card i j hij) ▸ hhigh.trans (matrix_le_params l s i j hi hj he' z hz))
  let Q := bind₁ (matrixChart l s i j) P
  have evalQ (w : ι → L) (hw : (algebraMap K L ∘ s) ⬝ᵥ w = 1) :
      aeval (t w) Q = eval₂Hom (algebraMap K L) (wedge (algebraMap K L ∘ l) w) P := by
    dsimp only [Q]; rw [aeval_bind₁]
    exact congrArg (fun v ↦ aeval v P) (funext (render_matrix l s i j hi hj he' w hw))
  have hzero : Q = 0 := (algebraicIndependent_iff_injective_aeval.mp hi') ((evalQ _ hz).trans
    (hP.trans (map_zero _).symm))
  intro w hw
  rw [← evalQ w hw,hzero,map_zero]

end Fiber

/-- **All-wall bare-chart high-label theorem.** `z` is any proper wall dimension
in the simple chart (so `z≤2n-4`), and the last hypothesis is needed only in
codimension one: one wall equation must be nonzero somewhere on the full simple
cone. A true witness of relative rank at least `⌈z/2⌉` above a label forces a
codimension-two bound on its scalar coordinate field. -/
theorem high_wall_trdeg [Fintype ι] [Infinite K] (hn : 3 ≤ Fintype.card ι)
    (z : ℕ) (hz : z ≤ 2 * Fintype.card ι - 4) (l s w : ι → L) (hl : l ≠ 0)
    (horth : l ⬝ᵥ s = 0) (hnorm : ∃ i, l i = 1 ∨ s i = 1) (hw : s ⬝ᵥ w=1)
    (hwall : trdeg K (FieldOf K (wedge l w)) ≤ z)
    (hhigh : (((z+1)/2 : ℕ) : Cardinal) ≤ trdeg (FieldOf K (projectCoords l s))
      (FieldOf (FieldOf K (projectCoords l s)) (wedge l w)))
    (htop : z = 2 * Fintype.card ι - 4 → ∃ (P : MvPolynomial (ι × ι) K) (a b : ι → K),
      eval (wedge a b) P ≠ 0 ∧ eval₂Hom (algebraMap K L) (wedge l w) P = 0) :
    trdeg K (FieldOf K (projectCoords l s)) ≤ ((2 * Fintype.card ι - 4 : ℕ) : Cardinal) := by
  classical
  by_cases he : z = 2 * Fintype.card ι - 4
  swap
  · exact low_wall_trdeg hn z (by omega) _ l s (fun hs ↦ by simp [hs] at hw) hnorm
      (wedge_match l s w horth hw) hwall hhigh
  obtain ⟨P,a,b,hP,hM⟩ := htop he
  let F := FieldOf K (projectCoords l s)
  let l' (i : ι) : F := ⟨l i,gen_mem (projectCoords l s) (.inl i)⟩
  let s' (i : ι) : F := ⟨s i,gen_mem (projectCoords l s) (.inr i)⟩
  let Q := MvPolynomial.map (algebraMap K F) P
  have hl' : l' ≠ 0 := fun e ↦ hl (funext fun i ↦ congrArg Subtype.val (congrFun e i))
  have horth' : s' ⬝ᵥ l' = 0 := by
    apply F.val.injective
    simp only [dotProduct,map_zero,map_sum,map_mul]
    exact (dotProduct_comm s l).trans horth
  have hM' : eval₂Hom (algebraMap F L) (wedge (algebraMap F L ∘ l') w) Q = 0 := by
    rw [show Q = _ from rfl,eval₂Hom_map_hom,← IsScalarTower.algebraMap_eq K F L]
    exact hM
  have hm := fullTrace_of_witness_rank Q l' s' hl' horth' w hw hM' (by
    rwa [show (z+1)/2 = Fintype.card ι-2 by omega] at hhigh)
  apply fullTrace_trdeg hn P a b hP l s hl horth hnorm
  intro x hx
  have hh := hm x hx
  rw [show Q = _ from rfl,eval₂Hom_map_hom,← IsScalarTower.algebraMap_eq K F L] at hh
  exact hh

end
end Erdos1083.SkewWall
