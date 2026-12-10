import Submission.Proof.Work.WitnessMatrixRank5
import Submission.Proof.Work.MatrixQE5

/-! # Proper endpoint supports on any witness wall of a matrix chart

For a witness stratum of projection dimension `z`, an endpoint whose witness fiber has
an open projection of size `t` can contribute at most `z+r-t` parameters, where `r` is
the projective dimension of the label plane at one witness. The point is chosen first,
and the generic witness is then chosen *over the entire endpoint*. The rank bounds apply
to whole real high-fiber loci, not just the finite labels assigned to a cut node.
-/
noncomputable section
namespace Erdos1083.MatrixWallRank5
open RQE RealRank MatrixQE5 WitnessMatrixRank5 MvPolynomial Set

variable {κ α ω K : Type} [Fintype κ] [Fintype α] [Fintype ω] [Field K] [Algebra K ℝ]

/-- Generic over a fixed label, in the actual witness wall, not its closure. -/
theorem rankGE_witness [Countable K] {q : κ → ℝ} {P : (κ ⊕ ω → ℝ) → Prop} {t : ℕ}
    (h : RankGE P t q) : ∃ w ∈ fiberSet P q, t ≤ rk (fieldOf K q) w := by
  let : Countable (fieldOf K q) := countable_pointField q
  obtain ⟨f,hf⟩ := h
  obtain ⟨w,hw,hr⟩ := rank_point_of_open (K := fieldOf K q) f hf
  change ↑(Fintype.card (Fin t)) ≤ td (fieldOf K q) w at hr
  rw [← natCast_rk] at hr
  exact ⟨w,hw,by simpa using hr⟩

/-- Bound the size of EVERY open projection of the high locus; this statement still
works when the high locus is empty (and its dimension convention is then zero). -/
theorem high_projection [Countable K] {P : (κ ⊕ ω → ℝ) → Prop} {a b t : ℕ}
    (h : ∀ q, 1 ∈ range q → ∀ w ∈ fiberSet P q,
      rk K q + rk (fieldOf K q) w + a ≤ b) {J : Finset κ} (hJ : J ∈ active (highLabels P t)) :
    J.card + t + a ≤ b := by
  obtain ⟨q,⟨hq,ht⟩,hr⟩ := rank_point_of_open (K := K) (fun j : J ↦ (j : κ)) (mem_active.mp hJ)
  change ↑(Fintype.card J) ≤ td K q at hr
  rw [← natCast_rk] at hr
  have hq' : J.card ≤ rk K q := by simpa using hr
  obtain ⟨w,hw,hr'⟩ := rankGE_witness (K := K) ht
  have hh := h q hq w hw
  omega

/-- Retains the `Nat.sub` automatically for an empty high set. -/
theorem dim_high_le [Countable K] {P : (κ ⊕ ω → ℝ) → Prop} {a b t : ℕ}
    (h : ∀ q, 1 ∈ range q → ∀ w ∈ fiberSet P q,
      rk K q + rk (fieldOf K q) w + a ≤ b) : dim (highLabels P t) ≤ b - (t+a) := by
  apply Finset.sup_le
  intro J hJ
  have hh := high_projection h hJ
  omega

variable (M : κ → α → MvPolynomial ω ℝ) (W : Set (ω → ℝ))

/-- The real column generators descend independently to `K(w)` on this wall. -/
def FieldColumns (K : Type) [Field K] [Algebra K ℝ] : Prop :=
  ∀ w ∈ W, ∃ v : α → κ → fieldOf K w,
    LinearIndependent (fieldOf K w) v ∧ ∀ j i, (v j i : ℝ) = eval w (M i j)

theorem dim_red_high [Countable K] (hW : ProjectionDicts K W) (hc : FieldColumns M W K) (t : ℕ) :
    dim (highLabels (redTest M W) t) ≤ dim W + Fintype.card κ - (t+(1+Fintype.card α)) := by
  apply dim_high_le (K := K)
  intro q hn w hw
  obtain ⟨hw,hq⟩ := (mem_redTest_fiber M W q w).mp hw
  obtain ⟨v,hi,hv⟩ := hc w hw
  have h : td K w ≤ (dim W : Cardinal) := rank_le_dim hW hw
  rw [← natCast_rk] at h
  have H : rk K w ≤ dim W := by exact_mod_cast h
  have hf : ∀ j, ∑ i, v j i • q i = 0 := by
    intro j
    change ∑ i, (v j i : ℝ) * q i = 0
    simpa only [hv,mul_comm] using hq j
  have ha := red_wall w v hi q hn hf
  omega

theorem dim_blue_high [Countable K] (hW : ProjectionDicts K W) (hc : FieldColumns M W K) (t : ℕ) :
    dim (highLabels (blueTest M W) t) ≤ dim W + Fintype.card α - (t+1) := by
  apply dim_high_le (K := K)
  intro q hn w hw
  obtain ⟨hw,c,hq⟩ := (mem_blueTest_fiber M W q w).mp hw
  obtain ⟨v,_,hv⟩ := hc w hw
  have h : td K w ≤ (dim W : Cardinal) := rank_le_dim hW hw
  rw [← natCast_rk] at h
  have H : rk K w ≤ dim W := by exact_mod_cast h
  have hf : ∀ i, q i = ∑ j, v j i • c j := by
    intro i
    change q i = ∑ j, (v j i : ℝ) * c j
    simpa only [hv] using hq i
  have ha := blue_wall w v c q hn hf
  omega

/-- Collect all coefficients of all the projected supports and some further prescribed
constants before either endpoint or witness is selected. The new dictionaries describe
the same actual sets, not algebraic closures of them. -/
theorem countable_projection_field (s : Finset ℝ) (hW : ProjectionDicts ℝ W) :
    ∃ F : Subfield ℝ, Countable F ∧ (s : Set ℝ) ⊆ F ∧ ProjectionDicts F W := by
  classical
  choose A hA using hW
  let S := s ∪ Finset.univ.biUnion fun J : Finset ω ↦ (A J).biUnion MvPolynomial.coeffs
  let F := Subfield.closure (S : Set ℝ)
  have hc : Countable F := Cardinal.mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max (S : Set ℝ)).trans (max_le S.countable_toSet.le_aleph0 le_rfl)
  have hs : (S : Set ℝ) ⊆ F := Subfield.subset_closure
  refine ⟨F,hc,fun _ h ↦ hs (Finset.mem_union_left _ h),?_⟩
  intro J
  have hf (p : A J) : p.val ∈ range (MvPolynomial.map (σ := J) F.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    refine ⟨⟨a,hs (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_))⟩,rfl⟩
    exact ⟨J,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨p.val,p.property,ha⟩⟩
  choose g hg using hf
  refine ⟨(A J).attach.image g,?_⟩
  intro q hq r he
  apply hA J q hq r
  intro p hp
  have hp' := he (g ⟨p,hp⟩) (Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩)
  have hgp : MvPolynomial.map F.subtype (g ⟨p,hp⟩) = p := hg ⟨p,hp⟩
  rw [MvPolynomial.aeval_eq_eval,MvPolynomial.aeval_eq_eval,← hgp,eval_map,eval_map]
  exact hp'

/-- When the input is already over the reals, no hypothesis concerning a *given*
countable coefficient field is necessary. This also allows arbitrary real walls which
just happen to have finite projection dictionaries. -/
theorem exists_field_for (hW : ProjectionDicts ℝ W)
    (hi : ∀ w ∈ W, LinearIndependent ℝ (fun j i ↦ eval w (M i j))) :
    ∃ F : Subfield ℝ, Countable F ∧ ProjectionDicts F W ∧ FieldColumns M W F := by
  classical
  let S := Finset.univ.biUnion fun p : κ × α ↦ (M p.1 p.2).coeffs
  obtain ⟨F,hF,hs,hD⟩ := countable_projection_field W S hW
  refine ⟨F,hF,hD,?_⟩
  intro w hw
  let H := fieldOf F w
  have he (j i) : eval w (M i j) ∈ H := by
    apply eval_mem _ (fun k ↦ IntermediateField.subset_adjoin F _ (mem_range_self k))
    intro m hm
    apply H.algebraMap_mem ⟨_,hs ?_⟩
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,coeff_mem_coeffs _ (mem_support_iff.mp hm)⟩
  let v (j : α) (i : κ) : H := ⟨_,he j i⟩
  refine ⟨v,?_,fun _ _ ↦ rfl⟩
  let inc : (κ → H) →ₗ[H] (κ → ℝ) := LinearMap.pi fun i ↦ (Algebra.linearMap H ℝ).comp (LinearMap.proj i)
  exact LinearIndependent.of_comp inc ((hi w hw).restrict_scalars' H)

/-- Specialize a joint real witness-wall template to obtain real projection dictionaries.
Only existence is used to select a countable field; `MatrixQE5.uniform_format` handles
before-specialization quantitative bounds for the derived loci. -/
theorem projectionDicts_of_wall {σ R : Type*} [CommRing R] (h : R →+* ℝ)
    {P : (σ ⊕ ω → ℝ) → Prop} (hp : Semialgebraic h P) (u : σ → ℝ) :
    ProjectionDicts ℝ (fiberSet P u) := by
  intro J
  obtain ⟨b,hb⟩ := (hp.coordinateImage h (fun i : J ↦ (i : ω))).uniform_real_fiberDictionary h
  obtain ⟨T,hT⟩ := hb u
  refine ⟨T,fun x hx y he ↦ (hT.controls x y ?_).mp hx⟩
  exact he

/-- The discrete convexity inequality behind both high-label thresholds, including all
floor effects. -/
theorem threshold_arith {z c H : ℕ} (hH : 0<H) (hz : z ≤ H) (hc : c ≤ H) :
    z+c ≤ H+z*c/H := by
  have hz' : 0 ≤ (H:ℤ) - z := sub_nonneg.mpr (by exact_mod_cast hz)
  have hc' : 0 ≤ (H:ℤ) - c := sub_nonneg.mpr (by exact_mod_cast hc)
  have hp : (z+c)*H ≤ H*H + z*c := by
    exact_mod_cast (by nlinarith [mul_nonneg hz' hc'] : ((z:ℤ)+c)*H ≤ H*H + z*c)
  have hh : z+c-H ≤ z*c/H := (Nat.le_div_iff_mul_le hH).mpr (by rw [Nat.sub_mul]; omega)
  exact Nat.sub_le_iff_le_add'.mp hh

/-- Smallest integer strictly above the scaled trace allowance. -/
abbrev highCut (z c H : ℕ) := z*c/H + 1

/-- The exact two alternatives in the witness-wall descent for `a` red and `b` blue
budgets. The parent threshold is `H = a+b-1`. Every red high locus has codimension ≥ 1
in the whole projective dual (`a+b`); every blue high locus has codimension ≥ 1 on
the projective quadric (`a+b-1`). No population estimate for either locus is used. -/
theorem proper_high {a b H z : ℕ} (hsize : Fintype.card κ = a+b+1) (hrank : Fintype.card α = a)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hH : H+1=a+b) (hW : ProjectionDicts ℝ W)
    (hi : ∀ w ∈ W, LinearIndependent ℝ (fun j i ↦ eval w (M i j))) (hdim : dim W ≤ z) (hz : z ≤ H) :
    dim (highLabels (redTest M W) (highCut z (b-1) H)) ≤ H ∧
    dim (highLabels (blueTest M W) (highCut z (a-1) H)) ≤ H-1 := by
  obtain ⟨F,_,hD,hC⟩ := exists_field_for M W hW hi
  have hrs := dim_red_high M W hD hC (highCut z (b-1) H)
  have hbs := dim_blue_high M W hD hC (highCut z (a-1) H)
  have hh : 0 < H := by omega
  have h₁ := @threshold_arith z (b-1) H hh hz (by omega)
  have h₂ := @threshold_arith z (a-1) H hh hz (by omega)
  dsimp [highCut] at hrs hbs ⊢
  omega

end Erdos1083.MatrixWallRank5
