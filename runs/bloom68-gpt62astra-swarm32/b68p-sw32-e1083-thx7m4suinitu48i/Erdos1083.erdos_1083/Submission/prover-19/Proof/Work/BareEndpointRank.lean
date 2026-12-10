import Submission.Proof.Work.BareFormat8

/-! # Intrinsic rank bounds at the entrance to the ordinary bare endpoint cut

On the pivot chart `l p = 1`, use all `l i, s i` for `i ≠ p` as parameters: the
remaining `s p` is their negative dot product. A nonzero polar hyperplane gives a
**nonzero polynomial in those same parameters**. The bounds below hold pointwise,
including on singular sections, and use no incidence bound, generic section, or QE
for the upper ranks. The projected degree bounds use the existing uniform format API.
-/
noncomputable section
namespace Erdos1083.BareEndpointRank
open RealRank SkewWall BareRankGlue Algebra MvPolynomial
open scoped Matrix BigOperators
variable {ι K L : Type*} [Fintype ι] [Field K] [Field L] [Algebra K L]

local instance : DecidableEq ι := Classical.decEq _

private abbrev Away (p : ι) := {i : ι // i ≠ p}
private abbrev Args (p : ι) := Away p ⊕ Away p

private theorem card_away (p : ι) : Fintype.card (Away p) = Fintype.card ι - 1 := by
  classical
  simp [Away]

private theorem card_args (p : ι) : Fintype.card (Args p) = 2 * Fintype.card ι - 2 := by
  classical
  rw [Fintype.card_sum,card_away]
  omega

private def params (p : ι) (l s : ι → L) : Args p → L := Sum.elim (fun i => l i) (fun i => s i)

private theorem split_dot (p : ι) (l s : ι → L) : l ⬝ᵥ s = l p * s p + ∑ i : Away p, l i * s i := by
  classical
  simpa [dotProduct,Away] using Fintype.sum_eq_add_sum_subtype_ne (f := fun i => l i * s i) p

/-- Both omitted coordinates are in the actual field of the `2n−2` retained entries. -/
private theorem lift_field (p : ι) {l s : ι → L} (hu : l p = 1) (ho : l ⬝ᵥ s = 0) :
    PointField K (projectCoords l s) ≤ PointField K (params p l s) := by
  let F := PointField K (params p l s)
  have a (i : Away p) : l i ∈ F := IntermediateField.subset_adjoin _ _ ⟨Sum.inl i,rfl⟩
  have b (i : Away p) : s i ∈ F := IntermediateField.subset_adjoin _ _ ⟨Sum.inr i,rfl⟩
  have ep : s p = -(∑ i : Away p, l i * s i) := by
    rw [split_dot p,hu,one_mul] at ho
    exact eq_neg_of_add_eq_zero_left ho
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  rcases i with j|j
  · by_cases h : j=p
    · simp [h,projectCoords,hu]
    · exact a ⟨j,h⟩
  · by_cases h : j=p
    · subst j
      change s p ∈ F
      rw [ep]
      exact F.neg_mem (F.sum_mem fun i _ => F.mul_mem (a i) (b i))
    · exact b ⟨j,h⟩

omit [Fintype ι] in
private lemma swap_field (l s : ι → L) : PointField K (projectCoords l s) = PointField K (projectCoords s l) := by
  apply congrArg (IntermediateField.adjoin K)
  ext z
  constructor <;> rintro ⟨i,rfl⟩ <;> rcases i with j|j <;> first | exact ⟨Sum.inr j,rfl⟩ | exact ⟨Sum.inl j,rfl⟩

private theorem rank_mono {F G : IntermediateField K L} (h : F ≤ G) : trdeg K F ≤ trdeg K G :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective

private lemma full_pivot (p : ι) {l s : ι → L} (hp : l p = 1) (ho : l ⬝ᵥ s = 0) :
    trdeg K (PointField K (projectCoords l s)) ≤ ((2*Fintype.card ι-2:ℕ):Cardinal) := by
  have h := rank_mono (lift_field (K:=K) p hp ho)
  have H := trdeg_le_of_parameters (K:=K) (params p l s) (params p l s) (fun i =>
    isAlgebraic_algebraMap (⟨_,IntermediateField.subset_adjoin K _ ⟨i,rfl⟩⟩ : PointField K (params p l s)))
  rw [← card_args p]
  exact h.trans H

/-- Affine normalized pairs in either unit-slot chart have at most `2n−2` parameters. -/
theorem normalized_rank (l s : ι → L) (hu : ∃ p, l p=1 ∨ s p=1) (ho : l ⬝ᵥ s=0) :
    trdeg K (PointField K (projectCoords l s)) ≤ ((2*(Fintype.card ι)-2:ℕ):Cardinal) := by
  obtain ⟨p,h|h⟩ := hu
  · exact full_pivot p h ho
  · rw [swap_field]
    exact full_pivot p h ((dotProduct_comm ..).trans ho)

/-- The exact polar equation in the affine coordinate parameters. -/
private def cut (p : ι) (u v : ι→K) : MvPolynomial (Args p) K :=
  C (v p) + ∑ i : Away p, (C (v i) * X (Sum.inl i) + C (u i) * X (Sum.inr i)
    - C (u p) * X (Sum.inl i) * X (Sum.inr i))

private lemma eval_cut (p : ι) (u v : ι → K) (a b : Away p → K) :
    MvPolynomial.eval (Sum.elim a b) (cut p u v) =
      v p + ∑ i : Away p, (v i * a i + u i * b i - u p * a i * b i) := by
  simp [cut]

private theorem cut_ne (hn : 2 ≤ Fintype.card ι) (p : ι) (u v : ι → K) (hne : (u,v) ≠ 0) :
    cut p u v ≠ 0 := by
  classical
  intro he
  have zero (a b : Away p → K) : v p + ∑ i : Away p, (v i*a i + u i*b i - u p*a i*b i) = 0 := by
    rw [← eval_cut p u v a b,he,map_zero]
  have v0 : v p = 0 := by simpa using zero 0 0
  have vv (j : Away p) : v j = 0 := by simpa [v0,Pi.single_apply] using zero (Pi.single j 1) 0
  have uu (j : Away p) : u j = 0 := by simpa [v0,Pi.single_apply] using zero 0 (Pi.single j 1)
  have ha : 0 < Fintype.card (Away p) := by rw [card_away]; omega
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp ha
  have u0 : u p = 0 := by
    simpa [Pi.single_apply, v0, vv, uu] using zero (Pi.single j₀ 1) (Pi.single j₀ 1)
  exact hne (Prod.ext (funext (fun j => by by_cases h : j=p; exact h ▸ u0; exact uu ⟨j,h⟩))
    (funext (fun j => by by_cases h : j=p; exact h ▸ v0; exact vv ⟨j,h⟩)))

private lemma aeval_cut (p : ι) {l s : ι→L} (u v : ι→K) (hu : l p = 1) (ho : l ⬝ᵥ s = 0) :
    aeval (params p l s) (cut p u v) = l ⬝ᵥ (algebraMap K L ∘ v) + s ⬝ᵥ (algebraMap K L ∘ u) := by
  rw [split_dot p,split_dot p s]
  rw [split_dot p,hu,one_mul] at ho
  simp only [params,cut,map_add,map_sum,map_mul,map_sub,aeval_C,aeval_X,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,hu,one_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp_rw [mul_assoc (algebraMap K L (u p))]
  rw [← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left ho]
  simp_rw [mul_comm (algebraMap K L (v _)) (l _),mul_comm (algebraMap K L (u _)) (s _)]
  ring

private theorem rank_cut_pivot (hn : 2 ≤ Fintype.card ι) (p : ι) (u v : ι → K)
    (hne : (u,v) ≠ 0) {l s : ι → L} (hu : l p=1) (ho : l⬝ᵥs=0)
    (hc : l⬝ᵥ(algebraMap K L ∘ v) + s⬝ᵥ(algebraMap K L ∘ u)=0) :
    trdeg K (PointField K (projectCoords l s)) ≤ ((2*Fintype.card ι-3:ℕ):Cardinal) := by
  let t := params p l s
  let n := 2*Fintype.card ι-3
  have hp : ¬ AlgebraicIndependent K t := fun hi => cut_ne hn p u v hne (hi.eq_zero_of_aeval_eq_zero _ ((aeval_cut p u v hu ho).trans hc))
  have H := (not_le.mp (mt (independent_of_full_rank t) hp))
  have le : trdeg K (PointField K (projectCoords l s)) ≤ trdeg K (PointField K t) := rank_mono (lift_field p hu ho)
  rw [show Fintype.card (Args p) = n+1 by rw [card_args]; dsimp [n]; omega] at H
  obtain ⟨k,hk⟩ := Cardinal.lt_aleph0.mp (H.trans Cardinal.natCast_lt_aleph0)
  change trdeg K (FieldOf K t) = k at hk
  rw [hk] at H le
  apply le.trans
  have hh : k < n+1 := by exact_mod_cast H
  exact_mod_cast (Nat.le_of_lt_succ hh)

/-- Against a nonzero opposite (defined over K), even a singular polar section of the
normalized endpoint locus has coordinate rank at most `2n−3`. -/
theorem neighbor_rank (hn : 2 ≤ Fintype.card ι) {u v : ι → K} (hne : (u,v) ≠ 0)
    (l s : ι → L) (hu : ∃ p, l p=1 ∨ s p=1) (ho : l⬝ᵥs=0)
    (hc : l⬝ᵥ(algebraMap K L ∘ v) + s⬝ᵥ(algebraMap K L ∘ u)=0) :
    trdeg K (PointField K (projectCoords l s)) ≤ ((2*Fintype.card ι-3:ℕ):Cardinal) := by
  obtain ⟨p,h|h⟩ := hu
  · exact rank_cut_pivot hn p u v hne h ho hc
  · rw [swap_field]
    exact rank_cut_pivot hn p v u (fun H => hne (Prod.ext (congrArg Prod.snd H) (congrArg Prod.fst H)))
      h ((dotProduct_comm ..).trans ho) ((add_comm ..).trans hc)


open BareFormat8 (Label normalizedSet jointEnd)
open RQE (fiberSet HasFormat)
open BarePolarWitness (eval)

omit [Fintype ι] [Field L] in
private lemma join_parts (x : Label ι → L) : projectCoords (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
  funext i; cases i <;> rfl

/-- Root support dimension in the actual coordinates used on the endpoint shore. -/
theorem dim_normalized (ι : Type*) [Fintype ι] : dim (normalizedSet ι) ≤ 2*Fintype.card ι-2 := by
  apply dim_le_of_rank (K:=ℚ)
  intro x hx
  rw [← join_parts x]
  exact normalized_rank _ _ hx.2.2 hx.2.1

theorem eval_comm (x y : Label ι → ℝ) : BarePolarWitness.eval x y = BarePolarWitness.eval y x := by
  unfold BarePolarWitness.eval
  rw [dotProduct_comm (x ∘ Sum.inl),dotProduct_comm (x ∘ Sum.inr),add_comm]

/-- The exact `fiberSet` of the JOINT endpoint-wall relation, for an arbitrary nonzero
real opposite label, not assumed rational or in any previously fixed field. -/
theorem dim_neighbor (hn : 2 ≤ Fintype.card ι) (y : Label ι → ℝ) (hy : y ≠ 0) :
    dim (fiberSet (jointEnd (normalizedSet ι)) y) ≤ 2*Fintype.card ι-3 := by
  let F := PointField ℚ y
  let yy (j) : F := ⟨y j,IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩⟩
  have : Countable F := countable_pointField y
  have hne : (yy ∘ Sum.inl, yy ∘ Sum.inr) ≠ 0 := by
    intro he
    apply hy; funext i; rcases i with j|j
    · exact congrArg (fun z : (ι→F) × (ι→F) => (z.1 j : ℝ)) he
    · exact congrArg (fun z : (ι→F) × (ι→F) => (z.2 j : ℝ)) he
  apply dim_le_of_rank (K:=F)
  rintro x ⟨hN,hP⟩
  rw [← join_parts x]
  have eq : BarePolarWitness.eval x y = 0 := (eval_comm x y).trans hP
  exact neighbor_rank hn hne _ _ hN.2.2 hN.2.1 eq

/-- Uniform degree budget on the entire normalized locus AND every polar section
before any query is selected. It can then be used after coordinate projections and
arbitrary restrictions by `WallDep.of_subset_project`. -/
theorem uniform_end_wallDep (ι : Type*) [Fintype ι] (hn : 2 ≤ Fintype.card ι) :
    ∃ C, WallDep (normalizedSet ι) (2*Fintype.card ι-2) C ∧
      ∀ y : Label ι → ℝ, y ≠ 0 → WallDep (fiberSet (jointEnd (normalizedSet ι)) y) (2*Fintype.card ι-3) C := by
  obtain ⟨D,HD⟩ := BareFormat8.uniform_base_format.{0} ι
  have hN := (HD ℚ (algebraMap ℚ ℝ)).2.1
  obtain ⟨A,HA⟩ := RQE.uniform_format_projectDicts.{0} (Label ι) D
  obtain ⟨B,HB⟩ := BareFormat8.uniform_end_witness.{0} ι D
  let M := max A B
  refine ⟨M*M,?_,?_⟩
  · apply wallDep_of_not_hasOpen (F:=ℚ) (hj:=le_rfl)
    · intro ho; have := ho.le_dim.trans (dim_normalized ι); omega
    · apply relations_of_dicts
      intro f; exact ((HA ℚ _ hN).mono_budget (le_max_left A B)).embedding f
  · intro y hy
    apply wallDep_of_not_hasOpen (F:=PointField ℚ y) (hj:=le_rfl)
    · intro ho; have := ho.le_dim.trans (dim_neighbor hn y hy); omega
    · apply relations_of_dicts
      intro f; exact (((HB ℚ).1 _ hN).realFiber y).mono_budget (le_max_right A B) |>.embedding f

end Erdos1083.BareEndpointRank
