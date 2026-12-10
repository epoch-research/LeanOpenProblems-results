import Submission.SquareErgodic15

/-! # Leaf drift and clock tails for a successor/predecessor inverse only almost surely

Palm shifts of a weak limit need only be inverse almost everywhere on occupied roots.  The
conull repair below does not assume a priori measurability of an equality predicate on the
space of rooted worlds.
-/

namespace Erdos101.Bilateral15
open MeasureTheory Set Filter Function MeasurableSpace Finset
open LeanPool.PointwiseBirkhoff Erdos101.SquareErgodic15
open scoped BigOperators Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T S : α → α}

private def word (T S : α → α) : List Bool → α → α
  | [] => id
  | b::l => word T S l ∘ (if b then T else S)

/-- Exact measurable automorphism agreeing in both directions with an a.e. inverse pair on
an explicit common conull set. -/
theorem repair (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (h : ∀ᵐ x ∂μ, T (S x) = x ∧ S (T x) = x) :
    ∃ A : α ≃ᵐ α, MeasurePreserving A μ μ ∧ MeasurePreserving A.symm μ μ ∧
      (T =ᵐ[μ] A) ∧ (S =ᵐ[μ] A.symm) := by
  classical
  obtain ⟨D,hD,hm,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let G : Set α := {x | ∀ w : List Bool, word T S w x ∉ D}
  have wp (w) : MeasurePreserving (word T S w) μ μ := by
    induction w with
    | nil => exact MeasurePreserving.id μ
    | cons b w ih =>
      cases b
      · exact ih.comp hS
      · exact ih.comp hT
  have gmeas : MeasurableSet G := by
    unfold G
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w ↦ (wp w).measurable hm.compl
  have gae : ∀ᵐ x ∂μ, x ∈ G := ae_all_iff.mpr fun w ↦
    (wp w).quasiMeasurePreserving.ae (compl_mem_ae_iff.mpr hnull)
  have inv {x} (hx : x ∈ G) : T (S x) = x ∧ S (T x) = x := not_not.mp fun hn ↦ hx [] (hD hn)
  have GT {x} (hx : x ∈ G) : T x ∈ G := fun l ↦ hx (true::l)
  have GS {x} (hx : x ∈ G) : S x ∈ G := fun l ↦ hx (false::l)
  let U := G.piecewise T id
  let V := G.piecewise S id
  have um : Measurable U := hT.measurable.piecewise gmeas measurable_id
  have vm : Measurable V := hS.measurable.piecewise gmeas measurable_id
  have hu : T =ᵐ[μ] U := gae.mono fun x hx ↦ by simp [U,hx]
  have hv : S =ᵐ[μ] V := gae.mono fun x hx ↦ by simp [V,hx]
  let A : α ≃ᵐ α :=
    { toFun := U, invFun := V,
      left_inv := fun x ↦ by by_cases hx : x∈G <;> simp [U,V,hx,GT,inv],
      right_inv := fun x ↦ by by_cases hx : x∈G <;> simp [U,V,hx,GS,inv],
      measurable_toFun := um, measurable_invFun := vm }
  exact ⟨A,hT.congr um hu,hS.congr vm hv,hu,hv⟩


private lemma inv_eq (A : α ≃ᵐ α) : invariants (A.symm : α → α) = invariants (A : α → α) := by
  have hh (U : α ≃ᵐ α) {s : Set α} (h : U ⁻¹' s = s) : U.symm ⁻¹' s = s := by
    have := congrArg (fun t ↦ U.symm ⁻¹' t) h
    simpa only [← Set.preimage_comp,show (U : α → α) ∘ U.symm = id from funext U.apply_symm_apply,
      Set.preimage_id] using this.symm
  ext s; simp only [measurableSet_invariants,and_congr_right_iff]
  exact fun _ ↦ ⟨hh A.symm, hh A⟩

private theorem iter_congr (hT : MeasurePreserving T μ μ) (h : T =ᵐ[μ] S) (n : ℕ) :
    T^[n] =ᵐ[μ] S^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    filter_upwards [ih,(hT.iterate n).quasiMeasurePreserving.ae h] with x hx hh
    rw [iterate_succ_apply',iterate_succ_apply',hh,hx]

/-- Forward and backward Birkhoff drifts agree. Compare also the shifted backwards clock
at `S x`, which corresponds to visiting times `-1,...,-n`. -/
theorem bilateral [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (h : ∀ᵐ x ∂μ, T (S x) = x ∧ S (T x) = x)
    {f : α → ℝ} (hint : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (invCondexp μ T f x)) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ S f n x) atTop (𝓝 (invCondexp μ T f x)) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ S f n (S x)) atTop (𝓝 (invCondexp μ T f x)) := by
  obtain ⟨A,hA,hA',eT,eS⟩ := repair hT hS h
  have H := birkhoffErgodicTheorem' μ hT hint
  have H' := birkhoffErgodicTheorem' μ hA hint
  have Hm := birkhoffErgodicTheorem' μ hA' hint
  have eqc : invCondexp μ (A.symm : α → α) f = invCondexp μ (A : α → α) f := by
    simp only [invCondexp,inv_eq A]
  have HS : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ S f n x) atTop (𝓝 (invCondexp μ T f x)) := by
    filter_upwards [H,H',Hm,ae_all_iff.mpr (iter_congr hT eT),ae_all_iff.mpr (iter_congr hS eS)]
      with x ht ha ham et es
    have aT : (fun n ↦ birkhoffAverage ℝ T f n x) = fun n ↦ birkhoffAverage ℝ A f n x := by
      funext n; simp only [birkhoffAverage,birkhoffSum,et]
    have aS : (fun n ↦ birkhoffAverage ℝ S f n x) = fun n ↦ birkhoffAverage ℝ A.symm f n x := by
      funext n; simp only [birkhoffAverage,birkhoffSum,es]
    have he := tendsto_nhds_unique (aT ▸ ht) ha
    rw [aS,he,← eqc]; exact ham
  have ec : invCondexp μ T f ∘ T = invCondexp μ T f :=
    comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable
  filter_upwards [H,HS,hS.quasiMeasurePreserving.ae HS,h] with x ht hs hs' hh
  refine ⟨ht,hs,?_⟩
  have e := congrFun ec (S x)
  simp only [Function.comp_apply,hh.1] at e
  rwa [e]

private def repeated (hT : MeasurePreserving T μ μ) : Action μ where
  run z := T^[z.1]
  add_run p q x := by rw [Prod.fst_add,add_comm, iterate_add_apply]
  preserves z := hT.iterate z.1

private lemma leaf_average (hT : MeasurePreserving T μ μ) (n : ℕ) (f : α → ℝ) (x : α) :
    average (repeated hT) f n x = birkhoffAverage ℝ T f (n+1) x := by
  have hr : Finset.Icc 0 n = Finset.range (n+1) := by ext; simp
  simp only [SquareErgodic15.average,SquareErgodic15.sq,repeated,birkhoffAverage,birkhoffSum,Prod.fst_zero,Prod.snd_zero,
    zero_add,hr,Finset.sum_product,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum,Nat.cast_add,Nat.cast_one,smul_eq_mul]
  field_simp

/-- Simultaneous all-clock, all-cutoff control on a typical forward leaf. Apply also to the
backward shift `S` (and compose its conull statement with `S` to skip time 0). -/
theorem uniform_leaf [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (f : ℕ → α → ℝ)
    (hm : ∀ k, Measurable (f k)) (hi : ∀ k, Integrable (f k) μ) (hp : ∀ k, 0 ≤ f k)
    (ha : Antitone f) (hc : Tendsto (fun k ↦ ∫ x,f k x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ r : ℕ,
      birkhoffAverage ℝ T (f k) (r+1) x < ε := by
  simpa only [leaf_average] using uniform_bad_tails (repeated hT) f hm hi hp ha hc

end Erdos101.Bilateral15
