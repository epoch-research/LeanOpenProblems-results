import Submission.ArithmeticGauge24
import Submission.SeminormFiber24

/-! Borel projective normalization in a compact arithmetic chart.  The input
representatives in the two frames need only span the correct corresponding
rays. Each correction uses only the projective seminorm pack and one column.
Changes in the relative scales of two corrected columns belong to a fixed
finite set, independent of the chart change, representatives, and seminorms.
-/

noncomputable section
open scoped MatrixGroups
open NumberField E101Fiber24 E101Gauge24
namespace E101FiberGauge24
variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
local notation "V" => ι → K

abbrev ChartFiber (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Finset (FinitePlace K)) := NormPack (placeValue (S := S)) ι

lemma chartFiber_properties [Nonempty ι] (S : Finset (FinitePlace K)) :
    Nonempty (ChartFiber K ι S) ∧ CompactSpace (ChartFiber K ι S) ∧ PolishSpace (ChartFiber K ι S) := by
  let : Countable K := countable_numberField K
  exact pack_properties (placeValue (S := S))

private lemma gain_identity {G : Type*} [CommGroup G] (d x y z w : G) :
    d * (x/y) / (z/w) = (d*x/z) * w / y := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_comm, mul_left_comm]

theorem exists_correction (S : Finset (FinitePlace K)) :
  ∃ S' : Finset (FinitePlace K), S ⊆ S' ∧
  ∃ (scale : ChartFiber K ι S' → V → Kˣ) (T : Finset Kˣ),
    (∀ v k, MeasurableSet {N | scale N v = k}) ∧
    (∀ N {v}, v ≠ 0 → PrimitiveAway S' ((scale N v : K) • v)) ∧
    ∀ (M : GL ι K) (_ : ∀ p ∉ S', ∃ c : ℝ, ∀ v, placeSup p (linear M v) = c * placeSup p v)
      (N : ChartFiber K ι S') {v w : V}, (∀ p, v ∉ ker (N p)) → (∀ p, w ∉ ker (N p)) →
      ∀ j k : Kˣ, let N' := packAction (placeValue (S := S')) (.mk M : PGL(ι,K)) N
      (j * scale N' ((j : K) • linear M v) / scale N v) /
      (k * scale N' ((k : K) • linear M w) / scale N w) ∈ T := by
  classical
  let : Countable K := countable_numberField K
  obtain ⟨S', hS, hp, r, hr, hrU, T, hT⟩ := exists_column_menu S
  have hp' (v : V) : ∃ p : Kˣ, v ≠ 0 → PrimitiveAway S' ((p : K) • v) := by
    by_cases h : v = 0
    · exact ⟨1,fun hv => (hv h).elim⟩
    · exact (hp v h).imp (fun _ hh _ => hh)
  choose p hp using hp'
  let q (v : V) := (p v : K) • v
  let R (N : ChartFiber K ι S') (v : V) := r (record (placeValue (S := S')) N (q v))
  let scale (N : ChartFiber K ι S') (v : V) := p v / R N v
  refine ⟨S', hS, scale, T, ?_, ?_, ?_⟩
  · intro v k
    have hh : {N | scale N v = k} = (record _ · (q v)) ⁻¹' (r ⁻¹' {p v / k}) := by
      ext N; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, scale, R]
      exact div_eq_iff_comm.trans eq_comm
    rw [hh]
    exact (record_measurable _ _) (hr _)
  · intro N v hv p' hp'
    have he : ((scale N v : K) • v) = (((R N v)⁻¹ : Kˣ) : K) • q v := by
      simp only [q, scale, smul_smul, div_eq_mul_inv, Units.val_mul, mul_comm]
    rw [he, placeSup_smul (a := (R N v)⁻¹), hp v hv p' hp', mul_one]
    exact (E101Gauge24.SUnits S').inv_mem (hrU _) p' hp'
  · intro M hM N v w hv hw j k N'
    let input (x : V) (s : Kˣ) := (s : K) • linear M x
    let gain (x : V) (s : Kˣ) := s * p (input x s) / p x
    have he (x : V) (s : Kˣ) : q (input x s) = ((gain x s : Kˣ) : K) • linear M (q x) := by
      simp only [input, q, gain, map_smul, smul_smul, Units.val_div_eq_div_val, Units.val_mul,
        div_mul_cancel₀ _ (Units.ne_zero _), mul_comm]
    have hn {x : V} (h : ∀ p, x ∉ ker (N p)) : x ≠ 0 := by
      intro he; subst x
      exact h (.inl (Classical.arbitrary (InfinitePlace K))) (Submodule.zero_mem _)
    have hni (x : V) (s : Kˣ) (h : x ≠ 0) : input x s ≠ 0 :=
      smul_ne_zero s.ne_zero ((map_ne_zero_iff (linear M) (linear M).injective).mpr h)
    have hrec (x : V) (s : Kˣ) (h : ∀ p, x ∉ ker (N p)) :
        record _ N' (q (input x s)) = (fun p => - Real.log (mass (linear M) (N p))) +
          record _ N (q x) + logVector S' (gain x s) := by
      rw [he]
      apply record_compare
      intro z
      change (N z).val (((p x : Kˣ) : K) • x) ≠ 0
      rw [eval_smul]
      exact mul_ne_zero ((map_ne_zero _).mpr (p x).ne_zero) (h z)
    have H := hT (linear M) hM (hp v (hn hv)) (hp w (hn hw))
      (he v j ▸ hp (input v j) (hni v j (hn hv))) (he w k ▸ hp (input w k) (hni w k (hn hw)))
      _ _ _ _ _ (hrec v j hv) (hrec w k hw)
    change (gain v j * R N v / R N' (input v j)) / (gain w k * R N w / R N' (input w k)) ∈ T at H
    change (j * scale N' (input v j) / scale N v) / (k * scale N' (input w k) / scale N w) ∈ T
    simpa only [scale, gain, gain_identity] using H

set_option maxHeartbeats 500000 in
/-- One fixed three-column relation in the local chart becomes a relation with
a finite menu of coefficients in the global chart. `W` is the full-lift space;
we normalize it using only its projected columns in the (possibly smaller)
quotient modeled by `V`. The column rescalings in the new chart are arbitrary.
-/
theorem exists_triple_menu (S : Finset (FinitePlace K)) :
    ∃ S' : Finset (FinitePlace K), S ⊆ S' ∧
    ∃ (scale : ChartFiber K ι S' → V → Kˣ) (T : Finset Kˣ),
      (∀ v k, MeasurableSet {N | scale N v = k}) ∧
      ∀ (M : GL ι K) (_ : ∀ p ∉ S', ∃ c : ℝ, ∀ v, placeSup p (linear M v) = c * placeSup p v)
        (N : ChartFiber K ι S') (v : Fin 3 → V) (_ : ∀ i p, v i ∉ ker (N p)) (j : Fin 3 → Kˣ)
        {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
        (L : W →ₗ[K] W') (u : Fin 3 → W),
        let before (i : Fin 3) := (scale N (v i) : K) • u i
        let N' := packAction (placeValue (S := S')) (.mk M : PGL(ι,K)) N
        let after (i : Fin 3) := (scale N' ((j i : K) • linear M (v i)) : K) • ((j i : K) • L (u i))
        ∀ (α β : Kˣ), before 2 = (α : K) • before 0 + (β : K) • before 1 →
          ∃ t₀ ∈ T, ∃ t₁ ∈ T, after 2 = ((α*t₀ : Kˣ) : K) • after 0 + ((β*t₁ : Kˣ) : K) • after 1 := by
  obtain ⟨S', hS, scale, T, hs, _, hT⟩ := exists_correction (ι := ι) S
  refine ⟨S', hS, scale, T, hs, ?_⟩
  intro M hM N v hv j W W' _ _ _ _ L u B N' A α β h
  let c (i : Fin 3) := j i * scale N' ((j i : K) • linear M (v i)) / scale N (v i)
  have hc (i k : Fin 3) : c i / c k ∈ T := hT M hM N (hv i) (hv k) _ _
  have ha (i) : A i = (c i : K) • L (B i) := by
    change _ = (c i : K) • L ((scale N (v i) : K) • u i)
    simp only [A, c, map_smul, smul_smul, Units.val_div_eq_div_val, Units.val_mul, div_mul_cancel₀ _ (Units.ne_zero _), mul_comm]
  refine ⟨c 2 / c 0, hc _ _, c 2 / c 1, hc _ _, ?_⟩
  have hassoc (a b d : Kˣ) : (((a*(b/d) : Kˣ) : K) * (d : K)) = (b : K) * a := by
    rw [Units.val_mul, Units.val_div_eq_div_val, mul_assoc, div_mul_cancel₀ _ d.ne_zero, mul_comm]
  simp only [ha, h, map_add, map_smul, smul_add, smul_smul, hassoc]

#print axioms exists_correction
#print axioms exists_triple_menu
end E101FiberGauge24
