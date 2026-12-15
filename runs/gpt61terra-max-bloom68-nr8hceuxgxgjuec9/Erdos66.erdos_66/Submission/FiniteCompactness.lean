import FormalConjecturesUtil

/-! # Conditional compactness reductions for ordered representation functions

This proves an exact finite-envelope criterion. It establishes no finite-witness
hypothesis and therefore does not solve the original problem. -/

namespace Erdos66

open Set

/-- Compactness for predicates depending only on the first `n+1` bits.
    Local witnesses at each horizon need not be coherent. -/
theorem finite_prefix_compactness
    (P : ℕ → (ℕ → Bool) → Prop)
    (hlocal : ∀ n (f g : ℕ → Bool), (∀ i, i ≤ n → f i = g i) → (P n f ↔ P n g))
    (hfin : ∀ N, ∃ f : ℕ → Bool, ∀ n, n ≤ N → P n f) :
    ∃ f : ℕ → Bool, ∀ n, P n f := by
  classical
  let res (n : ℕ) (f : ℕ → Bool) : Fin (n + 1) → Bool := fun i ↦ f i
  let ext (n : ℕ) (v : Fin (n + 1) → Bool) : ℕ → Bool :=
    fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else false
  let C (n : ℕ) : Set (ℕ → Bool) := {f | P n f}
  have hclosed (n : ℕ) : IsClosed (C n) := by
    have hr : Continuous (res n) := continuous_pi fun i ↦ by simpa [res] using (continuous_apply (i : ℕ))
    let D : Set (Fin (n + 1) → Bool) := {v | P n (ext n v)}
    have hd : IsClosed D := isClosed_discrete D
    have heq : C n = (res n) ⁻¹' D := by
      ext f
      simp only [C, D, mem_ofPred_eq, mem_preimage]
      apply hlocal n f (ext n (res n f))
      intro i hi
      simp [ext, res, hi]
    rw [heq]
    exact hd.preimage hr
  have hnonempty (u : Finset ℕ) : (Set.univ ∩ ⋂ i ∈ u, C i).Nonempty := by
    obtain ⟨f, hf⟩ := hfin (u.sup id)
    refine ⟨f, ?_⟩
    simp only [mem_inter_iff, mem_univ, true_and, mem_iInter, C, mem_ofPred_eq]
    intro i hi
    apply hf i
    exact Finset.le_sup (f := id) hi
  obtain ⟨f, hf⟩ := isCompact_univ.inter_iInter_nonempty C hclosed hnonempty
  refine ⟨f, ?_⟩
  have hf' : f ∈ ⋂ i, C i := hf.2
  intro n
  exact (mem_iInter.mp hf' n)


open Filter AdditiveCombinatorics
open scoped Topology

def bitSet (f : ℕ → Bool) : Set ℕ := {n | f n = true}

lemma sumRep_bitSet_local (n : ℕ) (f g : ℕ → Bool)
    (h : ∀ i, i ≤ n → f i = g i) : sumRep (bitSet f) n = sumRep (bitSet g) n := by
  classical
  rw [sumRep_def, sumRep_def]
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ n := by omega
  have hp2 : p.2 ≤ n := by omega
  simp only [bitSet, Set.mem_ofPred_eq, h p.1 hp1, h p.2 hp2]

/-- Every horizon has a witness for one common error envelope; hence one
    set witnesses all horizons simultaneously. -/
theorem sumRep_finite_envelope_compactness (c : ℝ) (e : ℕ → ℝ) (n0 : ℕ)
    (hfin : ∀ N, ∃ A : Set ℕ, ∀ n, n0 ≤ n → n ≤ N →
      |(sumRep A n : ℝ) - c * Real.log n| ≤ e n * Real.log n) :
    ∃ A : Set ℕ, ∀ n, n0 ≤ n →
      |(sumRep A n : ℝ) - c * Real.log n| ≤ e n * Real.log n := by
  classical
  let P (n : ℕ) (f : ℕ → Bool) : Prop := n0 ≤ n →
    |(sumRep (bitSet f) n : ℝ) - c * Real.log n| ≤ e n * Real.log n
  have hlocal : ∀ n (f g : ℕ → Bool), (∀ i, i ≤ n → f i = g i) → (P n f ↔ P n g) := by
    intro n f g h
    dsimp [P]
    rw [sumRep_bitSet_local n f g h]
  have hfin' : ∀ N, ∃ f : ℕ → Bool, ∀ n, n ≤ N → P n f := by
    intro N
    obtain ⟨A, hA⟩ := hfin N
    let f : ℕ → Bool := fun i ↦ decide (i ∈ A)
    have hf : bitSet f = A := by
      ext i
      simp [bitSet, f]
    refine ⟨f, ?_⟩
    intro n hn hn0
    rw [hf]
    exact hA n hn0 hn
  obtain ⟨f, hf⟩ := finite_prefix_compactness P hlocal hfin'
  exact ⟨bitSet f, fun n hn0 ↦ hf n hn0⟩


/-- The compactness hypothesis plus a vanishing relative envelope supplies
    the Erdős-66 limit for a fixed constant `c`. -/
theorem sumRep_limit_of_finite_envelopes (c : ℝ) (e : ℕ → ℝ) (n0 : ℕ)
    (he : Tendsto e atTop (𝓝 0))
    (hfin : ∀ N, ∃ A : Set ℕ, ∀ n, n0 ≤ n → n ≤ N →
      |(sumRep A n : ℝ) - c * Real.log n| ≤ e n * Real.log n) :
    ∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, hA⟩ := sumRep_finite_envelope_compactness c e n0 hfin
  refine ⟨A, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) _ he
  filter_upwards [eventually_ge_atTop n0, eventually_ge_atTop (2 : ℕ)] with n hn0 hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have heq : (sumRep A n : ℝ) / Real.log n - c =
      ((sumRep A n : ℝ) - c * Real.log n) / Real.log n := by
    field_simp
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hlog]
  exact (div_le_iff₀ hlog).2 (hA n hn0)


lemma sumRep_set_local (n : ℕ) (A B : Set ℕ)
    (h : ∀ i, i ≤ n → (i ∈ A ↔ i ∈ B)) : sumRep A n = sumRep B n := by
  classical
  rw [sumRep_def, sumRep_def]
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ n := by omega
  have hp2 : p.2 ≤ n := by omega
  simp only [h p.1 hp1, h p.2 hp2]

/-- Exact finite-prefix reformulation of the fixed-c limit problem.
    The finite witnesses need not be nested; the one common envelope and
    threshold are mandatory. -/
theorem sumRep_limit_iff_finset_envelopes (c : ℝ) :
    (∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) ↔
    (∃ (e : ℕ → ℝ) (n0 : ℕ), Tendsto e atTop (𝓝 0) ∧
      ∀ N, ∃ F : Finset ℕ, (∀ i ∈ F, i ≤ N) ∧ ∀ n, n0 ≤ n → n ≤ N →
        |(sumRep (F : Set ℕ) n : ℝ) - c * Real.log n| ≤ e n * Real.log n) := by
  classical
  constructor
  · rintro ⟨A, hA⟩
    let e (n : ℕ) : ℝ := |(sumRep A n : ℝ) / Real.log n - c|
    refine ⟨e, 2, ?_, ?_⟩
    · have hdiff : Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n - c) atTop (𝓝 0) := by
        have hc : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := tendsto_const_nhds
        simpa only [sub_self] using hA.sub hc
      simpa [e] using hdiff.abs
    · intro N
      let F : Finset ℕ := (Finset.range (N + 1)).filter (· ∈ A)
      refine ⟨F, ?_, ?_⟩
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).1
        have := Finset.mem_range.mp hi'
        omega
      · intro n hn0 hn
        have hlocal : sumRep (F : Set ℕ) n = sumRep A n := by
          apply sumRep_set_local
          intro i hi
          have hiN : i ≤ N := by omega
          simp [F, hiN]
        rw [hlocal]
        have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn0)
        have heq : (sumRep A n : ℝ) - c * Real.log n =
            ((sumRep A n : ℝ) / Real.log n - c) * Real.log n := by
          field_simp
        change |(sumRep A n : ℝ) - c * Real.log n| ≤
          |(sumRep A n : ℝ) / Real.log n - c| * Real.log n
        rw [heq, abs_mul, abs_of_pos hlog]
  · rintro ⟨e, n0, he, hfin⟩
    apply sumRep_limit_of_finite_envelopes c e n0 he
    intro N
    obtain ⟨F, _, hF⟩ := hfin N
    exact ⟨(F : Set ℕ), hF⟩


/-- Erdős 66 is equivalent to one fixed nonzero constant and one common
    vanishing envelope with finite witnesses at all horizons. -/
theorem erdos66_iff_finset_envelopes :
    (∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) ↔
    (∃ (c : ℝ), c ≠ 0 ∧ ∃ (e : ℕ → ℝ) (n0 : ℕ), Tendsto e atTop (𝓝 0) ∧
      ∀ N, ∃ F : Finset ℕ, (∀ i ∈ F, i ≤ N) ∧ ∀ n, n0 ≤ n → n ≤ N →
        |(sumRep (F : Set ℕ) n : ℝ) - c * Real.log n| ≤ e n * Real.log n) := by
  constructor
  · rintro ⟨A, c, hc, hA⟩
    exact ⟨c, hc, (sumRep_limit_iff_finset_envelopes c).mp ⟨A, hA⟩⟩
  · rintro ⟨c, hc, hfinite⟩
    obtain ⟨A, hA⟩ := (sumRep_limit_iff_finset_envelopes c).mpr hfinite
    exact ⟨A, c, hc, hA⟩



end Erdos66
