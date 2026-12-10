import Submission.Proof.FullSolution
import FormalConjecturesUtil

/-! # From robust words to the van der Waerden number

A robust word on a given interval rules out a forcing threshold at or below its
length. We use compactness to check the infimum in the specification is attained.
-/

namespace Erdos138.Bootstrap
open Filter Set Finset FiberTransfer

/-- Terms with positive common difference have the cardinality required by `IsAPOfLengthWith`. -/
private theorem range_isAP (k a d : ℕ) (hd : 0 < d) :
    (Set.range (fun i : Fin k ↦ a + i.val * d)).IsAPOfLengthWith k a d := by
  let f (i : Fin k) := a + i.val * d
  have hf : Function.Injective f :=
    fun i j h ↦ Fin.ext (Nat.mul_right_cancel hd (Nat.add_left_cancel h))
  constructor
  · change ENat.card (Set.range f) = k
    rw [← ENat.card_congr (Equiv.ofInjective f hf)]
    simp
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, ENat.natCast_lt_natCast.mp hi⟩, rfl⟩

/-- An ordinary progression of points in the interval gives the set-valued predicate. -/
theorem containsMono_of_terms {r k N a d : ℕ} (χ : Finset.Icc 1 N → Fin r)
    (x : Fin k → Finset.Icc 1 N) (hd : 0 < d) (hx : ∀ i, (x i).val = a + i.val * d)
    (c : Fin r) (hc : ∀ i, χ (x i) = c) : ContainsMonoAPofLength χ k := by
  refine ⟨c, Set.range x, ?_, ?_⟩
  · rw [← Set.range_comp']; simp_rw [hx]
    exact ⟨a, d, range_isAP k a d hd⟩
  · rintro _ ⟨i, rfl⟩
    exact hc i

/-- Uniform finite-interval van der Waerden from mathlib's finite-pattern theorem for global
colorings. The compact space of colorings is covered by open monochromatic-AP cylinders;
a finite subcover bounds all their terms independently of the coloring. -/
theorem guarantee_nonempty (r k : ℕ) : ({N : ℕ | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k} : Set ℕ).Nonempty := by
  classical
  -- A pattern specifies the starting point minus one, the positive step, and the color.
  let Pattern := ℕ × ℕ+ × Fin r
  let term (p : Pattern) (i : ℕ) := 1 + p.1 + i * (p.2.1 : ℕ)
  let U (p : Pattern) : Set (ℕ → Fin r) :=
    ⋂ i : Fin k, (fun g : ℕ → Fin r ↦ g (term p i)) ⁻¹' {p.2.2}
  have hOpen (p : Pattern) : IsOpen (U p) :=
    isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply (term p i))
  have hCover : Set.univ ⊆ ⋃ p, U p := by
    intro g _
    obtain ⟨d, hd, b, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy
      (Finset.range k) (fun n ↦ g (1 + n))
    refine Set.mem_iUnion.mpr ⟨(b, ⟨d, hd⟩, c), Set.mem_iInter.mpr (fun i ↦ ?_)⟩
    change g (1 + b + i.val * d) = c
    simpa [nsmul_eq_mul, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hc i.val (Finset.mem_range.mpr i.isLt)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  let N := max 1 (s.sup (fun p ↦ term p k))
  refine ⟨N, ?_⟩
  intro χ
  let one : Finset.Icc 1 N := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
  let g (n : ℕ) : Fin r := if hn : n ∈ Finset.Icc 1 N then χ ⟨n, hn⟩ else χ one
  obtain ⟨p, hp, hgp⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ g))
  have hterms (i : Fin k) : term p i ∈ Finset.Icc 1 N := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_add_right 1 p.1).trans (Nat.le_add_right ..)
    · calc term p i ≤ term p k := Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _
           _ ≤ s.sup (fun q ↦ term q k) := Finset.le_sup (f := fun q ↦ term q k) hp
           _ ≤ N := le_max_right ..
  let x (i : Fin k) : Finset.Icc 1 N := ⟨term p i, hterms i⟩
  apply containsMono_of_terms (a := 1 + p.1) χ x p.2.1.pos (fun _ ↦ rfl) p.2.2
  intro i
  have hi : g (term p i) = p.2.2 := Set.mem_iInter.mp hgp i
  simpa only [g, dif_pos (hterms i), x] using hi

private theorem extract_row {N k : ℕ} (hk : 2 ≤ k) (g : ℕ → Fin 2)
    (hg : ContainsMonoAPofLength (fun x : Finset.Icc 1 N ↦ g x.val) k) :
    ∃ a d, Fits N k a d ∧ ∃ c, ∀ j : Fin k, g (a+j.val*d)=c := by
  obtain ⟨c,s,⟨a,d,hcard,heq⟩,hc⟩ := hg
  have hmem (j : Fin k) : ∃ x ∈ s, x.val = a+j.val*d := by
    apply (congrArg (fun T : Set ℕ ↦ a+j.val*d ∈ T) heq).mpr
    exact ⟨j,ENat.natCast_lt_natCast.mpr j.isLt,rfl⟩
  have hd : 0 < d := by
    by_contra! hz
    have d0 : d=0 := by omega
    rw [heq,d0] at hcard
    have hs : {x : ℕ | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < k, a + n • (0:ℕ) = x} = {a} := by
      ext z
      simp [show ∃ n : ℕ, n < k from ⟨0,by omega⟩,eq_comm]
    rw [hs] at hcard
    have : k=1 := by exact_mod_cast (show (k : ℕ∞)=1 by simpa using hcard.symm)
    omega
  refine ⟨a,d,⟨hd,fun j ↦ ?_⟩,c,fun j ↦ ?_⟩
  · obtain ⟨x,_,h⟩ := hmem j; rw [← h]; exact x.prop
  · obtain ⟨x,hx,h⟩ := hmem j; simpa only [h] using hc x hx

/-- Inverting the `k`th power is used only at positive `k`. -/
theorem pow_lt_iff_lt_root {C w k : ℕ} (hk : 0 < k) :
    C ^ k < w ↔ (C : ℝ) < (w : ℝ) ^ (1 / (k : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [one_div, ← Real.rpow_lt_rpow_iff (Nat.cast_nonneg C) (Real.rpow_nonneg (Nat.cast_nonneg w) _) hk',
    Real.rpow_inv_rpow (Nat.cast_nonneg w) hk'.ne', Real.rpow_natCast]
  norm_cast

theorem tendsto_root_iff_eventually_gt_pow (w : ℕ → ℕ) :
    Tendsto (fun k ↦ (w k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ C : ℕ, ∀ᶠ k in atTop, C ^ k < w k := by
  constructor
  · intro h C
    filter_upwards [h.eventually_gt_atTop (C : ℝ), eventually_gt_atTop (0 : ℕ)] with k hC hk
    exact (pow_lt_iff_lt_root hk).mpr hC
  · intro h
    apply tendsto_atTop.mpr
    intro x
    obtain ⟨C, hC⟩ := exists_nat_gt x
    filter_upwards [h C, eventually_gt_atTop (0 : ℕ)] with k hw hk
    exact (hC.trans ((pow_lt_iff_lt_root hk).mp hw)).le

/-- Any sequence of valid two-color forcing thresholds has divergent `k`th roots. -/
theorem root_limit (w : ℕ → ℕ) (hw : ∀ k : ℕ, ∀ χ : Finset.Icc 1 (w k) → Fin 2,
    ContainsMonoAPofLength χ k) : Tendsto (fun k ↦ (w k:ℝ)^(1/(k:ℝ))) atTop atTop := by
  apply (tendsto_root_iff_eventually_gt_pow w).mpr
  intro C
  obtain ⟨A,hCA,γ,hγ,ht⟩ := unbounded_rates C
  obtain ⟨K,hK⟩ := exists_nat_gt (1/γ)
  filter_upwards [ht,eventually_ge_atTop K,eventually_ge_atTop (2:ℕ)] with k hL hk hk2
  obtain ⟨L,g,hs,hg⟩ := hL
  have hpow : C^k ≤ L := by exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg C) hCA k).trans hs
  have hγk : 1 ≤ γ*(k:ℝ) := by
    have h1 : 1/γ ≤ (k:ℝ) := hK.le.trans (by exact_mod_cast hk)
    linarith [(div_le_iff₀ hγ).mp h1]
  have hr : 1 ≤ ⌊γ*(k:ℝ)⌋₊ := by simpa using (Nat.floor_mono hγk)
  by_contra! hbad
  obtain ⟨a,d,hfit,c,hc⟩ := extract_row hk2 g (hw k (fun x ↦ g x.val))
  have fitL : Fits L k a d := ⟨hfit.1,fun j ↦ Icc_subset_Icc_right (hbad.trans hpow) (hfit.2 j)⟩
  have h := hr.trans (hg a d fitL c); simp [hc] at h

end Erdos138.Bootstrap
