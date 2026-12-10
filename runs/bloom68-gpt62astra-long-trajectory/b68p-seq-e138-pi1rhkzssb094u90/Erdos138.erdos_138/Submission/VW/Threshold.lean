import Submission.VW.Ordinary
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two-color van der Waerden threshold and its growth criterion. -/

namespace VW

open Filter

private def guaranteeSet (k : ℕ) : Set ℕ :=
  {N : ℕ | ∀ coloring : Finset.Icc 1 N → Fin 2, ContainsMonoAPofLength coloring k}

/-- The least endpoint forcing a monochromatic progression of length `k` in two colors. -/
noncomputable def thresh (k : ℕ) : ℕ := sInf (guaranteeSet k)

private theorem range_affine_fin (k a d : ℕ) :
    Set.range (fun i : Fin k ↦ a + i.val * d) =
      {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, ENat.natCast_lt_natCast.mp hn⟩, by simp⟩

/-- Express the set-based progression as a tuple with a positive common difference. -/
private theorem containsMonoAPofLength_iff_fin {κ : Type} [Finite κ] {M : Set ℕ}
    (coloring : M → κ) (k : ℕ) :
    ContainsMonoAPofLength coloring k ↔
      ∃ (a d : ℕ) (c : κ) (p : Fin k → M), 0 < d ∧
        (∀ i, (p i).val = a + i.val * d) ∧ ∀ i, coloring (p i) = c := by
  classical
  constructor
  · rintro ⟨c, s, ⟨a, d, hcard, hs⟩, hc⟩
    rw [← range_affine_fin] at hs
    have hpoint (i : Fin k) : ∃ x ∈ s, x.val = a + i.val * d := by
      change a + i.val * d ∈ Subtype.val '' s
      rw [hs]
      exact Set.mem_range_self i
    choose p hp hval using hpoint
    by_cases hd : d = 0
    · -- A constant progression has at most one point, so step one works as well.
      subst d
      have hsub : Subtype.val '' s ⊆ ({a} : Set ℕ) := by
        rw [hs]
        rintro _ ⟨i, rfl⟩
        simp
      have hk : k ≤ 1 := by
        have hh : ENat.card (Subtype.val '' s) ≤ 1 :=
          (Set.encard_mono hsub).trans_eq (Set.encard_singleton a)
        rw [hcard] at hh
        exact_mod_cast hh
      refine ⟨a, 1, c, p, by decide, ?_, fun i ↦ hc _ (hp i)⟩
      intro i
      have hi : i.val = 0 := by have := i.isLt; omega
      simpa [hi] using hval i
    · exact ⟨a, d, c, p, Nat.pos_of_ne_zero hd, hval, fun i ↦ hc _ (hp i)⟩
  · rintro ⟨a, d, c, p, hd, hp, hc⟩
    have hr : Subtype.val '' Set.range p = Set.range (fun i : Fin k ↦ a + i.val * d) := by
      rw [← Set.range_comp']
      exact congrArg Set.range (funext hp)
    have hinj : Function.Injective (fun i : Fin k ↦ a + i.val * d) :=
      fun i j h ↦ Fin.ext (Nat.mul_right_cancel hd (Nat.add_left_cancel h))
    refine ⟨c, Set.range p, ⟨a, d, ?_⟩, ?_⟩
    · rw [hr]
      refine ⟨?_, range_affine_fin k a d⟩
      rw [ENat.card_congr (Equiv.ofInjective _ hinj).symm]
      simp
    · rintro _ ⟨i, rfl⟩
      exact hc i

/-- One plus the digit sum sends a monochromatic Hales–Jewett line to a monochromatic
progression whose step is the (positive) number of variable coordinates. -/
private theorem guaranteeSet_nonempty (k : ℕ) : (guaranteeSet k).Nonempty := by
  classical
  obtain ⟨ι, inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let N := 1 + Fintype.card ι * k
  have bound (w : ι → Fin k) : (∑ j, (w j).val) ≤ Fintype.card ι * k := calc
    _ ≤ ∑ _j : ι, k := Finset.sum_le_sum fun j _ ↦ (w j).isLt.le
    _ = _ := by simp
  let point (w : ι → Fin k) : Finset.Icc 1 N :=
    ⟨1 + ∑ j, (w j).val, Finset.mem_Icc.mpr ⟨Nat.le_add_right .., Nat.add_le_add_left (bound w) 1⟩⟩
  refine ⟨N, ?_⟩
  intro coloring
  obtain ⟨l, c, hl⟩ := hι fun w ↦ coloring (point w)
  let wild := Finset.univ.filter (fun j ↦ l.idxFun j = none)
  let fixed (j : ι) : ℕ := ((l.idxFun j).map Fin.val).getD 0
  have hd : 0 < wild.card := by
    obtain ⟨j, hj⟩ := l.proper
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  apply (containsMonoAPofLength_iff_fin coloring k).2
  refine ⟨1 + ∑ j, fixed j, wild.card, c, fun i ↦ point (l i), hd, ?_, hl⟩
  intro i
  change 1 + (∑ j, (l i j).val) = (1 + ∑ j, fixed j) + i.val * wild.card
  rw [Nat.add_assoc]
  congr 1
  calc
    _ = ∑ j, (fixed j + if l.idxFun j = none then i.val else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      cases hj : l.idxFun j <;> simp [fixed, Combinatorics.Line.coe_apply, hj]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [wild, Nat.mul_comm]

private theorem guaranteeSet_mono (k : ℕ) : IsUpperSet (guaranteeSet k) := by
  intro M N hMN hM coloring
  let incl (x : Finset.Icc 1 M) : Finset.Icc 1 N :=
    ⟨x.val, Finset.Icc_subset_Icc (le_refl 1) hMN x.property⟩
  obtain ⟨c, s, hs, hc⟩ := hM (coloring ∘ incl)
  refine ⟨c, incl '' s, ?_, ?_⟩
  · rwa [Set.image_image]
  · rintro _ ⟨x, hx, rfl⟩
    exact hc x hx

/-- Shift a coloring of `[0,N)` to `[1,N]`. At length at least two both the shifted
start and the step of any progression lie in `range N`, as required by `params`. -/
private theorem lt_thresh_of_colorable {k N : ℕ} (hk : 2 ≤ k) (h : Colorable k N) :
    N < thresh k := by
  apply lt_of_not_ge
  intro hle
  have hN : N ∈ guaranteeSet k := guaranteeSet_mono k hle (Nat.sInf_mem (guaranteeSet_nonempty k))
  obtain ⟨f, hf⟩ := h
  let coloring (x : Finset.Icc 1 N) : Fin 2 := finTwoEquiv.symm (f (x.val - 1))
  obtain ⟨a, d, c, p, hd, hp, hc⟩ := (containsMonoAPofLength_iff_fin coloring k).1 (hN coloring)
  let z : Fin k := ⟨0, by omega⟩
  let e : Fin k := ⟨k - 1, by omega⟩
  have ha : 1 ≤ a := by
    simpa only [hp z, z, zero_mul, add_zero] using (Finset.mem_Icc.mp (p z).property).1
  have hlast : a + (k - 1) * d ≤ N := by
    simpa only [hp e, e] using (Finset.mem_Icc.mp (p e).property).2
  have hstep : d ≤ (k - 1) * d := Nat.le_mul_of_pos_left _ (by omega)
  have hmem : (a - 1, d) ∈ params k N := by
    simp only [params, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hd, by omega⟩
  obtain ⟨i, hi⟩ := hf (a - 1, d) hmem (finTwoEquiv c)
  apply hi
  change f (a - 1 + i.val * d) = finTwoEquiv c
  rw [show a - 1 + i.val * d = (p i).val - 1 by rw [hp]; omega]
  simpa only [coloring, Equiv.apply_symm_apply] using congrArg finTwoEquiv (hc i)

/-- Colorability at every fixed exponential base forces the real kth roots of the
van der Waerden thresholds to tend to infinity. -/
theorem threshold_limit_of_colorable
    (h : ∀ b : ℕ, ∀ᶠ k : ℕ in atTop, Colorable k (b ^ k)) :
    Tendsto (fun k : ℕ ↦ (thresh k : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  refine tendsto_atTop.mpr fun x ↦ ?_
  obtain ⟨b, hb⟩ := exists_nat_gt x
  filter_upwards [h b, eventually_ge_atTop (2 : ℕ)] with k hcolor hk
  have hk' : 0 < k := by omega
  refine hb.le.trans (le_of_lt ?_)
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by exact_mod_cast hk'), Real.rpow_natCast]
  exact_mod_cast lt_thresh_of_colorable hk hcolor

end VW
