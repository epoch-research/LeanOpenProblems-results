import Submission.Uniform

/-!
# The remaining size range and same-side pairs

The constant in the packet bound below is independent of the truncation
order, of the set of primes, and of the size of the sample.
-/

namespace Erdos431
open Finset Real Filter
noncomputable section

variable {A B : Set ℕ} {k : ℕ}

theorem Decomposition.critical (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      c * √x ≤ (#(sectionLe A x) : ℝ) * log x ∧ (#(sectionLe A x) : ℝ) ≤ C * √x := by
  obtain ⟨C,hC,hU⟩ := h.uniform hA hB
  obtain ⟨D,hD,hV⟩ := h.symm.uniform hB hA
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log 2 / 2 / D,C,by positivity,hC,?_⟩
  filter_upwards [h.many_pairs, eventually_ge_atTop 1] with x hprod hx
  have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hs : 0 < √(x:ℝ) := sqrt_pos.2 (by linarith)
  have hv := hV 0 x hx (sectionLe B x) (by simp [mem_sectionLe]; grind)
  refine ⟨?_, hU 0 x hx (sectionLe A x) (by simp [mem_sectionLe]; grind)⟩
  apply le_of_mul_le_mul_right _ (mul_pos hD hs)
  calc
    _ = log 2 / 2 * x := by field_simp; rw [sq_sqrt (by positivity)]
    _ ≤ _ := hprod
    _ ≤ (#(sectionLe A x) : ℝ) * (D * √x) * log x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (log_nonneg hx')
    _ = _ := by ring

private theorem packet_admissible {P : Finset ℕ} {l y Q : ℕ} (hl : 0 < l) (hy : 1 ≤ y)
    (hP : ∀ p ∈ P, p.Prime ∧ 16*l ≤ p ∧ p ≤ y) (hq : y^l ≤ Q) :
    smallSets P l ⊆ sqFamily Q ∧ ∀ J ∈ smallSets P l, (∑ p ∈ J, 1 / (p:ℝ)) ≤ 1/16 := by
  have he (J : Finset ℕ) (hJ : J ∈ smallSets P l) : J ⊆ P ∧ #J ≤ l :=
    ⟨mem_powerset.mp (mem_filter.mp hJ).1, (mem_filter.mp hJ).2⟩
  constructor
  · intro J hJ
    obtain ⟨hJP,hJl⟩ := he J hJ
    refine mem_sqFamily (fun p hp ↦ (hP p (hJP hp)).1) ?_
    calc
      _ ≤ ∏ _p ∈ J, y := prod_le_prod' fun p hp ↦ (hP p (hJP hp)).2.2
      _ = y ^ #J := prod_const _
      _ ≤ y ^ l := Nat.pow_le_pow_right hy hJl
      _ ≤ Q := hq
  · intro J hJ
    obtain ⟨hJP,hJl⟩ := he J hJ
    have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
    calc
      _ ≤ ∑ _p ∈ J, 1 / (16 * (l:ℝ)) := by
        refine sum_le_sum fun p hp ↦ one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (hP p (hJP hp)).2.1
      _ = (#J:ℝ) * (1 / (16 * l)) := by simp
      _ ≤ (l:ℝ) * (1 / (16 * l)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hJl) (by positivity)
      _ = _ := by field_simp

/-- For a prime packet whose products of at most `l` primes are small enough, bound the
number of same-side differences avoiding all those primes. -/
theorem Decomposition.avoiding (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q y l : ℕ} {U P : Finset ℕ} {t : ℝ},
      (∀ u ∈ U, u ∈ A ∧ u ≤ Q^2) → 0 < l → Even l → 1 ≤ y → y^l ≤ Q →
      (∀ p ∈ P, p.Prime ∧ 16*l ≤ p ∧ p ≤ y) →
      0 ≤ t → t ≤ 1 → (∀ p ∈ P, t ≤ 1 - t * invOcc U p) →
      (#{uv ∈ U ×ˢ U | ∀ p ∈ P, (uv.1 : ZMod p) ≠ uv.2} : ℝ) ≤
        C * Q * #U * packetCost U P l t := by
  obtain ⟨C,hC,hg⟩ := h.bessel hA hB
  refine ⟨C,hC,?_⟩
  intro Q y l U P t hU hl he hy hq hP ht ht' hs
  obtain ⟨hW,hJ⟩ := packet_admissible hl hy hP hq
  have hQ : 0 < Q := (pow_pos hy l).trans_le hq
  have hb := hg Q hQ U hU (smallSets P l) hW hJ (fun _ ↦ 1)
  have hc : 0 ≤ packetCost U P l t := by
    unfold packetCost
    exact add_nonneg (prod_nonneg (fun p hp ↦ ht.trans (hs p hp)))
      (mul_nonneg (pow_nonneg ht l) (prod_nonneg (fun p _ ↦ by unfold invOcc; positivity)))
  apply (packet_avoiding ht ht' hs he).trans
  apply mul_le_mul_of_nonneg_right _ hc
  simpa using hb

end
end Erdos431
