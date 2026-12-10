import Submission.KernelDefs

/-!
# Energy, trace, and tail bounds for signed ultrametric similarities

The scalar energy estimate follows by cancelling a pair of opposite signs with
maximal opposite similarity. Ultrametricity makes the pair's interaction with
every other vertex nonpositive. This avoids auxiliary Gram matrices entirely.
-/

namespace Erdos126Kernel

namespace SignedUltrametric

variable {ι : Type*}

/-- The ordered-pair energy, with its zero diagonal included. -/
noncomputable def energy (K : SignedUltrametric ι) (A : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, (K.op i j - K.same i j)

private theorem energy_insert [DecidableEq ι] (K : SignedUltrametric ι) (A : Finset ι)
    (a : ι) (ha : a ∉ A) :
    K.energy (insert a A) = K.energy A +
      2 * ∑ k ∈ A, (K.op a k - K.same a k) := by
  classical
  simp only [energy, Finset.sum_insert ha, op_self, same_self, sub_self, zero_add]
  rw [Finset.sum_add_distrib]
  have hs : (∑ k ∈ A, (K.op k a - K.same k a)) =
      ∑ k ∈ A, (K.op a k - K.same a k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [K.op_symm k a, K.same_symm k a]
  rw [hs]
  ring

private theorem pair_energy_nonpos (K : SignedUltrametric ι) {a b k : ι}
    (hab : K.sign a ≠ K.sign b) (hak : a ≠ k) (hbk : b ≠ k)
    (ha : K.op a k ≤ K.op a b) (hb : K.op b k ≤ K.op a b) :
    (K.op a k - K.same a k) + (K.op b k - K.same b k) ≤ 0 := by
  by_cases hsign : K.sign a = K.sign k
  · have hbks : K.sign b ≠ K.sign k := by
      intro h
      exact hab (hsign.trans h.symm)
    have hbk_le : K.h b k ≤ K.h a b := by
      simpa [op, hab, hbks] using hb
    have hu := K.ultra a b k hak
    rw [min_eq_right hbk_le] at hu
    simpa [op, same, hsign, hbks] using sub_nonpos.mpr hu
  · have hbks : K.sign b = K.sign k := by
      cases hsa : K.sign a <;> cases hsb : K.sign b <;>
        cases hsk : K.sign k <;> simp_all
    have hak_le : K.h a k ≤ K.h b a := by
      simpa [op, hab, hsign, K.symm b a] using ha
    have hu := K.ultra b a k hbk
    rw [min_eq_right hak_le] at hu
    simpa [op, same, hsign, hbks] using sub_nonpos.mpr hu

/-- A single coordinate has energy at most one copy of `U` per vertex.
Only opposite-sign similarities need to be bounded. -/
theorem energy_le (K : SignedUltrametric ι) (A : Finset ι) {U : ℝ}
    (hU : 0 ≤ U)
    (hbound : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → K.op i j ≤ U) :
    K.energy A ≤ (A.card : ℝ) * U := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hpos : ∃ i ∈ A, ∃ j ∈ A, 0 < K.op i j
    · obtain ⟨i, hi, j, hj, hij⟩ := hpos
      obtain ⟨⟨a, b⟩, habA, hmax⟩ :=
        (A ×ˢ A).exists_max_image (fun p : ι × ι => K.op p.1 p.2)
          ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩
      obtain ⟨haA, hbA⟩ := Finset.mem_product.mp habA
      have habpos : 0 < K.op a b := hij.trans_le (hmax (i, j)
        (Finset.mem_product.mpr ⟨hi, hj⟩))
      have habsign : K.sign a ≠ K.sign b := by
        intro h
        simp [op, h] at habpos
      have hab : a ≠ b := by
        intro h
        exact habsign (congrArg K.sign h)
      let B := (A.erase a).erase b
      have hB : B ⊆ A := fun k hk =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      have haB : a ∉ B := by simp [B]
      have hbB : b ∉ B := by simp [B]
      have hbAa : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbA⟩
      have hA : A = insert a (insert b B) := by
        rw [show insert b B = A.erase a from Finset.insert_erase hbAa]
        exact (Finset.insert_erase haA).symm
      have hBlt : B ⊂ A := by
        exact Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset b (A.erase a))
          (Finset.erase_ssubset haA)
      have hsmall : K.energy B ≤ (B.card : ℝ) * U :=
        ih B hBlt (fun k hk l hl hkl => hbound k (hB hk) l (hB hl) hkl)
      have hcross : (∑ k ∈ B,
          ((K.op a k - K.same a k) + (K.op b k - K.same b k))) ≤ 0 := by
        apply Finset.sum_nonpos
        intro k hk
        apply K.pair_energy_nonpos habsign
        · exact fun h => haB (h ▸ hk)
        · exact fun h => hbB (h ▸ hk)
        · exact hmax (a, k) (Finset.mem_product.mpr ⟨haA, hB hk⟩)
        · exact hmax (b, k) (Finset.mem_product.mpr ⟨hbA, hB hk⟩)
      have hdecomp : K.energy A = K.energy B + 2 * K.op a b +
          2 * ∑ k ∈ B,
            ((K.op a k - K.same a k) + (K.op b k - K.same b k)) := by
        rw [hA, K.energy_insert (insert b B) a (by simp [hab, haB]),
          K.energy_insert B b hbB, Finset.sum_insert hbB]
        simp only [same, if_neg habsign]
        rw [Finset.sum_add_distrib]
        ring
      have hcard : (A.card : ℝ) = (B.card : ℝ) + 2 := by
        rw [hA, Finset.card_insert_of_notMem (by simp [hab, haB]),
          Finset.card_insert_of_notMem hbB]
        push_cast
        ring
      rw [hdecomp, hcard]
      have hu := hbound a haA b hbA hab
      linarith
    · have hnonpos : K.energy A ≤ 0 := by
        apply Finset.sum_nonpos
        intro i hi
        apply Finset.sum_nonpos
        intro j hj
        have hop : K.op i j ≤ 0 := le_of_not_gt (fun h => hpos ⟨i, hi, j, hj, h⟩)
        exact sub_nonpos.mpr (hop.trans (K.same_nonneg i j))
      exact hnonpos.trans (mul_nonneg (Nat.cast_nonneg _) hU)

end SignedUltrametric

variable {ι κ : Type*}

/-- Summing the single-coordinate estimate bounds the total ordered-pair energy. -/
theorem energy_bound (A : Finset ι) (P : Finset κ)
    (K : κ → SignedUltrametric ι) {U : ℝ} (hU : 0 ≤ U)
    (hbound : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → sumOp P K i j ≤ U) :
    (∑ i ∈ A, ∑ j ∈ A, (sumOp P K i j - sumSame P K i j)) ≤
      (A.card : ℝ) * (P.card : ℝ) * U := by
  classical
  have hp : ∀ p ∈ P, (K p).energy A ≤ (A.card : ℝ) * U := by
    intro p hp
    apply (K p).energy_le A hU
    intro i hi j hj hij
    exact (Finset.single_le_sum (fun q hq => (K q).op_nonneg i j) hp).trans
      (hbound i hi j hj hij)
  calc
    (∑ i ∈ A, ∑ j ∈ A, (sumOp P K i j - sumSame P K i j)) =
        ∑ p ∈ P, (K p).energy A := by
      simp only [sumOp, sumSame, ← Finset.sum_sub_distrib, SignedUltrametric.energy]
      simp_rw [Finset.sum_comm (s := A) (t := P)]
    _ ≤ ∑ p ∈ P, (A.card : ℝ) * U := Finset.sum_le_sum hp
    _ = (A.card : ℝ) * (P.card : ℝ) * U := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- **TRACE**: a uniform positive off-diagonal gap bounds the number of vertices. -/
theorem trace_bound (A : Finset ι) (P : Finset κ)
    (K : κ → SignedUltrametric ι) {U g : ℝ} (hU : 0 ≤ U) (hg : 0 < g)
    (hbound : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → sumOp P K i j ≤ U)
    (hgap : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      g ≤ sumOp P K i j - sumSame P K i j) :
    (A.card : ℝ) * g ≤ g + (P.card : ℝ) * U := by
  classical
  by_cases hA : A.Nonempty
  · have hcard : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hrow : ∀ i ∈ A, (A.card : ℝ) * g ≤
        (∑ j ∈ A, (sumOp P K i j - sumSame P K i j)) + g := by
      intro i hi
      calc
        (A.card : ℝ) * g = ∑ j ∈ A, g := by simp
        _ ≤ ∑ j ∈ A, ((sumOp P K i j - sumSame P K i j) +
            if i = j then g else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          by_cases hij : i = j
          · subst j
            simp [sumOp, sumSame]
          · simpa [hij] using hgap i hi j hj hij
        _ = _ := by
          rw [Finset.sum_add_distrib]
          simp [hi]
    have hrows := Finset.sum_le_sum hrow
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hrows
    have he := energy_bound A P K hU hbound
    apply (mul_le_mul_iff_right₀ hcard).mp
    nlinarith
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [he]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact add_nonneg hg.le (mul_nonneg (Nat.cast_nonneg _) hU)

/-- **TAIL**: a positive score against an arbitrary anchor bounds a threshold set.
The anchor is not required to belong to `A`. Removing its coordinate produces
the positive gap needed by `trace_bound`. -/
theorem tail_bound (A : Finset ι) (P : Finset κ)
    (K : κ → SignedUltrametric ι) (q : κ) (hq : q ∈ P) (j : ι)
    {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t)
    (hbound : ∀ i ∈ A, ∀ k ∈ A, i ≠ k → sumOp P K i k ≤ U)
    (hgap : ∀ i ∈ A, ∀ k ∈ A, i ≠ k →
      0 ≤ sumOp P K i k - sumSame P K i k)
    (hscore : ∀ i ∈ A, t ≤ (K q).op i j) :
    (A.card : ℝ) * t ≤ t + (P.card : ℝ) * U := by
  classical
  have hsign : ∀ i ∈ A, (K q).sign i ≠ (K q).sign j := by
    intro i hi heq
    have hs := hscore i hi
    simp only [SignedUltrametric.op, heq, ne_eq, not_true_eq_false, if_false] at hs
    exact (not_le_of_gt ht) hs
  have hbound' : ∀ i ∈ A, ∀ k ∈ A, i ≠ k →
      sumOp (P.erase q) K i k ≤ U := by
    intro i hi k hk hik
    apply le_trans _ (hbound i hi k hk hik)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q P)
      (fun p hp _ => (K p).op_nonneg i k)
  have hgap' : ∀ i ∈ A, ∀ k ∈ A, i ≠ k →
      t ≤ sumOp (P.erase q) K i k - sumSame (P.erase q) K i k := by
    intro i hi k hk hik
    have hsi := hsign i hi
    have hsk := hsign k hk
    have heq : (K q).sign i = (K q).sign k := by
      cases hi' : (K q).sign i <;> cases hk' : (K q).sign k <;>
        cases hj' : (K q).sign j <;> simp_all
    have hiT : t ≤ (K q).h i j := by
      simpa [SignedUltrametric.op, hsi] using hscore i hi
    have hkT : t ≤ (K q).h j k := by
      simpa [SignedUltrametric.op, hsk, (K q).symm k j] using hscore k hk
    have hs : t ≤ (K q).same i k := by
      simpa [SignedUltrametric.same, heq] using
        (le_min hiT hkT).trans ((K q).ultra i j k hik)
    have ho : (K q).op i k = 0 := by
      simp [SignedUltrametric.op, heq]
    have hop : sumOp (P.erase q) K i k = sumOp P K i k := by
      have h := Finset.sum_erase_add P (fun p => (K p).op i k) hq
      simpa [sumOp, ho] using h
    have hsame : sumSame (P.erase q) K i k + (K q).same i k =
        sumSame P K i k := Finset.sum_erase_add P (fun p => (K p).same i k) hq
    have hg := hgap i hi k hk hik
    rw [hop]
    linarith
  have htrace := trace_bound A (P.erase q) K hU ht hbound' hgap'
  exact htrace.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) hU))

end Erdos126Kernel
