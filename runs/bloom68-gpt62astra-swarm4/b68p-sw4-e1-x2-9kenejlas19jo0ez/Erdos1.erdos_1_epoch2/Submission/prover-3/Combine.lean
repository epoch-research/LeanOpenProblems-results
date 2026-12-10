import Submission.Gadget

/-! # Combining rigid binary blocks with coprime moduli -/

namespace DSS1

def Free {ι : Type*} [Fintype ι] (h : ι → ℤ) : Prop :=
  ∀ (e : ι → ℤ), (∀ i, -1 ≤ e i ∧ e i ≤ 1) → ∑ i, e i * h i = 0 → ∀ i, e i = 0

variable {ι : Type*} [Fintype ι]

noncomputable def others (q : ι → ℕ) (i : ι) : ℕ := by
  classical exact ∏ j ∈ Finset.univ.erase i, q j

private theorem q_mul_others (q : ι → ℕ) (i : ι) :
    q i * others q i = ∏ j, q j := by
  classical exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)

noncomputable def combo (h : ι → ℤ) {m q : ι → ℕ} (b : ∀ i, Block (m i) (q i))
    (a : Σ i, Fin (m i)) : ℤ := h a.1 * (others q a.1 : ℤ) * (b a.1).w a.2

theorem combo_bound {h : ι → ℤ} {m q : ι → ℕ} (b : ∀ i, Block (m i) (q i))
    {B : ℕ} (hb : ∀ i, (h i).natAbs ≤ B) (a : Σ i, Fin (m i)) :
    6 * (combo h b a).natAbs ≤ 5 * (∏ i, q i) * B := by
  rcases a with ⟨i, j⟩
  simp only [combo, Int.natAbs_mul, Int.natAbs_natCast]
  calc
    _ = (6 * ((b i).w j).natAbs * (h i).natAbs) * others q i := by ring
    _ ≤ (5 * q i * B) * others q i := Nat.mul_le_mul_right _ (Nat.mul_le_mul ((b i).bound j) (hb i))
    _ = 5 * (∏ i, q i) * B := by rw [← q_mul_others q i]; ring

theorem combo_free {h : ι → ℤ} {m q : ι → ℕ} (b : ∀ i, Block (m i) (q i))
    (hf : Free h) (hq : ∀ i, 0 < q i)
    (hp : Pairwise fun i j => Nat.Coprime (q i) (q j))
    (hc : ∀ i, Nat.Coprime (q i) (h i).natAbs) : Free (combo h b) := by
  classical
  intro e he hs
  let f (i : ι) : ℤ := ∑ j, e ⟨i, j⟩ * (b i).w j
  let s (i : ι) : ℤ := h i * (others q i : ℤ) * f i
  have hsum : ∑ i, s i = 0 := by
    rw [← hs, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [s, f, Finset.mul_sum, combo]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hd (i : ι) : (q i : ℤ) ∣ f i := by
    have hdj (j : ι) (hji : j ≠ i) : (q i : ℤ) ∣ s j := by
      have H : q i ∣ others q j := Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩)
      exact (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr H) _).mul_right _
    have hrest : (q i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, s j := by
      exact Finset.dvd_sum fun j hj => hdj j (Finset.mem_erase.mp hj).1
    have hsi : (q i : ℤ) ∣ s i := by
      apply (dvd_add_right hrest).mp
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hsum]
      exact dvd_zero _
    have cop : Nat.Coprime (q i) (others q i) :=
      Nat.Coprime.prod_right fun j hj => hp (Finset.mem_erase.mp hj).1.symm
    apply IsCoprime.dvd_of_dvd_mul_left _ hsi
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using (hc i).mul_right cop
  have hw (i : ι) : ∃ t : ℤ, (-1 ≤ t ∧ t ≤ 1) ∧ f i = (q i : ℤ) * t ∧
      (t = 0 → ∀ j, e ⟨i, j⟩ = 0) := by
    rcases (b i).rigid (fun j => e ⟨i, j⟩) (fun j => he ⟨i, j⟩) (hd i) with h | h | h
    · exact ⟨0, by norm_num, by simp [f, h], fun _ => h⟩
    · exact ⟨1, by norm_num, by simpa only [mul_one] using h, by norm_num⟩
    · exact ⟨-1, by norm_num, by simpa only [mul_neg_one] using h, by norm_num⟩
  choose t ht hft htz using hw
  have Hz : ((∏ i, q i : ℕ) : ℤ) * (∑ i, t i * h i) = 0 := by
    rw [Finset.mul_sum]
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← q_mul_others q i, Nat.cast_mul]
    dsimp only [s]
    rw [hft]
    ring
  have Hprod : (∏ i, q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hq i).ne')
  have htzero := hf t ht ((mul_eq_zero.mp Hz).resolve_left (by exact_mod_cast Hprod))
  rintro ⟨i, j⟩
  exact htz i (htzero i) j

end DSS1
