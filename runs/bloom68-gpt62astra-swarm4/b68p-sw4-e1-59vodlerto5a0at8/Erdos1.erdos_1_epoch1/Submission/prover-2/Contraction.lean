import Submission.Gadget
import Submission.Compose
import Submission.Heights

/-! # Contraction of the normalized weight bound -/

namespace DSS

/-- A nonempty free integer family with all magnitudes at most `R * 2^n`,
where `n` is the size of the family. -/
def Small (R : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → ℤ, Free w ∧ ∀ i, |(w i : ℝ)| ≤ R * (2 : ℝ) ^ n

private lemma free_ne_zero {ι : Type*} [Fintype ι] {w : ι → ℤ} (hw : Free w) :
    ∀ i, w i ≠ 0 := by
  classical
  intro i hi
  let z (j : ι) : ℤ := if i = j then 1 else 0
  have hz (j : ι) : -1 ≤ z j ∧ z j ≤ 1 := by by_cases h : i = j <;> simp [z, h]
  have hs : ∑ j, z j * w j = 0 := by simp [z, ite_mul, hi]
  simpa [z] using hw z hz hs i

private lemma free_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {w : ι → ℤ} (hw : Free w) : Free (fun k => w (e.symm k)) := by
  intro z hz hs k
  have hs' : ∑ i, z (e i) * w i = 0 := by
    simpa only [e.symm_apply_apply] using (e.sum_comp (fun k => z k * w (e.symm k))).trans hs
  simpa only [e.apply_symm_apply] using hw (fun i => z (e i)) (fun i => hz (e i)) hs' (e.symm k)

/-- Replacing each weight by a local gadget contracts the normalized bound:
the local factor `5/6` times the product overhead `9/8` is `15/16`. -/
theorem small_contract {R : ℝ} (hR : 0 ≤ R) (small : Small R) : Small ((15/16 : ℝ) * R) := by
  classical
  obtain ⟨n, hn, w, hw, hb⟩ := small
  obtain ⟨h, hh, hq, hrel, hprod⟩ := choose_heights w (free_ne_zero hw)
  choose c hc using fun j => local_gadget (h j) (hh j).1 (hh j).2
  let I := (Σ j : Fin n, Fin (h j + 1))
  let W (p : I) : ℤ :=
    w p.1 * (∏ k ∈ Finset.univ.erase p.1, ((2 : ℤ) ^ h k + 1)) * c p.1 p.2
  have hW : Free W := composeFree w hw h c hc hq hrel
  have hcard : Fintype.card I = n + ∑ j, h j := by
    simp [I, Fintype.card_sigma, Finset.sum_add_distrib, Nat.add_comm]
  have hpow : (2 : ℝ) ^ Fintype.card I = 2 ^ n * ∏ j, (2 : ℝ) ^ h j := by
    rw [hcard, pow_add, Finset.prod_pow_eq_pow_sum]
  let q (j : Fin n) : ℝ := 2 ^ h j + 1
  have hmag (p : I) : |(W p : ℝ)| ≤ (15/16 * R) * (2 : ℝ) ^ Fintype.card I := by
    obtain ⟨j, i⟩ := p
    let E := ∏ k ∈ Finset.univ.erase j, q k
    have hE : 0 ≤ E := Finset.prod_nonneg fun k _ => by dsimp [q]; positivity
    have hEq : E * q j = ∏ k, q k := Finset.prod_erase_mul _ q (Finset.mem_univ j)
    have hloc : 6 * |(c j i : ℝ)| ≤ 5 * q j := by
      dsimp only [q]
      exact_mod_cast (hc j).1 i
    have hloc' : |(c j i : ℝ)| ≤ (5/6) * q j := by linarith
    have hcast : (W ⟨j, i⟩ : ℝ) = (w j : ℝ) * E * (c j i : ℝ) := by
      simp [W, E, q]
    calc
      |(W ⟨j, i⟩ : ℝ)| = |(w j : ℝ)| * E * |(c j i : ℝ)| := by
        rw [hcast, abs_mul, abs_mul, abs_of_nonneg hE]
      _ ≤ (R * 2 ^ n) * E * ((5/6) * q j) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hb j) hE) hloc' (abs_nonneg _) (by positivity)
      _ = (5/6 * (R * 2 ^ n)) * ∏ k, q k := by rw [← hEq]; ring
      _ ≤ (5/6 * (R * 2 ^ n)) * ((9/8) * ∏ k, (2 : ℝ) ^ h k) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (15/16 * R) * (2 : ℝ) ^ Fintype.card I := by rw [hpow]; ring
  let e := Fintype.equivFin I
  exact ⟨Fintype.card I, by rw [hcard]; omega, fun k => W (e.symm k), free_reindex e hW,
    fun k => hmag (e.symm k)⟩

end DSS
