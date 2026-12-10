import Submission.OrderDecodeProduct

/-! # Decode a near-perfect table into partial-product data

Prune first for agreement with the column completions and for the square
test. In the second pruning, charge an unsuccessful input if it, or its
decoded output, was discarded, or if the product error was too large.
All pruning is done on row indices, before taking images in the permutation
group; separation proves injectivity on the retained indices.
-/

namespace Cap713
open Finset Equiv
open scoped Classical

namespace OrderDecode
noncomputable section
variable {w : ℕ}

/-- The tolerance in the `RoundData` interface. -/
def tol : ℚ := 1 / 1000

private theorem threshold (e : ℚ) (he : 0 ≤ e) : bit (tol < e) ≤ 1000*e := by
  by_cases h : tol < e
  · rw [bit, if_pos h]; unfold tol at h; linarith
  · rw [bit, if_neg h]; positivity

private theorem small_pd (hw : 0 < w) {a b : P w} (h : hd a b ≤ tol) :
    1000 * pd a b ≤ w := by
  rw [hd_eq, tol, div_le_div_iff₀ (by positivity) (by norm_num)] at h
  exact_mod_cast (show (1000:ℚ) * (pd a b : ℚ) ≤ (w:ℚ) by linarith)

/-- At most a thousandth bad, measured by the uniform rational average. -/
private theorem good_card (hw : 0 < w) (bad : Fin w → Prop) [DecidablePred bad]
    (h : (𝕄 i, bit (bad i)) ≤ tol) :
    999*w ≤ 1000 * #{i | ¬bad i} := by
  rw [mean_bit, tol, div_le_div_iff₀ (by positivity) (by norm_num)] at h
  have he := card_filter_add_card_filter_not (s := univ) (fun i => bad i)
  rw [card_univ, Fintype.card_fin] at he
  have hn : 1000 * #{i | bad i} ≤ w := by
    exact_mod_cast (show (1000:ℚ) * (#{i | bad i} : ℕ) ≤ (w:ℚ) by linarith)
  omega

/-- The complement of the Hamming distance between two distinct rows is
bounded by their two discrepancies from the injective column completions. -/
private theorem separate (hw : 0 < w) (R : Rows w) {i j : Fin w} (hne : i ≠ j)
    (hi : (𝕄 x, bit (R.a i x ≠ R.c x i)) ≤ tol)
    (hj : (𝕄 x, bit (R.a j x ≠ R.c x j)) ≤ tol) :
    9*w ≤ 10 * pd (R.a i) (R.a j) := by
  have point (x : Fin w) : (1:ℚ) ≤ bit (R.a i x ≠ R.a j x) +
      bit (R.a i x ≠ R.c x i) + bit (R.a j x ≠ R.c x j) := by
    have imp : R.a i x = R.a j x → R.a i x ≠ R.c x i ∨ R.a j x ≠ R.c x j := by
      intro eq
      by_contra! h
      exact hne ((R.c x).injective (h.1.symm.trans (eq.trans h.2)))
    have h₁ := (bit_mono imp).trans (bit_or _ _)
    have h₂ := bit_not (R.a i x = R.a j x)
    linarith only [h₁, h₂]
  have hsep := mean_mono point
  simp only [mean_const hw, mean_add] at hsep
  have hh : (9:ℚ)/10 ≤ hd (R.a i) (R.a j) := by
    unfold hd; unfold tol at hi hj; linarith only [hsep, hi, hj]
  rw [hd_eq, div_le_div_iff₀ (by norm_num) (by positivity)] at hh
  exact_mod_cast (show 9*(w:ℚ) ≤ 10*(pd (R.a i) (R.a j) : ℚ) by linarith)

theorem prune (hw : 0 < w) (R : Rows w) : Nonempty (RoundData w) := by
  obtain ⟨k, hk⟩ := decode_products hw R
  let a := R.a
  let u (i : Fin w) := 𝕄 x, bit (a i x ≠ R.c x i)
  let v (i : Fin w) := hd (a i * a i) 1
  let bad (i : Fin w) := tol < u i ∨ tol < v i
  let G : Finset (Fin w) := univ.filter (fun i => ¬bad i)
  have hu : mean u ≤ β := R.holes
  have hv : mean v ≤ β := R.invol
  have pbad : (𝕄 i, bit (bad i)) ≤ 2000*β := by
    have hp (i : Fin w) : bit (bad i) ≤ 1000*u i + 1000*v i :=
      (bit_or _ _).trans (add_le_add (threshold _ (mean_nonneg (fun _ => bit_nonneg _)))
        (threshold _ (hd_nonneg _ _)))
    have hm := mean_mono hp
    simp only [mean_add, mean_scale] at hm
    linarith only [hm, hu, hv]
  have good {i : Fin w} (hi : i ∈ G) : u i ≤ tol ∧ v i ≤ tol := by
    simpa only [G, mem_filter, mem_univ, true_and, bad, not_or, not_lt] using hi
  have sep {i j : Fin w} (hi : i ∈ G) (hj : j ∈ G) (hne : i ≠ j) :
      9*w ≤ 10*pd (a i) (a j) := separate hw R hne (good hi).1 (good hj).1
  have inj : Set.InjOn a ↑G := by
    intro i hi j hj eq
    by_contra hne
    have hs := sep hi hj hne
    rw [eq] at hs
    simp [pd] at hs
    omega
  let err (i j : Fin w) := hd (a i * a j) (a (k j i))
  have herr : (𝕄 i, 𝕄 j, err i j) ≤ 12*β := hk
  let miss (i j : Fin w) := bad j ∨ bad (k j i) ∨ tol < err i j
  let loss (i : Fin w) := 𝕄 j, bit (miss i j)
  have punif : (𝕄 i, 𝕄 j, bit (bad (k j i))) = (𝕄 i, bit (bad i)) :=
    mean_scan hw k (fun t => bit (bad t))
  have ploss : mean loss ≤ 16000*β := by
    have hp (i j : Fin w) : bit (miss i j) ≤ bit (bad j) + bit (bad (k j i)) + 1000*err i j := by
      change bit (bad j ∨ bad (k j i) ∨ tol < err i j) ≤ _
      linarith only [bit_or (bad j) (bad (k j i) ∨ tol < err i j),
        bit_or (bad (k j i)) (tol < err i j), threshold (err i j) (hd_nonneg _ _)]
    have hm := mean_mono (fun i => mean_mono (hp i))
    simp only [mean_add, mean_scale, mean_const hw, punif] at hm
    change mean loss ≤ _ at hm
    linarith only [hm, pbad, herr]
  let discard (i : Fin w) := bad i ∨ tol < loss i
  let A : Finset (Fin w) := univ.filter (fun i => ¬discard i)
  have pdiscard : (𝕄 i, bit (discard i)) ≤ tol := by
    have hp (i : Fin w) : bit (discard i) ≤ bit (bad i) + 1000*loss i :=
      (bit_or _ _).trans (add_le_add_right (threshold (loss i) (mean_nonneg (fun _ => bit_nonneg _))) _)
    have hm := mean_mono hp
    simp only [mean_add, mean_scale] at hm
    calc
      _ ≤ _ := hm
      _ ≤ 2000*β + 1000*(16000*β) := by linarith only [pbad, ploss]
      _ ≤ tol := by norm_num [tol, β]
  have keep {i : Fin w} (hi : i ∈ A) : ¬bad i ∧ loss i ≤ tol := by
    simpa only [A, mem_filter, mem_univ, true_and, discard, not_or, not_lt] using hi
  have sub : A ⊆ G := fun _ hi => mem_filter.mpr ⟨mem_univ _, (keep hi).1⟩
  have small : (G.image a).card ≤ w :=
    card_image_le.trans (by simpa only [Fintype.card_fin] using card_le_univ G)
  refine ⟨{ S := G.image a, B := A.image a, sub := image_subset_image sub,
            big := ?_, small := small, sep := ?_, invtest := ?_, matched := ?_ }⟩
  · rw [card_image_of_injOn (inj.mono sub)]
    exact good_card hw discard pdiscard
  · intro b hb d hd' ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd'
    exact sep hi hj (fun e => ne (congrArg a e))
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    exact small_pd hw (good (sub hi)).2
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    let J : Finset (Fin w) := univ.filter (fun j => ¬miss i j)
    have info {j : Fin w} (hj : j ∈ J) : ¬bad j ∧ ¬bad (k j i) ∧ err i j ≤ tol := by
      simpa only [J, mem_filter, mem_univ, true_and, miss, not_or, not_lt] using hj
    have subJ : J ⊆ G := fun _ hj => mem_filter.mpr ⟨mem_univ _, (info hj).1⟩
    have cardJ : 999*w ≤ 1000*J.card := good_card hw (miss i) (keep hi).2
    have mat : J.card ≤ ((G.image a).filter (fun z => ∃ y ∈ G.image a,
        1000 * pd (a i * z) y ≤ w)).card := by
      apply card_le_card_of_injOn a _ (inj.mono subJ)
      intro j hj
      obtain ⟨_, hout, he⟩ := info hj
      exact mem_filter.mpr ⟨mem_image_of_mem a (subJ hj), a (k j i),
        mem_image_of_mem a (mem_filter.mpr ⟨mem_univ _, hout⟩), small_pd hw he⟩
    exact (Nat.mul_le_mul_left 999 small).trans (cardJ.trans (Nat.mul_le_mul_left 1000 mat))

end
end OrderDecode

/-- A table passing all but a `10⁻¹⁶` fraction of its ordered intercalate
tests supplies the separated permutations and partial products in `RoundData`. -/
theorem roundData_of_table {w : ℕ} (hw : 0 < w) (T : Table w)
    (h : (10^16-1)*w^3 ≤ 10^16*T.tests) : Nonempty (RoundData w) := by
  obtain ⟨R⟩ := OrderDecode.rows_of_table hw T h
  exact OrderDecode.prune hw R

end Cap713
