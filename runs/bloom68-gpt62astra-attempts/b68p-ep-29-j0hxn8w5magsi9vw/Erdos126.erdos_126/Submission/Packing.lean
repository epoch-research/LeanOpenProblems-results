import Submission.Ratios

/-! A packing bound for clusters defined by a large weight at a single coordinate. -/

namespace Erdos126.Aux

/-- The energy counts each unordered pair in both orientations. -/
private noncomputable def energy (q : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ a ∈ B.offDiag, weight q a.1 a.2

private theorem energy_eq_double_sum (q : ℕ) (B : Finset ℕ) :
    energy q B = ∑ x ∈ B, ∑ y ∈ B, weight q x y := by
  calc
    energy q B = ∑ a ∈ B ×ˢ B, weight q a.1 a.2 := by
      apply Finset.sum_subset
      · intro a ha
        obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp ha
        exact Finset.mem_product.mpr ⟨hx, hy⟩
      · intro a ha hn
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp ha
        have he : a.1 = a.2 := by
          by_contra h
          exact hn (Finset.mem_offDiag.mpr ⟨hx, hy, h⟩)
        simp [he]
    _ = _ := Finset.sum_product B B _

private theorem energy_insert (q : ℕ) {B : Finset ℕ} {x : ℕ} (hx : x ∉ B) :
    energy q (insert x B) = energy q B + 2 * ∑ c ∈ B, weight q x c := by
  simp only [energy_eq_double_sum, Finset.sum_insert hx, weight_self, zero_add,
    Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ B) => weight_swap q c x)]
  ring

/-- Remove the endpoints of a maximal pair. Their combined interaction with each
remaining point is nonpositive, so only the two orientations of the pair cost energy. -/
private theorem energy_le {q : ℕ} {A B : Finset ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hmax : ∀ x ∈ A, ∀ y ∈ A, weight q x y ≤ L)
    (htri : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      0 < weight q x z + weight q y z →
      weight q x y ≤ max (weight q x z) (weight q y z) - (weight q x z + weight q y z))
    (hBA : B ⊆ A) : energy q B ≤ B.card * L := by
  classical
  induction B using Finset.strongInductionOn with | _ B ih
  by_cases hne : B.offDiag.Nonempty
  · obtain ⟨⟨x, y⟩, hmem, hpeak⟩ :=
      B.offDiag.exists_max_image (fun a => weight q a.1 a.2) hne
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hmem
    let C := (B.erase x).erase y
    have hCB : C ⊂ B :=
      ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hx)
    have hyC : y ∉ C := Finset.notMem_erase _ _
    have hy' : insert y C = B.erase x := Finset.insert_erase (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
    have hx' : x ∉ insert y C := by simp [hy']
    have hB' : insert x (insert y C) = B := by rw [hy', Finset.insert_erase hx]
    have hcross : ∑ c ∈ C, (weight q x c + weight q y c) ≤ 0 := by
      apply Finset.sum_nonpos
      intro c hc
      obtain ⟨hcy, hc'⟩ := Finset.mem_erase.mp hc
      obtain ⟨hcx, hcB⟩ := Finset.mem_erase.mp hc'
      by_contra! hpos
      have ht := htri x (hBA hx) y (hBA hy) c (hBA hcB) hxy hcx.symm hcy.symm hpos
      have hm : max (weight q x c) (weight q y c) ≤ weight q x y := max_le
        (hpeak (x, c) (Finset.mem_offDiag.mpr ⟨hx, hcB, hcx.symm⟩))
        (hpeak (y, c) (Finset.mem_offDiag.mpr ⟨hy, hcB, hcy.symm⟩))
      linarith only [ht, hm, hpos]
    have hcard : (B.card : ℝ) = C.card + 2 := by
      rw [← hB', Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hyC]
      push_cast
      ring
    have he : energy q B = energy q C + 2 * weight q x y +
        2 * ∑ c ∈ C, (weight q x c + weight q y c) := by
      calc
        energy q B = energy q (insert x (insert y C)) := congrArg (energy q) hB'.symm
        _ = _ := by
          rw [energy_insert q hx', energy_insert q hyC, Finset.sum_insert hyC,
            Finset.sum_add_distrib]
          ring
    rw [he, hcard, add_mul]
    linarith only [ih C hCB (hCB.subset.trans hBA), hmax x (hBA hx) y (hBA hy), hcross]
  · rw [energy, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) hL

open Classical in
/-- Only quadratically many points can have weight at least `w` to a fixed center
at one coordinate. -/
theorem cluster_bound {A S : Finset ℕ} {L w : ℝ} (hw : 0 < w)
    (hL : L = 4 * (S.card : ℝ) * w)
    (hmax : ∀ p ∈ S, ∀ x ∈ A, ∀ y ∈ A, weight p x y ≤ L)
    (hsum : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0 < ∑ p ∈ S, weight p x y)
    (htri : ∀ p ∈ S, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      0 < weight p x z + weight p y z →
      weight p x y ≤ max (weight p x z) (weight p y z) - (weight p x z + weight p y z))
    {p z : ℕ} (hp : p ∈ S) (hz : z ∈ A) :
    (A.filter (fun x => w ≤ weight p x z)).card ≤ 1 + 4 * S.card ^ 2 := by
  classical
  let D := A.filter (fun x => w ≤ weight p x z)
  change D.card ≤ 1 + 4 * S.card ^ 2
  rcases D.eq_empty_or_nonempty with hempty | hD
  · simp [hempty]
  have hd : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hD
  have hDA : D ⊆ A := Finset.filter_subset _ _
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hDz : z ∉ D := by
    intro hzD
    have h : w ≤ weight p z z := (Finset.mem_filter.mp hzD).2
    exact hw.not_ge (by simpa only [weight_self] using h)
  -- The two large weights to z force a negative weight on every pair in D.
  have hpairs : ∀ a ∈ D.offDiag, weight p a.1 a.2 ≤ -w := by
    intro ⟨b, c⟩ hbc
    obtain ⟨hb, hc, hne⟩ := Finset.mem_offDiag.mp hbc
    have hb' : w ≤ weight p b z := (Finset.mem_filter.mp hb).2
    have hc' : w ≤ weight p c z := (Finset.mem_filter.mp hc).2
    have ht := htri p hp b (hDA hb) c (hDA hc) z hz hne
      (fun he => hDz (he ▸ hb)) (fun he => hDz (he ▸ hc)) (by linarith only [hw, hb', hc'])
    apply ht.trans (sub_le_iff_le_add.mpr ?_)
    exact max_le (by linarith only [hc']) (by linarith only [hb'])
  have hEp : energy p D ≤ -(D.card * (((D.card : ℝ) - 1) * w)) := by
    calc
      energy p D ≤ ∑ _a ∈ D.offDiag, -w := Finset.sum_le_sum hpairs
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _),
          Nat.cast_mul]
        ring
  -- The other coordinates each contribute at most |D| L.
  have hother : ∑ q ∈ S.erase p, energy q D ≤ D.card * (S.card * L) := by
    calc
      _ ≤ ∑ _q ∈ S.erase p, D.card * L := by
        apply Finset.sum_le_sum
        intro q hq
        have hqS := Finset.mem_of_mem_erase hq
        exact energy_le hL0 (hmax q hqS) (htri q hqS) hDA
      _ = ((S.erase p).card : ℝ) * (D.card * L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (D.card * L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le)
          (mul_nonneg (Nat.cast_nonneg _) hL0)
      _ = _ := by ring
  have htotal : 0 ≤ ∑ q ∈ S, energy q D := by
    unfold energy
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro a ha
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp ha
    exact (hsum _ (hDA hx) _ (hDA hy) hxy).le
  rw [← Finset.sum_erase_add S (fun q => energy q D) hp] at htotal
  have hbound : ((D.card : ℝ) - 1) * w ≤ (4 * (S.card : ℝ) ^ 2) * w := by
    calc
      _ ≤ (S.card : ℝ) * L :=
        (mul_le_mul_iff_right₀ hd).mp (by linarith only [htotal, hEp, hother])
      _ = _ := by rw [hL]; ring
  have hreal : (D.card : ℝ) ≤ 1 + 4 * (S.card : ℝ) ^ 2 := by
    linarith only [(mul_le_mul_iff_left₀ hw).mp hbound]
  exact_mod_cast hreal

end Erdos126.Aux
