import Submission.Height
import Submission.Budget

/-!
# Bounding a set with smooth restricted pair sums

The ratio height makes the local budgets uniform after rescaling: if `M` is the
maximum pair height, then every primitive pair sum is at most `2*M`. For an anchor
in a diametral pair, a large contribution at a prime puts all its neighbors in one
opposite residue class. Within that class the prime contributes a *negative* score,
which must be offset by the (bounded) total scores at the other primes.
-/

namespace Erdos126

private theorem mass_self (p a : ℕ) (ha : 0 < a) : mass p a a = 0 := by
  simp [mass, primSum, ← two_mul, Nat.mul_div_cancel _ ha]

/-- The vertices whose normalized sum with the anchor has a large local contribution. -/
private noncomputable def heavy (A : Finset ℕ) (t : ℝ) (y p : ℕ) : Finset ℕ :=
  A.filter fun b => y ≠ b ∧ t ≤ mass p y b

/-- Bound one heavy neighborhood by charging its deficit at `p` to the other primes. -/
private theorem heavy_card {A S : Finset ℕ} {M y p : ℕ} {t : ℝ}
    (hA : ∀ a ∈ A, 0 < a) (hS : ∀ q ∈ S, q.Prime)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (primSum a b).primeFactors ⊆ S)
    (hM : 0 < M) (hbound : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → primSum a b ≤ M)
    (hy : y ∈ A) (hp : p ∈ S) (ht : 0 < t)
    (hscale : Real.log M ≤ 12 * ((S.card : ℝ) + 1) * t) :
    (heavy A t y p).card ≤ 1 + 12 * (S.card + 1)^2 := by
  classical
  let B := heavy A t y p
  change B.card ≤ _
  have hB {b} (hb : b ∈ B) : b ∈ A ∧ y ≠ b ∧ t ≤ mass p y b := Finset.mem_filter.mp hb
  let V (q : ℕ) : ℝ := ∑ z ∈ B.offDiag, score q z.1 z.2
  have htotal : 0 ≤ ∑ q ∈ S, V q := by
    dsimp only [V]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun z hz => ?_
    obtain ⟨hb, hc, hbc⟩ := Finset.mem_offDiag.mp hz
    exact score_sum_nonneg (hA _ (hB hb).1) (hA _ (hB hc).1) hbc hS
      (hs _ (hB hb).1 _ (hB hc).1 hbc)
  have hdeficit : V p ≤ -(B.offDiag.card : ℝ) * t := calc
    _ ≤ ∑ _z ∈ B.offDiag, -t := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hb, hc, hbc⟩ := Finset.mem_offDiag.mp hz
      obtain ⟨hbA, hyb, hbt⟩ := hB hb
      obtain ⟨hcA, hyc, hct⟩ := hB hc
      exact star_pair (hA _ hy) (hA _ hbA) (hA _ hcA) hyb hyc hbc (hS _ hp) ht hbt hct
    _ = _ := by simp
  have hrest : ∑ q ∈ S.erase p, V q ≤
      (S.card : ℝ) * ((B.card : ℝ) * (12 * ((S.card : ℝ) + 1) * t)) := calc
    _ ≤ ∑ _q ∈ S.erase p, (B.card : ℝ) * Real.log M := by
      refine Finset.sum_le_sum fun q hq => ?_
      exact score_budget (hS q (Finset.mem_of_mem_erase hq)) hM
        (fun b hb => hA b (hB hb).1) (fun b hb c hc => hbound b (hB hb).1 c (hB hc).1)
    _ ≤ ∑ _q ∈ S, (B.card : ℝ) * Real.log M := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
      exact fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hM))
    _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
  have hsplit := Finset.sum_erase_add S V hp
  have hcard : (B.offDiag.card : ℝ) = (B.card : ℝ) * ((B.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  by_contra! hbad
  have hbig : 1 + 12 * ((S.card : ℝ) + 1)^2 < (B.card : ℝ) := by exact_mod_cast hbad
  have hm : 0 < (B.card : ℝ) := by linarith [sq_nonneg ((S.card : ℝ) + 1)]
  have hlt : (S.card : ℝ) * (12 * ((S.card : ℝ) + 1)) < (B.card : ℝ) - 1 := by
    linarith only [hbig, (show (0 : ℝ) ≤ S.card from Nat.cast_nonneg _)]
  have hstrict := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt ht) hm
  rw [hcard] at hdeficit
  linarith only [hstrict, htotal, hdeficit, hrest, hsplit]

private theorem height_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < height a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [height, Nat.div_self ha]
  · exact Nat.zero_lt_one.trans (one_lt_height ha hb hab)

private theorem height_symm (a b : ℕ) : height a b = height b a := by
  unfold height
  rw [max_comm a b, Nat.gcd_comm a b]

/-- A polynomial cardinality bound independent of the heights of the integers and
of the sizes of the supporting primes. -/
private theorem positive_clique_bound {A S : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hS : ∀ q ∈ S, q.Prime)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (primSum a b).primeFactors ⊆ S) :
    A.card ≤ 1 + 2 * S.card * (1 + 12 * (S.card + 1)^2) := by
  classical
  by_cases hn : 1 < A.card
  · obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hn
    have hne : A.Nonempty := ⟨x, hx⟩
    obtain ⟨⟨u,v⟩, huv, hmax⟩ := (A ×ˢ A).exists_max_image (fun (w : ℕ × ℕ) => height w.1 w.2)
      (hne.product hne)
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    let H := height u v
    have hH : ∀ a ∈ A, ∀ b ∈ A, height a b ≤ H :=
      fun a ha b hb => hmax (a,b) (Finset.mem_product.mpr ⟨ha, hb⟩)
    have hH1 : 1 < H := (one_lt_height (hA _ hx) (hA _ hz) hxz).trans_le (hH _ hx _ hz)
    let D := Real.log H
    have hD : 0 < D := Real.log_pos (by exact_mod_cast hH1)
    let t := D / (6 * ((S.card : ℝ) + 1))
    have hden : 0 < 6 * ((S.card : ℝ) + 1) := by positivity
    have ht : 0 < t := div_pos hD hden
    have htval : t * (6 * ((S.card : ℝ) + 1)) = D := div_mul_cancel₀ D hden.ne'
    have hlog : Real.log (2 * H : ℕ) ≤ 12 * ((S.card : ℝ) + 1) * t := by
      have h2 : Real.log (2 : ℝ) ≤ D := Real.log_le_log (by norm_num) (by exact_mod_cast hH1)
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast (by omega : H ≠ 0))]
      change _ + D ≤ _
      linarith only [htval, h2]
    have hcount (y : ℕ) (hy : y ∈ A) : (S.biUnion (heavy A t y)).card ≤
        S.card * (1 + 12 * (S.card + 1)^2) := by
      apply Finset.card_biUnion_le_card_mul
      intro p hp
      apply heavy_card hA hS hs (M := 2*H) (by omega) _ hy hp ht hlog
      intro a ha b hb _
      exact (sum_le_two_height (hA _ ha) (hA _ hb)).trans (Nat.mul_le_mul_left 2 (hH _ ha _ hb))
    have hcover : A ⊆ S.biUnion (heavy A t u) ∪ S.biUnion (heavy A t v) := by
      intro b hb
      have htri := height_triangle (hA _ hu) (hA _ hb) (hA _ hv)
      rw [height_symm b v] at htri
      have hlogtri : D ≤ Real.log (height u b) + Real.log (height v b) := by
        rw [← Real.log_mul (by exact_mod_cast (height_pos (hA _ hu) (hA _ hb)).ne')
          (by exact_mod_cast (height_pos (hA _ hv) (hA _ hb)).ne')]
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < H)) (by exact_mod_cast htri)
      have hu' := log_height_le_mass (hA _ hu) (hA _ hb) hS (hs _ hu _ hb)
      have hv' := log_height_le_mass (hA _ hv) (hA _ hb) hS (hs _ hv _ hb)
      by_contra hnmem
      have small (y : ℕ) (hout : b ∉ S.biUnion (heavy A t y)) :
          ∑ p ∈ S, mass p y b ≤ (S.card : ℝ) * t := by
        calc
          _ ≤ ∑ _p ∈ S, t := by
            refine Finset.sum_le_sum fun p hp => ?_
            by_contra! hl
            have hyb : y ≠ b := fun heq => by
              rw [heq, mass_self _ _ (hA _ hb)] at hl
              exact hl.not_ge ht.le
            exact hout (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hb, hyb, hl.le⟩⟩)
          _ = _ := by simp
      have h1 := small u (fun h => hnmem (Finset.mem_union_left _ h))
      have h2 := small v (fun h => hnmem (Finset.mem_union_right _ h))
      linarith only [hlogtri, hu', hv', h1, h2, htval, ht]
    have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h1 := hcount u hu
    have h2 := hcount v hv
    rw [Nat.mul_assoc 2]
    omega
  · omega

/-- Bound the size of any natural-number set by a cubic in the prime support of its
restricted pair sums. Zero, when present, costs at most one extra vertex. -/
theorem cubic_for_set (A : Finset ℕ) :
    A.card ≤ 100 * ((∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card + 1)^3 := by
  let N := ∏ z ∈ A.offDiag, (z.1 + z.2)
  have hN : N ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    have hne := (Finset.mem_offDiag.mp hz).2.2
    omega
  let S := N.primeFactors
  let X := A.erase 0
  have hX {a : ℕ} (ha : a ∈ X) : 0 < a ∧ a ∈ A := by
    have h := Finset.mem_erase.mp ha
    exact ⟨Nat.pos_of_ne_zero h.1, h.2⟩
  have hs : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → (primSum a b).primeFactors ⊆ S := by
    intro a ha b hb hab
    apply Nat.primeFactors_mono _ hN
    refine (Nat.div_dvd_of_dvd (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))).trans ?_
    exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
      (a := (a,b)) (Finset.mem_offDiag.mpr ⟨(hX ha).2, (hX hb).2, hab⟩)
  have hc := positive_clique_bound (fun a ha => (hX ha).1)
    (fun p hp => Nat.prime_of_mem_primeFactors (p := p) hp) hs
  have hle : A.card ≤ X.card + 1 := by
    by_cases hz : 0 ∈ A
    · exact (Finset.card_erase_add_one hz).symm.le
    · simp [X, Finset.erase_eq_of_notMem hz]
  change A.card ≤ 100 * (S.card + 1)^3
  calc
    _ ≤ X.card + 1 := hle
    _ ≤ (1 + 2 * S.card * (1 + 12 * (S.card + 1)^2)) + 1 := Nat.add_le_add_right hc 1
    _ ≤ _ := by ring_nf; omega

end Erdos126
