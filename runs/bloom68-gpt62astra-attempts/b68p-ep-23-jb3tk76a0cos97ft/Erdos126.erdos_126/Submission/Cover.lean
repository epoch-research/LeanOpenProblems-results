import Submission.Metric
import Submission.Tail

/-!
# A cover by stars at two endpoints of a diameter

Every vertex has distance at least half the diameter to one endpoint. On that
edge at least one prime carries a weight of order `diameter / S.card`. The
local budget therefore bounds the size of each member of the cover.
-/

namespace E126

theorem card_le_stars (A S : Finset ℕ) (hpos : ∀ b ∈ A, 0 < b)
    (hprime : ∀ q ∈ S, Nat.Prime q)
    (hs : ∀ b ∈ A, ∀ c ∈ A, b ≠ c → (b+c).primeFactors ⊆ S) :
    A.card ≤ 2 * S.card * (8 * S.card ^ 2 + 1) + 1 := by
  classical
  by_cases hcard : 1 < A.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨⟨x,z⟩, hxz, hmax⟩ := (A ×ˢ A).exists_max_image (fun yz => ht yz.1 yz.2)
      ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩⟩
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp hxz
    let D := ht x z
    have hD (y : ℕ) (hy : y ∈ A) (w : ℕ) (hw : w ∈ A) : ht y w ≤ D :=
      hmax (y,w) (Finset.mem_product.mpr ⟨hy,hw⟩)
    have hDlog := (log_two_le_ht (hpos _ ha) (hpos _ hb) hab).trans (hD _ ha _ hb)
    have hDpos : 0 < D := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hDlog
    have hSne : S.Nonempty := by
      by_contra! he
      have hh := sum_excess_pos S (hpos _ ha) (hpos _ hb) hab (hs a ha b hb hab)
      simp [he] at hh
    have hrpos : (0:ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
    let u := D / (4 * (S.card : ℝ))
    have hu : 0 < u := div_pos hDpos (by positivity)
    have scale : D = 4 * (S.card : ℝ) * u := by
      dsimp only [u]
      field_simp
    let B (w p : ℕ) := A.filter (fun y => u ≤ wt p w y)
    let U (w : ℕ) := S.biUnion (B w)
    have hcardU (w : ℕ) (hw : w ∈ A) : (U w).card ≤ S.card * (8 * S.card ^ 2 + 1) := by
      apply Finset.card_biUnion_le_card_mul
      intro p hp
      have sub : B w p ⊆ A := Finset.filter_subset ..
      exact star_card_bound (B w p) S p w hp hprime (hpos _ hw) (fun y hy => hpos y (sub hy))
        (fun y hy v hv => hD y (sub hy) v (sub hv)) hDlog hu scale
        (fun y hy v hv => hs y (sub hy) v (sub hv)) (fun y hy => (Finset.mem_filter.mp hy).2)
    have covered (w y : ℕ) (hw : w ∈ A) (hy : y ∈ A) (hfar : D / 2 ≤ ht w y) : y ∈ U w := by
      have hwy : w ≠ y := by
        rintro rfl
        rw [ht_self (hpos w hw)] at hfar
        linarith
      have hh := starLarge S (hpos _ hw) (hpos _ hy) hwy (hs w hw y hy hwy)
      have hex : ∃ p ∈ S, u ≤ wt p w y := by
        by_contra! hn
        have hlt := Finset.sum_lt_sum_of_nonempty hSne hn
        simp only [Finset.sum_const, nsmul_eq_mul] at hlt
        linarith only [hlt, hh, hfar, scale]
      obtain ⟨p, hp, hyw⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hy,hyw⟩⟩
    have hcov : A ⊆ U x ∪ U z := by
      intro y hy
      have htri : D ≤ ht x y + ht z y := ht_triangle (hpos _ hx) (hpos _ hz) (hpos _ hy)
      rcases le_total (D / 2) (ht x y) with h | h
      · exact Finset.mem_union_left _ (covered x y hx hy h)
      · exact Finset.mem_union_right _ (covered z y hz hy (by linarith))
    have hbound := (Finset.card_le_card hcov).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (hcardU x hx) (hcardU z hz)))
    calc
      A.card ≤ _ := hbound
      _ ≤ 2 * S.card * (8 * S.card ^ 2 + 1) + 1 := by ring_nf; omega
  · omega

/-- Prime support of all off-diagonal pair sums (including both orders). -/
def support (A : Finset ℕ) := (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors

theorem card_le_cubic (A : Finset ℕ) : A.card ≤ 20 * ((support A).card + 1) ^ 3 := by
  classical
  let S := support A
  have hpos : 0 < ∏ ab ∈ A.offDiag, (ab.1 + ab.2) := by
    apply Finset.prod_pos
    intro ab hab
    have hn := (Finset.mem_offDiag.mp hab).2.2
    omega
  have hsub {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : (a+b).primeFactors ⊆ S := by
    apply Nat.primeFactors_mono _ hpos.ne'
    exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
      (Finset.mem_offDiag.mpr (show a ∈ A ∧ b ∈ A ∧ a ≠ b from ⟨ha,hb,hab⟩) : (a,b) ∈ A.offDiag)
  have H := card_le_stars (A.erase 0) S
    (fun b hb => Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1)
    (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ hb _ hc hbc => hsub (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hc) hbc)
  change A.card ≤ 20 * (S.card + 1) ^ 3
  have h := Finset.pred_card_le_card_erase (a := 0) (s := A)
  calc
    A.card ≤ 2 * S.card * (8 * S.card ^ 2 + 1) + 2 := by omega
    _ ≤ _ := by ring_nf; omega

end E126
