import FormalConjecturesUtil
import Submission.GramPositivity

/-!
# Polynomial Cardinality Bound on Normalized Narrow-Interval Sets

Proves `B.card ≤ 5000 * S.card ^ 4` for any finite set `B ⊆ ℕ_{≥1}` with `gcd_S(B) = 1`,
pairwise sums in `U_S`, and `log x ∈ [L, (1 + 1/(32|S|)) L]`, by combining:
1. the `(3/2)`-adic Gram positivity bound for small `W₀ = L + log 2 < 64 |S| log 2`;
2. the Case A / Case B base-point dichotomy, prime elimination, and Gram positivity on
   `S \ {p₁}` for `W₀ ≥ 64 |S| log 2`.
-/

namespace Erdos126

lemma offDiag_card_cast (B : Finset ℕ) :
    (B.offDiag.card : ℝ) = (B.card : ℝ) * ((B.card : ℝ) - 1) := by
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self B.card), Nat.cast_mul]
  ring

lemma s4_bound_aux {s : ℕ} (hs : 1 ≤ s) : 8 * s ^ 4 + 2 * s + 1 ≤ 5000 * s ^ 4 := by
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hs4 : s ^ 2 ≤ s ^ 4 := by nlinarith
  omega

/- Part 1: Small-scale `(3/2)`-adic Gram positivity bound -/

lemma three_halves_piece_bound {S B' : Finset ℕ} (hS : IsPrimeSet S) (hs : 1 ≤ S.card)
    (hpos : ∀ x ∈ B', 0 < x)
    (hsum : ∀ x ∈ B', ∀ y ∈ B', x ≠ y → IsSUnit S (x + y))
    (htop : ∀ x ∈ B', x < 2 ^ (64 * S.card + 2))
    {r : ℕ} (hr : ∀ x ∈ B', 2 * 3 ^ r ≤ 2 ^ (r + 1) * x ∧ 2 ^ (r + 1) * x < 3 ^ (r + 1)) :
    B'.card ≤ 32 * S.card ^ 2 + 2 * S.card + 1 := by
  set s := S.card
  by_cases hcard : B'.card ≤ 1
  · omega
  set M : ℕ := 2 ^ (64 * s + 3)
  have hM_pos : 0 < M := pow_pos (by decide) _
  have hsum_le : ∀ x ∈ B', ∀ y ∈ B', x ≠ y → x + y ≤ M := by
    intro x hx y hy _
    have hx_lt := htop x hx
    have hy_lt := htop y hy
    have hM_eq : M = 2 ^ (64 * s + 2) + 2 ^ (64 * s + 2) := by
      simp [M, pow_succ]
      omega
    omega
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpair : ∀ p ∈ B'.offDiag,
      uS S (distNat p.1 p.2) - uS S (p.1 + p.2) ≤ -(2 * Real.log (2 : ℝ)) := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨hx, hy, hne⟩
    have h4 : 4 * distNat p.1 p.2 < p.1 + p.2 := by
      have hrx := hr p.1 hx
      have hry := hr p.2 hy
      apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (r + 1))
      have h3 : 3 ^ (r + 1) = 3 * 3 ^ r := by ring
      unfold distNat
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]
        have hsub : 2 ^ (r + 1) * (4 * (p.2 - p.1)) =
            4 * (2 ^ (r + 1) * p.2 - 2 ^ (r + 1) * p.1) := by
          rw [← mul_assoc, mul_comm (2 ^ (r + 1)) 4, mul_assoc, Nat.mul_sub_left_distrib]
        have hadd : 2 ^ (r + 1) * (p.1 + p.2) = 2 ^ (r + 1) * p.1 + 2 ^ (r + 1) * p.2 :=
          Nat.mul_add _ _ _
        omega
      · rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt)]
        have hsub : 2 ^ (r + 1) * (4 * (p.1 - p.2)) =
            4 * (2 ^ (r + 1) * p.1 - 2 ^ (r + 1) * p.2) := by
          rw [← mul_assoc, mul_comm (2 ^ (r + 1)) 4, mul_assoc, Nat.mul_sub_left_distrib]
        have hadd : 2 ^ (r + 1) * (p.1 + p.2) = 2 ^ (r + 1) * p.1 + 2 ^ (r + 1) * p.2 :=
          Nat.mul_add _ _ _
        omega
    have hd_pos : 0 < distNat p.1 p.2 := distNat_pos_of_ne hne
    have hu_diff : uS S (distNat p.1 p.2) ≤ Real.log (distNat p.1 p.2 : ℝ) :=
      uS_le_log hS hd_pos
    have hu_sum : uS S (p.1 + p.2) = Real.log ((p.1 + p.2 : ℕ) : ℝ) :=
      uS_eq_log hS (hsum p.1 hx p.2 hy hne)
    have hlog4 : Real.log ((4 * distNat p.1 p.2 : ℕ) : ℝ) < Real.log ((p.1 + p.2 : ℕ) : ℝ) := by
      apply Real.log_lt_log
      · exact_mod_cast Nat.mul_pos (by decide) hd_pos
      · exact_mod_cast h4
    have hlog4_split : Real.log ((4 * distNat p.1 p.2 : ℕ) : ℝ) =
        2 * Real.log (2 : ℝ) + Real.log (distNat p.1 p.2 : ℝ) := by
      have h4eq : ((4 * distNat p.1 p.2 : ℕ) : ℝ) = ((2 : ℝ) ^ 2) * (distNat p.1 p.2 : ℝ) := by
        push_cast
        ring
      rw [h4eq, Real.log_mul (by positivity) (by exact_mod_cast hd_pos.ne'), Real.log_pow]
      ring
    linarith
  have hgram := gram_positivity_bound hS hpos hM_pos hsum_le
  have hoff_sum : (∑ p ∈ B'.offDiag, (uS S (distNat p.1 p.2) - uS S (p.1 + p.2))) ≤
      -(B'.card : ℝ) * ((B'.card : ℝ) - 1) * (2 * Real.log (2 : ℝ)) := by
    calc
      (∑ p ∈ B'.offDiag, (uS S (distNat p.1 p.2) - uS S (p.1 + p.2)))
        ≤ ∑ _p ∈ B'.offDiag, -(2 * Real.log (2 : ℝ)) := Finset.sum_le_sum hpair
      _ = (B'.offDiag.card : ℝ) * (-(2 * Real.log (2 : ℝ))) := by simp
      _ = -(B'.card : ℝ) * ((B'.card : ℝ) - 1) * (2 * Real.log (2 : ℝ)) := by
          rw [offDiag_card_cast B']
          ring
  have hlogM : Real.log (M : ℝ) = (64 * (s : ℝ) + 3) * Real.log (2 : ℝ) := by
    have hMcast : (M : ℝ) = (2 : ℝ) ^ (64 * s + 3) := by simp [M]
    rw [hMcast, Real.log_pow]
    push_cast
    ring
  rw [hlogM] at hgram
  have hB'_pos : 0 < (B'.card : ℝ) := by exact_mod_cast (by omega : 0 < B'.card)
  have hcomb : 0 ≤ (B'.card : ℝ) * Real.log (2 : ℝ) *
      ((s : ℝ) * (64 * (s : ℝ) + 3) - 2 * ((B'.card : ℝ) - 1)) := by
    have hgram' : 0 ≤ (B'.card : ℝ) * (s : ℝ) * ((64 * (s : ℝ) + 3) * Real.log (2 : ℝ)) -
        (B'.card : ℝ) * ((B'.card : ℝ) - 1) * (2 * Real.log (2 : ℝ)) := by
      dsimp [s]
      linarith
    nlinarith
  have hb_pos : 0 < (B'.card : ℝ) * Real.log (2 : ℝ) := by positivity
  have hlin : 2 * ((B'.card : ℝ) - 1) ≤ (s : ℝ) * (64 * (s : ℝ) + 3) := by
    nlinarith
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hcard_real : (B'.card : ℝ) ≤ 32 * (s : ℝ) ^ 2 + 2 * (s : ℝ) + 1 := by
    nlinarith
  exact_mod_cast hcard_real

lemma exists_three_halves_bucket {s x : ℕ} (hx_pos : 0 < x) (hx_lt : x < 2 ^ (64 * s + 2)) :
    ∃ r ∈ Finset.range (128 * s + 4),
      2 * 3 ^ r ≤ 2 ^ (r + 1) * x ∧ 2 ^ (r + 1) * x < 3 ^ (r + 1) := by
  classical
  have hbound : 2 ^ (128 * s + 3 + 1) * x < 3 ^ (128 * s + 3 + 1) := by
    have hr1 : 128 * s + 3 + 1 = 2 * (64 * s + 2) := by omega
    rw [hr1]
    have h8 : 2 ^ (2 * (64 * s + 2)) * x < 2 ^ (2 * (64 * s + 2)) * 2 ^ (64 * s + 2) :=
      Nat.mul_lt_mul_of_pos_left hx_lt (pow_pos (by decide) _)
    have h8_eq : 2 ^ (2 * (64 * s + 2)) * 2 ^ (64 * s + 2) = 8 ^ (64 * s + 2) := by
      have : 2 ^ (2 * (64 * s + 2)) * 2 ^ (64 * s + 2) = (2 ^ 3) ^ (64 * s + 2) := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      simpa using this
    have h9_eq : 3 ^ (2 * (64 * s + 2)) = 9 ^ (64 * s + 2) := by
      have : 3 ^ (2 * (64 * s + 2)) = (3 ^ 2) ^ (64 * s + 2) := by rw [← pow_mul]
      simpa using this
    have h89 : 8 ^ (64 * s + 2) < 9 ^ (64 * s + 2) :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hex : ∃ r : ℕ, 2 ^ (r + 1) * x < 3 ^ (r + 1) := ⟨128 * s + 3, hbound⟩
  set r := Nat.find hex
  have hr_spec : 2 ^ (r + 1) * x < 3 ^ (r + 1) := Nat.find_spec hex
  have hr_le : r ≤ 128 * s + 3 := Nat.find_min' hex hbound
  refine ⟨r, Finset.mem_range.mpr (by omega), ?_, hr_spec⟩
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · rw [hr0]
    omega
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hprev : ¬ (2 ^ (r' + 1) * x < 3 ^ (r' + 1)) :=
      Nat.find_min hex (by omega)
    have hle : 3 ^ (r' + 1) ≤ 2 ^ (r' + 1) * x := Nat.le_of_not_lt hprev
    rw [hr']
    change 2 * 3 ^ (r' + 1) ≤ 2 ^ (r' + 1 + 1) * x
    have hpow2 : 2 ^ (r' + 1 + 1) * x = 2 * (2 ^ (r' + 1) * x) := by ring
    omega

lemma normalized_small_scale_bound {S B : Finset ℕ} (hS : IsPrimeSet S) (hs : 1 ≤ S.card)
    (hpos : ∀ x ∈ B, 0 < x)
    (hsum : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → IsSUnit S (x + y))
    {L : ℝ} (hL_small : L + Real.log (2 : ℝ) < 64 * (S.card : ℝ) * Real.log (2 : ℝ))
    (hlog : ∀ x ∈ B, Real.log (x : ℝ) ≤ (1 + 1 / (32 * (S.card : ℝ))) * L) :
    B.card ≤ 5000 * S.card ^ 4 := by
  classical
  set s := S.card
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have htop : ∀ x ∈ B, x < 2 ^ (64 * s + 2) := by
    intro x hx
    have hx_log : Real.log (x : ℝ) < Real.log ((2 ^ (64 * s + 2) : ℕ) : ℝ) := by
      have h1 := hlog x hx
      have h2 : (1 + 1 / (32 * (s : ℝ))) * L < (64 * (s : ℝ) + 2) * Real.log (2 : ℝ) := by
        have hpos_fac : 0 < 1 + 1 / (32 * (s : ℝ)) := by positivity
        have hL_lt : L < 64 * (s : ℝ) * Real.log (2 : ℝ) := by linarith
        have hmul : (1 + 1 / (32 * (s : ℝ))) * L <
            (1 + 1 / (32 * (s : ℝ))) * (64 * (s : ℝ) * Real.log (2 : ℝ)) :=
          mul_lt_mul_of_pos_left hL_lt hpos_fac
        have heq : (1 + 1 / (32 * (s : ℝ))) * (64 * (s : ℝ) * Real.log (2 : ℝ)) =
            (64 * (s : ℝ) + 2) * Real.log (2 : ℝ) := by
          field_simp
          ring
        linarith
      have hpow_log : Real.log ((2 ^ (64 * s + 2) : ℕ) : ℝ) =
          (64 * (s : ℝ) + 2) * Real.log (2 : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
        push_cast
        ring
      linarith
    by_contra hge
    have hle : 2 ^ (64 * s + 2) ≤ x := Nat.le_of_not_lt hge
    have hlog_ge : Real.log ((2 ^ (64 * s + 2) : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast pow_pos (by decide : 0 < 2) (64 * s + 2)
      · exact_mod_cast hle
    linarith
  let piece : ℕ → Finset ℕ := fun r =>
    B.filter (fun x => 2 * 3 ^ r ≤ 2 ^ (r + 1) * x ∧ 2 ^ (r + 1) * x < 3 ^ (r + 1))
  have hcover : B ⊆ (Finset.range (128 * s + 4)).biUnion piece := by
    intro x hx
    obtain ⟨r, hr_mem, hr_bounds⟩ := exists_three_halves_bucket (hpos x hx) (htop x hx)
    exact Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_filter.mpr ⟨hx, hr_bounds⟩⟩
  have hcard_cover : B.card ≤ (128 * s + 4) * (32 * s ^ 2 + 2 * s + 1) := by
    calc
      B.card ≤ ((Finset.range (128 * s + 4)).biUnion piece).card := Finset.card_le_card hcover
      _ ≤ ∑ r ∈ Finset.range (128 * s + 4), (piece r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range (128 * s + 4), (32 * s ^ 2 + 2 * s + 1) := by
          apply Finset.sum_le_sum
          intro r _
          apply three_halves_piece_bound hS hs
          · intro x hx; exact hpos x (Finset.mem_of_mem_filter x hx)
          · intro x hx y hy hne
            exact hsum x (Finset.mem_of_mem_filter x hx) y (Finset.mem_of_mem_filter y hy) hne
          · intro x hx; exact htop x (Finset.mem_of_mem_filter x hx)
          · intro x hx; exact (Finset.mem_filter.mp hx).2
      _ = (128 * s + 4) * (32 * s ^ 2 + 2 * s + 1) := by simp
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hs3 : s ^ 2 ≤ s ^ 3 := by nlinarith
  have hs4 : s ^ 3 ≤ s ^ 4 := by nlinarith
  nlinarith

/- Part 2: Large-scale base-point dichotomy, prime elimination, and Gram positivity on `S \ {p₁}` -/

lemma padicValNat_two_mul_log_le_log_two {p x : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ x) :
    ((padicValNat p (2 * x) : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (2 : ℝ) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    exact hndvd (dvd_zero p)
  rw [padicValNat.mul (by decide) hx0, padicValNat.eq_zero_of_not_dvd hndvd, add_zero]
  have hpSet : IsPrimeSet ({p} : Finset ℕ) := by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact hp
  simpa [uS] using uS_le_log hpSet (by decide : 0 < 2)

lemma sum_two_mul_val_le {S : Finset ℕ} (hS : IsPrimeSet S) {x : ℕ} (hx : 0 < x)
    {L η : ℝ} (hη : 0 ≤ η) (hlog : Real.log (x : ℝ) ≤ (1 + η) * L) :
    (∑ p ∈ S, (padicValNat p (2 * x) : ℝ) * Real.log (p : ℝ)) ≤
      (1 + η) * (L + Real.log (2 : ℝ)) := by
  have hu : uS S (2 * x) ≤ Real.log ((2 * x : ℕ) : ℝ) :=
    uS_le_log hS (Nat.mul_pos (by decide) hx)
  have hlog2x : Real.log ((2 * x : ℕ) : ℝ) = Real.log (2 : ℝ) + Real.log (x : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact Real.log_mul (by norm_num) (by exact_mod_cast hx.ne')
  have hlog2_pos : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  unfold uS at hu
  nlinarith

lemma exists_good_basepoint {S B : Finset ℕ} (hS : IsPrimeSet S) (hS_ne : S.Nonempty)
    (hB2 : 2 ≤ B.card) (hpos : ∀ x ∈ B, 0 < x)
    (hcop : ∀ p ∈ S, ∃ w ∈ B, ¬ p ∣ w)
    {L : ℝ} (hW_large : 64 * (S.card : ℝ) * Real.log (2 : ℝ) ≤ L + Real.log (2 : ℝ))
    (hlog : ∀ x ∈ B, Real.log (x : ℝ) ≤ (1 + 1 / (32 * (S.card : ℝ))) * L) :
    ∃ z₀ ∈ B, ∃ Y ⊆ B.erase z₀,
      B.card - 1 ≤ 2 * Y.card ∧
      ∀ y ∈ Y, (∑ p ∈ S, min ((padicValNat p (2 * z₀) : ℝ) * Real.log (p : ℝ))
        ((padicValNat p (2 * y) : ℝ) * Real.log (p : ℝ))) ≤
        (1 - 1 / (4 * (S.card : ℝ))) * (L + Real.log (2 : ℝ)) := by
  classical
  set s := S.card
  have hs : 1 ≤ s := Finset.card_pos.mpr hS_ne
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  set W₀ : ℝ := L + Real.log (2 : ℝ)
  set η : ℝ := 1 / (32 * (s : ℝ))
  have hη_nonneg : 0 ≤ η := by positivity
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hW_pos : 0 < W₀ := by
    have : 0 < 64 * (s : ℝ) * Real.log (2 : ℝ) := by positivity
    linarith
  let α : ℕ → ℕ → ℝ := fun p x => (padicValNat p (2 * x) : ℝ) * Real.log (p : ℝ)
  have hα_sum_le : ∀ x ∈ B, (∑ p ∈ S, α p x) ≤ (1 + η) * W₀ := by
    intro x hx
    exact sum_two_mul_val_le hS (hpos x hx) hη_nonneg (hlog x hx)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  set B₀ := B.erase x₀
  have hB₀_card : B₀.card = B.card - 1 := Finset.card_erase_of_mem hx₀
  set Y_low := B₀.filter (fun y =>
    (∑ p ∈ S, min (α p x₀) (α p y)) ≤ (1 - 1 / (4 * (s : ℝ))) * W₀)
  set Y_high := B₀.filter (fun y =>
    ¬ ((∑ p ∈ S, min (α p x₀) (α p y)) ≤ (1 - 1 / (4 * (s : ℝ))) * W₀))
  have hpart : Y_low.card + Y_high.card = B.card - 1 := by
    rw [← hB₀_card]
    exact Finset.card_filter_add_card_filter_not _
  by_cases hcaseA : B.card - 1 ≤ 2 * Y_low.card
  · refine ⟨x₀, hx₀, Y_low, Finset.filter_subset _ B₀, hcaseA, ?_⟩
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  · have hcaseB : B.card - 1 ≤ 2 * Y_high.card := by omega
    have hY_ne : Y_high.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y_ref, hy_ref⟩ := hY_ne
    have hy_ref_gt : (1 - 1 / (4 * (s : ℝ))) * W₀ < ∑ p ∈ S, min (α p x₀) (α p y_ref) :=
      lt_of_not_ge (Finset.mem_filter.mp hy_ref).2
    have hx₀_sum_gt : (1 - 1 / (4 * (s : ℝ))) * W₀ < ∑ p ∈ S, α p x₀ := by
      have hle : (∑ p ∈ S, min (α p x₀) (α p y_ref)) ≤ ∑ p ∈ S, α p x₀ :=
        Finset.sum_le_sum (fun p _ => min_le_left _ _)
      linarith
    obtain ⟨p_star, hp_star, hp_max⟩ := Finset.exists_max_image S (fun p => α p x₀) hS_ne
    have hp_star_lb : (3 / (4 * (s : ℝ))) * W₀ < α p_star x₀ := by
      have hsum_le_max : (∑ p ∈ S, α p x₀) ≤ (s : ℝ) * α p_star x₀ := by
        calc
          (∑ p ∈ S, α p x₀) ≤ ∑ _p ∈ S, α p_star x₀ := Finset.sum_le_sum hp_max
          _ = (s : ℝ) * α p_star x₀ := by simp [s]
      have h34 : (3 / 4 : ℝ) * W₀ ≤ (1 - 1 / (4 * (s : ℝ))) * W₀ := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hdiv : 1 / (4 * (s : ℝ)) ≤ (1 / 4 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        nlinarith
      have hmul_lt : (3 / 4 : ℝ) * W₀ < (s : ℝ) * α p_star x₀ := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    obtain ⟨z₀, hz₀, hz₀_ndvd⟩ := hcop p_star hp_star
    have hz₀_ub : α p_star z₀ ≤ (1 / (64 * (s : ℝ))) * W₀ := by
      have h1 : α p_star z₀ ≤ Real.log (2 : ℝ) :=
        padicValNat_two_mul_log_le_log_two (hS p_star hp_star) hz₀_ndvd
      have h2 : Real.log (2 : ℝ) ≤ (1 / (64 * (s : ℝ))) * W₀ := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hy_alpha_lb : ∀ y ∈ Y_high, (15 / (32 * (s : ℝ))) * W₀ < α p_star y := by
      intro y hy
      have hy_gt : (1 - 1 / (4 * (s : ℝ))) * W₀ < ∑ p ∈ S, min (α p x₀) (α p y) :=
        lt_of_not_ge (Finset.mem_filter.mp hy).2
      have hdiff_le : α p_star x₀ - min (α p_star x₀) (α p_star y) ≤
          ∑ p ∈ S, (α p x₀ - min (α p x₀) (α p y)) := by
        apply Finset.single_le_sum (fun p _ => sub_nonneg.mpr (min_le_left _ _)) hp_star
      rw [Finset.sum_sub_distrib] at hdiff_le
      have hx₀_ub : (∑ p ∈ S, α p x₀) ≤ (1 + η) * W₀ := hα_sum_le x₀ hx₀
      have hmin_le : α p_star x₀ - α p_star y ≤ α p_star x₀ - min (α p_star x₀) (α p_star y) := by
        linarith [min_le_right (α p_star x₀) (α p_star y)]
      have hdiff_ub : α p_star x₀ - α p_star y < (η + 1 / (4 * (s : ℝ))) * W₀ := by
        nlinarith
      have hcomb : (3 / (4 * (s : ℝ)) - (1 / (32 * (s : ℝ)) + 1 / (4 * (s : ℝ)))) * W₀ <
          α p_star y := by
        dsimp [η] at hdiff_ub
        linarith
      have hfrac : (3 / (4 * (s : ℝ)) - (1 / (32 * (s : ℝ)) + 1 / (4 * (s : ℝ)))) =
          15 / (32 * (s : ℝ)) := by
        field_simp
        ring
      rwa [hfrac] at hcomb
    have hY_sub : Y_high ⊆ B.erase z₀ := by
      intro y hy
      have hy_B : y ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_filter y hy)
      have hy_lb := hy_alpha_lb y hy
      have hne : y ≠ z₀ := by
        intro heq
        rw [heq] at hy_lb
        have hlt_frac : (1 / (64 * (s : ℝ))) * W₀ < (15 / (32 * (s : ℝ))) * W₀ := by
          apply mul_lt_mul_of_pos_right _ hW_pos
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      exact Finset.mem_erase.mpr ⟨hne, hy_B⟩
    refine ⟨z₀, hz₀, Y_high, hY_sub, hcaseB, ?_⟩
    intro y hy
    have hy_B : y ∈ B := Finset.mem_of_mem_erase (hY_sub hy)
    have hy_lb := hy_alpha_lb y hy
    have hy_sum_ub : (∑ p ∈ S, α p y) ≤ (1 + η) * W₀ := hα_sum_le y hy_B
    have hsplit_min : (∑ p ∈ S, min (α p z₀) (α p y)) ≤
        α p_star z₀ + ((∑ p ∈ S, α p y) - α p_star y) := by
      rw [← Finset.add_sum_erase S (fun p => min (α p z₀) (α p y)) hp_star]
      have h1 : min (α p_star z₀) (α p_star y) ≤ α p_star z₀ := min_le_left _ _
      have h2 : (∑ p ∈ S.erase p_star, min (α p z₀) (α p y)) ≤
          ∑ p ∈ S.erase p_star, α p y :=
        Finset.sum_le_sum (fun p _ => min_le_right _ _)
      have h3 : (∑ p ∈ S.erase p_star, α p y) = (∑ p ∈ S, α p y) - α p_star y := by
        rw [← Finset.add_sum_erase S (fun p => α p y) hp_star]
        ring
      linarith
    have htotal : α p_star z₀ + ((∑ p ∈ S, α p y) - α p_star y) ≤
        (1 - 1 / (4 * (s : ℝ))) * W₀ := by
      have hstep : α p_star z₀ + ((∑ p ∈ S, α p y) - α p_star y) ≤
          (1 / (64 * (s : ℝ)) + (1 + 1 / (32 * (s : ℝ))) - 15 / (32 * (s : ℝ))) * W₀ := by
        dsimp [η] at hy_sum_ub
        nlinarith
      have hfrac_le : (1 / (64 * (s : ℝ)) + (1 + 1 / (32 * (s : ℝ))) - 15 / (32 * (s : ℝ))) ≤
          1 - 1 / (4 * (s : ℝ)) := by
        have hdiff_eq : (1 - 1 / (4 * (s : ℝ))) -
            (1 / (64 * (s : ℝ)) + (1 + 1 / (32 * (s : ℝ))) - 15 / (32 * (s : ℝ))) =
            11 / (64 * (s : ℝ)) := by
          field_simp
          ring
        have hpos11 : 0 ≤ 11 / (64 * (s : ℝ)) := by positivity
        linarith
      nlinarith
    linarith

/-- Extracts the prime `p₁ ∈ S` and subset `A₁ ⊆ B` on which `p₁` has fixed `2`-valuation `d₁`
and `p₁ ^ e₁ ∣ (z₀ + y)` with `(e₁ - d₁) log p₁ ≥ W₀ / (4 s²)`. -/
lemma exists_prime_eliminated_subset {S B : Finset ℕ} (hS : IsPrimeSet S) (hS_ne : S.Nonempty)
    (hpos : ∀ x ∈ B, 0 < x)
    (hsum : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → IsSUnit S (x + y))
    {L : ℝ} (hW_pos : 0 < L + Real.log (2 : ℝ))
    (hlog_lb : ∀ x ∈ B, L ≤ Real.log (x : ℝ))
    {z₀ : ℕ} (hz₀ : z₀ ∈ B) {Y : Finset ℕ} (hY_sub : Y ⊆ B.erase z₀)
    (hY_min : ∀ y ∈ Y, (∑ p ∈ S, min ((padicValNat p (2 * z₀) : ℝ) * Real.log (p : ℝ))
      ((padicValNat p (2 * y) : ℝ) * Real.log (p : ℝ))) ≤
      (1 - 1 / (4 * (S.card : ℝ))) * (L + Real.log (2 : ℝ))) :
    ∃ p₁ ∈ S, ∃ A₁ ⊆ B,
      Y.card ≤ S.card * A₁.card ∧
      (∀ q ∈ A₁.offDiag,
        uS (S.erase p₁) (distNat q.1 q.2) - uS (S.erase p₁) (q.1 + q.2) ≤
          -((L + Real.log (2 : ℝ)) / (4 * (S.card : ℝ) ^ 2))) := by
  classical
  set s := S.card
  have hs : 1 ≤ s := Finset.card_pos.mpr hS_ne
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  set W₀ : ℝ := L + Real.log (2 : ℝ)
  let d : ℕ → ℕ → ℕ := fun p x => padicValNat p (2 * x)
  let paired : ℕ → ℕ → ℝ := fun p y =>
    max 0 (((padicValNat p (z₀ + y) : ℝ) - ((min (d p z₀) (d p y) : ℕ) : ℝ)) * Real.log (p : ℝ))
  have hY_pigeon : ∀ y ∈ Y, ∃ p ∈ S, W₀ / (4 * (s : ℝ) ^ 2) ≤ paired p y := by
    intro y hy
    rcases Finset.mem_erase.mp (hY_sub hy) with ⟨hy_ne, hy_B⟩
    have hu_gt : W₀ < uS S (z₀ + y) := by
      rw [uS_eq_log hS (hsum z₀ hz₀ y hy_B hy_ne.symm)]
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · have h2y : 2 * y < z₀ + y := by omega
        have hlog_lt : Real.log ((2 * y : ℕ) : ℝ) < Real.log ((z₀ + y : ℕ) : ℝ) :=
          Real.log_lt_log (by exact_mod_cast Nat.mul_pos (by decide) (hpos y hy_B))
            (by exact_mod_cast h2y)
        have hlog2y : Real.log ((2 * y : ℕ) : ℝ) = Real.log (2 : ℝ) + Real.log (y : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          exact Real.log_mul (by norm_num) (by exact_mod_cast (hpos y hy_B).ne')
        have hyL : L ≤ Real.log (y : ℝ) := hlog_lb y hy_B
        linarith
      · have h2z : 2 * z₀ < z₀ + y := by omega
        have hlog_lt : Real.log ((2 * z₀ : ℕ) : ℝ) < Real.log ((z₀ + y : ℕ) : ℝ) :=
          Real.log_lt_log (by exact_mod_cast Nat.mul_pos (by decide) (hpos z₀ hz₀))
            (by exact_mod_cast h2z)
        have hlog2z : Real.log ((2 * z₀ : ℕ) : ℝ) = Real.log (2 : ℝ) + Real.log (z₀ : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          exact Real.log_mul (by norm_num) (by exact_mod_cast (hpos z₀ hz₀).ne')
        have hzL : L ≤ Real.log (z₀ : ℝ) := hlog_lb z₀ hz₀
        linarith
    have hsum_paired : W₀ / (4 * (s : ℝ)) ≤ ∑ p ∈ S, paired p y := by
      have hterm : ∀ p ∈ S,
          (padicValNat p (z₀ + y) : ℝ) * Real.log (p : ℝ) ≤
            min ((d p z₀ : ℝ) * Real.log (p : ℝ)) ((d p y : ℝ) * Real.log (p : ℝ)) +
            paired p y := by
        intro p _
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have hmin_eq : min ((d p z₀ : ℝ) * Real.log (p : ℝ)) ((d p y : ℝ) * Real.log (p : ℝ)) =
            ((min (d p z₀) (d p y) : ℕ) : ℝ) * Real.log (p : ℝ) := by
          rw [← min_mul_of_nonneg _ _ hlogp]
          norm_cast
        rw [hmin_eq]
        dsimp [paired]
        have hle_max : ((padicValNat p (z₀ + y) : ℝ) - ((min (d p z₀) (d p y) : ℕ) : ℝ)) *
            Real.log (p : ℝ) ≤ max 0
              (((padicValNat p (z₀ + y) : ℝ) - ((min (d p z₀) (d p y) : ℕ) : ℝ)) *
                Real.log (p : ℝ)) :=
          le_max_right _ _
        linarith
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib] at hsum_le
      have hmin_ub := hY_min y hy
      unfold uS at hu_gt
      have hrew : (1 - 1 / (4 * (s : ℝ))) * W₀ + W₀ / (4 * (s : ℝ)) = W₀ := by ring
      linarith
    by_contra hall
    have hall' : ∀ p ∈ S, paired p y < W₀ / (4 * (s : ℝ) ^ 2) := by
      intro p hp
      exact lt_of_not_ge (fun hge => hall ⟨p, hp, hge⟩)
    have hsum_lt : (∑ p ∈ S, paired p y) < ∑ _p ∈ S, (W₀ / (4 * (s : ℝ) ^ 2)) :=
      Finset.sum_lt_sum_of_nonempty hS_ne hall'
    have hrhs : (∑ _p ∈ S, (W₀ / (4 * (s : ℝ) ^ 2))) = W₀ / (4 * (s : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (s : ℝ) * (W₀ / (4 * (s : ℝ) ^ 2)) = W₀ / (4 * (s : ℝ))
      field_simp
    linarith
  let fiber : ℕ → Finset ℕ := fun p => Y.filter (fun y => W₀ / (4 * (s : ℝ) ^ 2) ≤ paired p y)
  have hY_cover : Y ⊆ S.biUnion fiber := by
    intro y hy
    obtain ⟨p, hp, hpy⟩ := hY_pigeon y hy
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hy, hpy⟩⟩
  obtain ⟨p₁, hp₁, hp₁_max⟩ := Finset.exists_max_image S (fun p => (fiber p).card) hS_ne
  set A₁ := fiber p₁
  have hA₁_sub_B : A₁ ⊆ B := by
    intro y hy
    exact Finset.mem_of_mem_erase (hY_sub (Finset.mem_of_mem_filter y hy))
  have hY_le_A₁ : Y.card ≤ s * A₁.card := by
    calc
      Y.card ≤ (S.biUnion fiber).card := Finset.card_le_card hY_cover
      _ ≤ ∑ p ∈ S, (fiber p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S, A₁.card := Finset.sum_le_sum hp₁_max
      _ = s * A₁.card := by simp [s]
  refine ⟨p₁, hp₁, A₁, hA₁_sub_B, hY_le_A₁, ?_⟩
  have hp₁Prime : Nat.Prime p₁ := hS p₁ hp₁
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast hp₁Prime.one_lt)
  set d₁ : ℕ := d p₁ z₀
  set t₁ : ℕ := ⌈W₀ / (4 * (s : ℝ) ^ 2 * Real.log (p₁ : ℝ))⌉₊
  set e₁ : ℕ := d₁ + t₁
  have ht₁_pos : 0 < t₁ := Nat.ceil_pos.mpr (by positivity)
  have hd₁_lt_e₁ : d₁ < e₁ := by omega
  have hA₁_prop : ∀ y ∈ A₁, d p₁ y = d₁ ∧ p₁ ^ e₁ ∣ (z₀ + y) := by
    intro y hy
    have hy_B : y ∈ B := hA₁_sub_B hy
    have hge : W₀ / (4 * (s : ℝ) ^ 2) ≤ paired p₁ y := (Finset.mem_filter.mp hy).2
    have hlb_pos : 0 < W₀ / (4 * (s : ℝ) ^ 2) := by positivity
    have hraw_ge : W₀ / (4 * (s : ℝ) ^ 2) ≤
        ((padicValNat p₁ (z₀ + y) : ℝ) - ((min (d p₁ z₀) (d p₁ y) : ℕ) : ℝ)) *
          Real.log (p₁ : ℝ) := by
      dsimp [paired] at hge
      rcases max_choice 0 (((padicValNat p₁ (z₀ + y) : ℝ) - ((min (d p₁ z₀) (d p₁ y) : ℕ) : ℝ)) *
          Real.log (p₁ : ℝ)) with h0 | hval
      · rw [h0] at hge; linarith
      · rwa [hval] at hge
    have hdiff_pos : 0 < (padicValNat p₁ (z₀ + y) : ℝ) - ((min (d p₁ z₀) (d p₁ y) : ℕ) : ℝ) := by
      nlinarith
    have hmin_lt : min (d p₁ z₀) (d p₁ y) < padicValNat p₁ (z₀ + y) := by
      have : ((min (d p₁ z₀) (d p₁ y) : ℕ) : ℝ) < (padicValNat p₁ (z₀ + y) : ℝ) := by linarith
      exact_mod_cast this
    have hd_eq : d p₁ y = d₁ :=
      padicValNat_two_mul_eq_of_lt_sum hp₁Prime (hpos z₀ hz₀).ne' (hpos y hy_B).ne' hmin_lt
    refine ⟨hd_eq, ?_⟩
    have hmin_d₁ : min (d p₁ z₀) (d p₁ y) = d₁ := by simp [d₁, hd_eq]
    rw [hmin_d₁] at hraw_ge hmin_lt
    have hdiv_le : W₀ / (4 * (s : ℝ) ^ 2 * Real.log (p₁ : ℝ)) ≤
        ((padicValNat p₁ (z₀ + y) - d₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hmin_lt), div_le_iff₀ (by positivity)]
      have hrew : ((padicValNat p₁ (z₀ + y) : ℝ) - (d₁ : ℝ)) *
          (4 * (s : ℝ) ^ 2 * Real.log (p₁ : ℝ)) =
          4 * (s : ℝ) ^ 2 * (((padicValNat p₁ (z₀ + y) : ℝ) - (d₁ : ℝ)) * Real.log (p₁ : ℝ)) := by
        ring
      have hmul : 4 * (s : ℝ) ^ 2 * (W₀ / (4 * (s : ℝ) ^ 2)) = W₀ := by field_simp
      nlinarith
    have ht₁_le : t₁ ≤ padicValNat p₁ (z₀ + y) - d₁ := Nat.ceil_le.mpr hdiv_le
    have he₁_le : e₁ ≤ padicValNat p₁ (z₀ + y) := by omega
    have hzy_ne : z₀ + y ≠ 0 := (Nat.add_pos_left (hpos z₀ hz₀) y).ne'
    exact (padicValNat_dvd_iff_le hp₁Prime hzy_ne).mpr he₁_le
  intro q hq
  rcases Finset.mem_offDiag.mp hq with ⟨hy₁, hy₂, hne⟩
  have hy₁B : q.1 ∈ B := hA₁_sub_B hy₁
  have hy₂B : q.2 ∈ B := hA₁_sub_B hy₂
  obtain ⟨hd_y₁, hdvd₁⟩ := hA₁_prop q.1 hy₁
  obtain ⟨hd_y₂, hdvd₂⟩ := hA₁_prop q.2 hy₂
  have hdvd_diff : p₁ ^ e₁ ∣ distNat q.1 q.2 := by
    unfold distNat
    rcases le_total q.1 q.2 with hle | hge
    · rw [max_eq_right hle, min_eq_left hle]
      have hsub : (z₀ + q.2) - (z₀ + q.1) = q.2 - q.1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdvd₂ hdvd₁
    · rw [max_eq_left hge, min_eq_right hge]
      have hsub : (z₀ + q.1) - (z₀ + q.2) = q.1 - q.2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdvd₁ hdvd₂
  have hd_pos : 0 < distNat q.1 q.2 := distNat_pos_of_ne hne
  have hv_diff : e₁ ≤ padicValNat p₁ (distNat q.1 q.2) :=
    (padicValNat_dvd_iff_le hp₁Prime hd_pos.ne').mp hdvd_diff
  have hv_sum : padicValNat p₁ (q.1 + q.2) = d₁ :=
    padicValNat_sum_eq_two_mul_of_dvd_sub hp₁Prime (hpos q.1 hy₁B) (hpos q.2 hy₂B)
      hne hd_y₁ hd_y₂ hd₁_lt_e₁ hdvd_diff
  have huS_le : uS S (distNat q.1 q.2) ≤ uS S (q.1 + q.2) := by
    rw [uS_eq_log hS (hsum q.1 hy₁B q.2 hy₂B hne)]
    refine (uS_le_log hS hd_pos).trans ?_
    apply Real.log_le_log (by exact_mod_cast hd_pos)
    exact_mod_cast le_of_lt (distNat_lt_add (hpos q.1 hy₁B) (hpos q.2 hy₂B))
  rw [uS_erase hp₁ (distNat q.1 q.2), uS_erase hp₁ (q.1 + q.2), hv_sum]
  have ht₁_cast : (t₁ : ℝ) ≤ (padicValNat p₁ (distNat q.1 q.2) : ℝ) - (d₁ : ℝ) := by
    have : d₁ + t₁ ≤ padicValNat p₁ (distNat q.1 q.2) := hv_diff
    have hcast : ((d₁ + t₁ : ℕ) : ℝ) ≤ (padicValNat p₁ (distNat q.1 q.2) : ℝ) := by
      exact_mod_cast this
    push_cast at hcast
    linarith
  have ht₁_lb : W₀ / (4 * (s : ℝ) ^ 2) ≤ (t₁ : ℝ) * Real.log (p₁ : ℝ) := by
    have hceil : W₀ / (4 * (s : ℝ) ^ 2 * Real.log (p₁ : ℝ)) ≤ (t₁ : ℝ) := Nat.le_ceil _
    have hlhs : W₀ / (4 * (s : ℝ) ^ 2 * Real.log (p₁ : ℝ)) * Real.log (p₁ : ℝ) =
        W₀ / (4 * (s : ℝ) ^ 2) := by
      field_simp
    nlinarith
  nlinarith

lemma normalized_large_scale_bound {S B : Finset ℕ} (hS : IsPrimeSet S) (hS_ne : S.Nonempty)
    (hpos : ∀ x ∈ B, 0 < x)
    (hsum : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → IsSUnit S (x + y))
    (hcop : ∀ p ∈ S, ∃ w ∈ B, ¬ p ∣ w)
    {L : ℝ} (hW_large : 64 * (S.card : ℝ) * Real.log (2 : ℝ) ≤ L + Real.log (2 : ℝ))
    (hlog : ∀ x ∈ B, L ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (1 + 1 / (32 * (S.card : ℝ))) * L) :
    B.card ≤ 5000 * S.card ^ 4 := by
  classical
  set s := S.card
  have hs : 1 ≤ s := Finset.card_pos.mpr hS_ne
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs4_bound := s4_bound_aux hs
  by_cases hB1 : B.card ≤ 1
  · omega
  have hB2 : 2 ≤ B.card := by omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  set W₀ : ℝ := L + Real.log (2 : ℝ)
  set η : ℝ := 1 / (32 * (s : ℝ))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hW_pos : 0 < W₀ := by
    have : 0 < 64 * (s : ℝ) * Real.log (2 : ℝ) := by positivity
    linarith
  obtain ⟨z₀, hz₀, Y, hY_sub, hY_card, hY_min⟩ :=
    exists_good_basepoint hS hS_ne hB2 hpos hcop hW_large (fun x hx => (hlog x hx).2)
  obtain ⟨p₁, hp₁, A₁, hA₁_sub, hY_le_A₁, hpair_S'⟩ :=
    exists_prime_eliminated_subset hS hS_ne hpos hsum hW_pos (fun x hx => (hlog x hx).1)
      hz₀ hY_sub hY_min
  by_cases hA₁_small : A₁.card ≤ 1
  · have hY_ub : Y.card ≤ s := by
      calc
        Y.card ≤ s * A₁.card := hY_le_A₁
        _ ≤ s * 1 := Nat.mul_le_mul_left s hA₁_small
        _ = s := Nat.mul_one s
    omega
  have hA₁_pos_card : 0 < A₁.card := by omega
  set S' := S.erase p₁
  have hS'_prime : IsPrimeSet S' := fun q hq => hS q (Finset.mem_of_mem_erase hq)
  have hS'_card : S'.card = s - 1 := Finset.card_erase_of_mem hp₁
  have hA₁_pos : ∀ y ∈ A₁, 0 < y := fun y hy => hpos y (hA₁_sub hy)
  set bmax := B.max' hB_ne
  set M : ℕ := 2 * bmax
  have hbmax_mem : bmax ∈ B := Finset.max'_mem B hB_ne
  have hM_pos : 0 < M := Nat.mul_pos (by decide) (hpos bmax hbmax_mem)
  have hsum_le_M : ∀ x ∈ A₁, ∀ y ∈ A₁, x ≠ y → x + y ≤ M := by
    intro x hx y hy _
    have hx_le : x ≤ bmax := Finset.le_max' B x (hA₁_sub hx)
    have hy_le : y ≤ bmax := Finset.le_max' B y (hA₁_sub hy)
    omega
  have hgram := gram_positivity_bound hS'_prime hA₁_pos hM_pos hsum_le_M
  have hoff_sum : (∑ q ∈ A₁.offDiag, (uS S' (distNat q.1 q.2) - uS S' (q.1 + q.2))) ≤
      -(A₁.card : ℝ) * ((A₁.card : ℝ) - 1) * (W₀ / (4 * (s : ℝ) ^ 2)) := by
    calc
      (∑ q ∈ A₁.offDiag, (uS S' (distNat q.1 q.2) - uS S' (q.1 + q.2)))
        ≤ ∑ _q ∈ A₁.offDiag, -(W₀ / (4 * (s : ℝ) ^ 2)) := Finset.sum_le_sum hpair_S'
      _ = (A₁.offDiag.card : ℝ) * (-(W₀ / (4 * (s : ℝ) ^ 2))) := by simp
      _ = -(A₁.card : ℝ) * ((A₁.card : ℝ) - 1) * (W₀ / (4 * (s : ℝ) ^ 2)) := by
          rw [offDiag_card_cast A₁]
          ring
  have hdiag_ub : (S'.card : ℝ) * Real.log (M : ℝ) ≤ (s : ℝ) * W₀ := by
    have hlogM : Real.log (M : ℝ) ≤ (1 + η) * W₀ := by
      have hsplit : Real.log (M : ℝ) = Real.log (2 : ℝ) + Real.log (bmax : ℝ) := by
        simp only [M, Nat.cast_mul, Nat.cast_ofNat]
        exact Real.log_mul (by norm_num) (by exact_mod_cast (hpos bmax hbmax_mem).ne')
      have hbmax_ub : Real.log (bmax : ℝ) ≤ (1 + η) * L := (hlog bmax hbmax_mem).2
      have hη_pos : 0 ≤ η := by positivity
      nlinarith
    rw [hS'_card, Nat.cast_sub hs, Nat.cast_one]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hprod : ((s : ℝ) - 1) * (1 + η) ≤ (s : ℝ) := by
      have heq : (s : ℝ) - ((s : ℝ) - 1) * (1 + 1 / (32 * (s : ℝ))) =
          31 / 32 + 1 / (32 * (s : ℝ)) := by
        field_simp
        ring
      have hpos31 : 0 ≤ 31 / 32 + 1 / (32 * (s : ℝ)) := by positivity
      dsimp [η]
      linarith
    have hs_sub_nonneg : 0 ≤ (s : ℝ) - 1 := by linarith
    calc
      ((s : ℝ) - 1) * Real.log (M : ℝ) ≤ ((s : ℝ) - 1) * ((1 + η) * W₀) :=
        mul_le_mul_of_nonneg_left hlogM hs_sub_nonneg
      _ = (((s : ℝ) - 1) * (1 + η)) * W₀ := by ring
      _ ≤ (s : ℝ) * W₀ := mul_le_mul_of_nonneg_right hprod (le_of_lt hW_pos)
  have hA₁_card_ub : A₁.card ≤ 4 * s ^ 3 + 1 := by
    have h1 : (A₁.card : ℝ) * (S'.card : ℝ) * Real.log (M : ℝ) ≤
        (A₁.card : ℝ) * ((s : ℝ) * W₀) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hdiag_ub (Nat.cast_nonneg _)
    have hcomb : 0 ≤ (A₁.card : ℝ) * ((s : ℝ) * W₀) -
        (A₁.card : ℝ) * ((A₁.card : ℝ) - 1) * (W₀ / (4 * (s : ℝ) ^ 2)) := by
      linarith
    have hrew : (A₁.card : ℝ) * ((s : ℝ) * W₀) -
        (A₁.card : ℝ) * ((A₁.card : ℝ) - 1) * (W₀ / (4 * (s : ℝ) ^ 2)) =
        (A₁.card : ℝ) * W₀ * ((s : ℝ) - ((A₁.card : ℝ) - 1) / (4 * (s : ℝ) ^ 2)) := by
      ring
    have hAW_pos : 0 < (A₁.card : ℝ) * W₀ := by
      have : (0 : ℝ) < (A₁.card : ℝ) := by exact_mod_cast hA₁_pos_card
      positivity
    have hinner : 0 ≤ (s : ℝ) - ((A₁.card : ℝ) - 1) / (4 * (s : ℝ) ^ 2) := by
      nlinarith
    have hdiv_le : ((A₁.card : ℝ) - 1) / (4 * (s : ℝ) ^ 2) ≤ (s : ℝ) := by linarith
    have hmul_le : (A₁.card : ℝ) - 1 ≤ 4 * (s : ℝ) ^ 3 := by
      rw [div_le_iff₀ (by positivity)] at hdiv_le
      nlinarith
    have hreal : (A₁.card : ℝ) ≤ 4 * (s : ℝ) ^ 3 + 1 := by linarith
    exact_mod_cast hreal
  have hY_ub : Y.card ≤ 4 * s ^ 4 + s := by
    calc
      Y.card ≤ s * A₁.card := hY_le_A₁
      _ ≤ s * (4 * s ^ 3 + 1) := Nat.mul_le_mul_left s hA₁_card_ub
      _ = 4 * s ^ 4 + s := by ring
  omega

/-- Main cardinality bound for a `gcd_S = 1` set on a narrow logarithmic interval. -/
theorem normalized_set_card_bound {S B : Finset ℕ} (hS : IsPrimeSet S) (hS_ne : S.Nonempty)
    (hpos : ∀ x ∈ B, 0 < x)
    (hsum : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → IsSUnit S (x + y))
    (hcop : ∀ p ∈ S, ∃ w ∈ B, ¬ p ∣ w)
    {L : ℝ}
    (hlog : ∀ x ∈ B, L ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (1 + 1 / (32 * (S.card : ℝ))) * L) :
    B.card ≤ 5000 * S.card ^ 4 := by
  by_cases hsmall : L + Real.log (2 : ℝ) < 64 * (S.card : ℝ) * Real.log (2 : ℝ)
  · exact normalized_small_scale_bound hS (Finset.card_pos.mpr hS_ne) hpos hsum hsmall
      (fun x hx => (hlog x hx).2)
  · exact normalized_large_scale_bound hS hS_ne hpos hsum hcop (le_of_not_gt hsmall) hlog

end Erdos126
