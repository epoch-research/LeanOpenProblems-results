import Submission.Setup

/-!
# Logarithmic bins for the multiplicative decomposition

Keep only occupied pairs consisting of a logarithmic interval and a residue class.
Inside a bin, the cofactor has a common dyadic range and twist; this gives an exact
factorization before estimating the error from shifting the dyadic range.
-/

noncomputable section
namespace ET.MD
open Finset Real MR

/-- Primes used for averaging. -/
def band (L : ℝ) := primes (exp L) (exp (L^2))

lemma mem_band {L : ℝ} {p : ℕ} : p ∈ band L ↔
    (exp L < (p:ℝ) ∧ (p:ℝ) ≤ exp (L^2)) ∧ p.Prime :=
  mem_primes (exp_pos _).le

private def slot (L : ℝ) (p : ℕ) := ⌊(log p - L) * L^16⌋₊

private def edge (L : ℝ) (j : ℕ) := exp (L + j / L^16)

/-- Left endpoint of the logarithmic interval containing `p`. -/
def base (L : ℝ) (p : ℕ) := edge L (slot L p)

lemma base_pos (L : ℝ) (p : ℕ) : 0 < base L p := exp_pos _

lemma base_bounds {L : ℝ} (hL : 0 < L) {p : ℕ} (hp : p ∈ band L) :
    base L p ≤ (p:ℝ) ∧ (p:ℝ) ≤ base L p * exp (1 / L^16) := by
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr (mem_band.mp hp).2.pos
  have hl := (le_log_iff_exp_le hp₀).mpr (mem_band.mp hp).1.1.le
  have h : 0 < L^16 := by positivity
  unfold base edge slot
  constructor
  · apply (le_log_iff_exp_le hp₀).mp
    have hf := (div_le_iff₀ h).mpr (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hl) h.le))
    linarith only [hf]
  · rw [← exp_add, ← log_le_iff_le_exp hp₀, add_assoc, ← add_div]
    have hf := (lt_div_iff₀ h).mpr (Nat.lt_floor_add_one ((log p - L) * L^16))
    linarith only [hf]

private def key (L : ℝ) (q p : ℕ) := (slot L p, p % q)

private def keys (L : ℝ) (q : ℕ) := (band L).image (key L q)

private lemma keys_card {L : ℝ} (hL : 2 ≤ L) {q : ℕ} (hq : 0 < q) (hqL : (q:ℝ) ≤ L) :
    ((keys L q).card:ℝ) ≤ L^30 := by
  have h₁ : 1 ≤ L := by linarith
  have hs : keys L q ⊆ range (⌊L^18⌋₊ + 1) ×ˢ range q := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_)),
      mem_range.mpr (Nat.mod_lt _ hq)⟩
    have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr (mem_band.mp hp).2.pos
    have hu := (log_le_iff_le_exp hp₀).mpr (mem_band.mp hp).1.2
    calc
      _ ≤ L^2 * L^16 := mul_le_mul_of_nonneg_right (by linarith only [hu, hL]) (by positivity)
      _ = L^18 := by ring
  have hc := card_le_card hs
  rw [card_product, card_range, card_range] at hc
  calc
    _ ≤ ((⌊L^18⌋₊:ℝ) + 1) * q := by exact_mod_cast hc
    _ ≤ (L^18 + 1) * L := by gcongr; exact Nat.floor_le (by positivity)
    _ ≤ (L^18 * L) * L := by
      have he : 1 ≤ L^18 := one_le_pow₀ h₁
      have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ L^18 by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [he, h]) (by linarith)
    _ = L^20 := by ring
    _ ≤ L^30 := pow_le_pow_right₀ h₁ (by decide)

private def mkBin {L : ℝ} (hL : 0 < L) {q : ℕ} (i : ↥(keys L q)) : Bin L where
  P := edge L i.val.1
  S := (band L).filter fun p ↦ key L q p = i.val
  lower := exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  upper := by
    obtain ⟨p, hp, he⟩ := mem_image.mp i.property
    rw [← he]
    exact (base_bounds hL hp).1.trans (mem_band.mp hp).1.2
  prime := fun _ hp ↦ (mem_band.mp (mem_filter.mp hp).1).2
  narrow := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    rw [← he]
    exact base_bounds hL hp

lemma twist_bound {f : ℕ → ℝ} (hf : OneBounded f) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖twist f z n‖ ≤ 1 := by
  simpa only [twist, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz, one_pow,
    mul_one] using hf n

/-- Prime `p` contributes on the dyadic interval shifted by replacing it by `base L p`. -/
def part (L N : ℝ) (F : ℕ → ℂ) (t : ℤ) (p : ℕ) :=
  ∑ m ∈ dyad (N / base L p), F (p*m) * chi t (p*m)

private lemma mkBin_term {L : ℝ} (hL : 0 < L) {q : ℕ} (i : ↥(keys L q))
    (N : ℝ) {f : ℕ → ℝ} (hs : Stable (exp (L^2)) f) {z : ℂ} (hzq : z^q = 1) (t : ℤ) :
    (mkBin hL i).term N (twist f (z^i.val.2)) t =
      (∑ p ∈ band L with key L q p = i.val, part L N (twist f z) t p) / (N:ℂ) := by
  rw [Bin.term, Bin.poly, scaled, scaled, dp, dp, div_mul_div_comm, Complex.ofReal_div,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mkBin hL i).pos.ne'), sum_mul_sum]
  refine congrArg (· / (N:ℂ)) (sum_congr rfl ?_)
  intro p hp
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  have hp' := mem_band.mp hp
  have he₁ : (mkBin hL i).P = base L p := by
    change edge L i.val.1 = _
    rw [← he]
    rfl
  have he₂ : p % q = i.val.2 := congrArg Prod.snd he
  rw [he₁, part]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [twist, twist, hs p hp'.2 hp'.1.2, chi_mul t hp'.2.ne_zero (pos_of_mem_dyad hm).ne',
    pow_mul, pow_eq_pow_mod p hzq, he₂]
  ring

/-- Reindex the occupied bins by `Fin m`, keeping the same bins for all frequencies. -/
lemma factor {L : ℝ} (hL : 2 ≤ L) {q : ℕ} (hq : 0 < q) (hqL : (q:ℝ) ≤ L)
    (N : ℝ) {f : ℕ → ℝ} (hf : OneBounded f) (hs : Stable (exp (L^2)) f)
    {z : ℂ} (hz : ‖z‖ = 1) (hzq : z^q = 1) :
    ∃ (m : ℕ) (b : Fin m → Bin L) (g : Fin m → ℕ → ℂ), (m:ℝ) ≤ L^30 ∧
      (∀ i n, ‖g i n‖ ≤ 1) ∧ ∀ t : ℤ,
      ∑ i, (b i).term N (g i) t = (∑ p ∈ band L, part L N (twist f z) t p) / (N:ℂ) := by
  have hL₀ : 0 < L := by linarith
  let e := (Fintype.equivFin ↥(keys L q)).symm
  refine ⟨_, fun i ↦ mkBin hL₀ (e i), fun i ↦ twist f (z^(e i).val.2), ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact keys_card hL hq hqL
  · exact fun _ ↦ twist_bound hf (by rw [norm_pow, hz, one_pow])
  intro t
  let d := part L N (twist f z) t
  calc
    _ = ∑ i : ↥(keys L q), (mkBin hL₀ i).term N (twist f (z^i.val.2)) t := e.sum_comp _
    _ = ∑ i ∈ (keys L q).attach, (∑ p ∈ band L with key L q p = i.val, d p) / (N:ℂ) :=
      sum_congr rfl fun i _ ↦ mkBin_term hL₀ i N hs hzq t
    _ = ∑ i ∈ keys L q, (∑ p ∈ band L with key L q p = i, d p) / (N:ℂ) :=
      sum_attach (keys L q) (fun i ↦ (∑ p ∈ band L with key L q p = i, d p) / (N:ℂ))
    _ = _ := by
      rw [← sum_div, keys, sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem (key L q)) d]

end ET.MD
