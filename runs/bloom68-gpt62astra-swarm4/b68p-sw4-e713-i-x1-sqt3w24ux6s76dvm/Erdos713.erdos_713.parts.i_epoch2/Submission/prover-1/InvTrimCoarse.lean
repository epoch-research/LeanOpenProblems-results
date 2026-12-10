import Submission.InvTrimCount

/-!
# Polynomial escape implies a hereditary coarse edge bound

The input to the finite theorem consists of just the two ordered moments,
recomputable on spanning subgraphs at the *same* cutoff. The theorem holds at
every order, even zero. Using the thousandth root in the arithmetic proof
keeps the advertised rational powers exact.
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- The high-codegree cutoff used in f50. -/
def trimL (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1/16 : ℝ)⌉₊

/-- The two polynomial escape estimates on one host. -/
structure TrimMoments (G : SimpleGraph V) (L : ℕ) (C : ℝ) : Prop where
  heavy : (heavySum G L : ℝ) ≤ C * (mass G : ℝ) * (Fintype.card V : ℝ) ^ (1/1000 : ℝ)
  squares : (lowSquares G L : ℝ) ≤ C * (mass G : ℝ) * (Fintype.card V : ℝ) ^ (1/4 : ℝ)

/-- Heredity on the original vertex type (including all edge deletions). -/
abbrev TrimSpanningMoments (G : SimpleGraph V) (L : ℕ) (C : ℝ) : Prop :=
  ∀ B ≤ G, TrimMoments B L C

/-- A convenient explicit constant in the mass (twice-edge) normalization. -/
def trimCoarseConst (C : ℝ) : ℝ := 12*C + 14

def trimRoot (n : ℕ) : ℝ := (n : ℝ) ^ (1/1000 : ℝ)

theorem trimRoot_pow (n i : ℕ) : trimRoot n ^ i = (n : ℝ) ^ ((i : ℝ)/1000) := by
  rw [← Real.rpow_natCast, trimRoot, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; ring

theorem trimRoot_thousand (n : ℕ) : trimRoot n ^ 1000 = (n : ℝ) := by
  rw [trimRoot_pow]; norm_num

theorem trimRoot_quarter (n : ℕ) : trimRoot n ^ 250 = (n : ℝ) ^ (1/4 : ℝ) := by
  rw [trimRoot_pow]; norm_num

theorem trimRoot_one_le {n : ℕ} (hn : 0 < n) : 1 ≤ trimRoot n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem trim_mass_le_card_sq (G : SimpleGraph V) : mass G ≤ Fintype.card V ^ 2 := by
  calc
    _ ≤ ∑ _ : V, Fintype.card V := sum_le_sum fun x _ ↦ card_le_univ (nb G x)
    _ = _ := by simp [sq]

/-- Real-valued screen loss at an unrounded threshold; in particular this can
be used with exactly `n^(2/1000)` or `n^(3/1000)`. -/
theorem trimScreen_loss_real (G : SimpleGraph V) (L : ℕ) (T : ℝ) :
    ((mass G : ℝ) - mass (trimScreen G L ⌊T⌋₊)) * T ≤ 2 * heavySum G L := by
  have hsub := trim_mass_mono (trimScreen_le G L ⌊T⌋₊)
  have hcast : ((mass G : ℝ) - mass (trimScreen G L ⌊T⌋₊)) * (⌊T⌋₊ + 1 : ℝ) ≤ 2 * heavySum G L := by
    rw [← Nat.cast_sub hsub]
    exact_mod_cast trimScreen_loss G L ⌊T⌋₊
  exact (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one T).le (by exact_mod_cast Nat.zero_le (mass G - mass (trimScreen G L ⌊T⌋₊)))).trans hcast

private theorem solve_quadratic {m X A B : ℝ} (hx : 0 ≤ X) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : m^2 ≤ A * X^2 + B*X*m) : m ≤ (A+B+1)*X := by
  by_cases hm : m ≤ X
  · exact hm.trans (by nlinarith [mul_nonneg (add_nonneg ha hb) hx])
  have hm' : 0 < m := hx.trans_lt (lt_of_not_ge hm)
  have ha' := mul_le_mul_of_nonneg_left (le_of_not_ge hm) (mul_nonneg ha hx)
  by_contra! hg
  nlinarith [mul_pos (sub_pos.mpr hg) hm', mul_nonneg hx hm'.le]

private theorem coarse_quad {q C m k : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hk : k+1 ≤ (4*C+5)*q^2)
    (hw : m^2 ≤ q^1000 * ((k+1)*(q^1000)^2 + m + C*m*q + C*m*q^250)) :
    m ≤ (6*C+7)*q^1501 := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hquad : m^2 ≤ (4*C+5)*(q^1501)^2 + (1+2*C)*q^1501*m := calc
    _ ≤ _ := hw
    _ = (k+1)*q^3000 + m*q^1000 + C*m*q^1001 + C*m*q^1250 := by ring
    _ ≤ ((4*C+5)*q^2)*q^3000 + m*q^1501 + C*m*q^1501 + C*m*q^1501 := by
      gcongr <;> norm_num
    _ = _ := by ring
  convert solve_quadratic (pow_nonneg hq0 1501) (show 0 ≤ 4*C+5 by positivity)
    (show 0 ≤ 1+2*C by positivity) hquad using 1; ring

/-- Coarse bound before changing notation from powers of the thousandth root.
For all large orders the screen used in the proof has threshold exactly
`n^(2/1000)`. The `max` makes the same estimate work without a lower cutoff. -/
theorem trim_coarse_scaled (G : SimpleGraph V) (L : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (counts : TrimSpanningMoments G L C) :
    (mass G : ℝ) ≤ trimCoarseConst C * trimRoot (Fintype.card V) ^ 1501 := by
  let n := Fintype.card V
  by_cases hn : n = 0
  · have hm := trim_mass_le_card_sq G
    change mass G ≤ n ^ 2 at hm
    have hm' : mass G = 0 := by simpa [hn] using hm
    simp [hm', trimCoarseConst, trimRoot, show Fintype.card V = 0 from hn]
  let q := trimRoot n
  have hq : 1 ≤ q := trimRoot_one_le (Nat.pos_of_ne_zero hn)
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hq2 : q ≤ q^2 := by simpa using pow_le_pow_right₀ hq (show 1 ≤ 2 by decide)
  let T := max (4*(C+1)*q) (q^2)
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 4*(C+1)*q) (le_max_left ..)
  have hT : T ≤ 4*(C+1)*q^2 := by
    apply max_le
    · exact mul_le_mul_of_nonneg_left hq2 (by positivity)
    · nlinarith [mul_nonneg hC (sq_nonneg q), sq_nonneg q]
  let K := ⌊T⌋₊
  have hk : (K : ℝ) + 1 ≤ (4*C+5)*q^2 := by
    have hh : (K : ℝ) ≤ 4*(C+1)*q^2 := (Nat.floor_le hTpos.le).trans hT
    nlinarith [hq.trans hq2]
  let B := trimScreen G L K
  have hBG : B ≤ G := trimScreen_le ..
  let m := (mass G : ℝ)
  let b := (mass B : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hkeep : m ≤ 2*b := by
    have h₁ : (m-b)*T ≤ (m/2)*T := calc
      _ ≤ 2 * (heavySum G L : ℝ) := trimScreen_loss_real G L T
      _ ≤ 2 * (C*m*q) := mul_le_mul_of_nonneg_left (counts G le_rfl).heavy (by norm_num)
      _ ≤ (m/2)*(4*(C+1)*q) := by nlinarith [mul_nonneg hm hqpos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)
    have hh := (mul_le_mul_iff_left₀ hTpos).mp h₁
    linarith
  -- Recompute BOTH moments on B. In particular, do not bound lowSquares B by lowSquares G.
  obtain ⟨hh, hl⟩ := counts B hBG
  change (heavySum B L : ℝ) ≤ C*b*q at hh
  rw [← trimRoot_quarter] at hl
  change (lowSquares B L : ℝ) ≤ C*b*q^250 at hl
  have hw := (trim_cauchy B).trans (Nat.mul_le_mul_left (Fintype.card V)
    (trim_sum_degree_sq_le B L K (fun _ _ ↦ trimScreen_lists G L K)))
  have hw' : b^2 ≤ (n : ℝ) * (((K : ℝ)+1)*(n : ℝ)^2+b+(heavySum B L : ℝ)+lowSquares B L) := by
    dsimp only [b, n]; exact_mod_cast hw
  have hw'' : b^2 ≤ (n : ℝ) * (((K : ℝ)+1)*(n : ℝ)^2+b+C*b*q+C*b*q^250) :=
    hw'.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hh _) hl) (Nat.cast_nonneg _))
  rw [← trimRoot_thousand n] at hw''
  have hout := coarse_quad hq hC hb hk hw''
  change m ≤ (12*C+14)*q^1501
  linarith only [hkeep, hout]

/-- For every graph, including empty and small orders; `3/2 + 1/1000 = 1501/1000`. -/
theorem trim_coarse_mass (G : SimpleGraph V) (L : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (counts : TrimSpanningMoments G L C) :
    (mass G : ℝ) ≤ trimCoarseConst C * (Fintype.card V : ℝ) ^ (1501/1000 : ℝ) := by
  simpa only [trimRoot_pow, Nat.cast_ofNat] using trim_coarse_scaled G L hC counts

end
end Inv713
