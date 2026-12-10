import Submission.Palette
import Submission.Counts
import Submission.ExpTerms
import Submission.Distinct
import Submission.GlobalTerms

/-!
# Two-colorings on exponential intervals

The digit and energy counts fix one growth coefficient for the ambient interval.
Choose both biases using that coefficient before taking the eventual cutoffs in `n`.
-/

namespace AP138
open Filter

private theorem add_lt_one_of_halves {x y : ℝ} (hx : x < 1 / 2) (hy : y < 1 / 2) :
    x + y < 1 := by linarith only [hx, hy]

/-- For every base `b ≥ 2`, eventually the interval `[0, b^(n^30))` has a two-coloring
with no monochromatic arithmetic progression of length `n^30` and positive step. -/
theorem eventual_color (b : ℕ) (hb : 2 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∃ C : ℕ → Fin 2, ∀ a d : ℕ,
      0 < d → a + (n ^ 30 - 1) * d < b ^ (n ^ 30) →
      ∀ t : Fin 2, ¬ ∀ j : Fin (n ^ 30), C (a + j.val * d) = t := by
  let c := 200 * (b + 1)
  obtain ⟨u, hu, Eu⟩ := Numeric.choose_bias c 128 (by decide)
  obtain ⟨v, hv, Ev⟩ := Numeric.choose_bias c (256 * u) (by omega)
  have h30 : Tendsto (fun n : ℕ => n ^ 30) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (64 : ℕ), Numeric.counts b hb, Numeric.eventually_dom_term,
    Numeric.eventually_exp_term 16 u 14 hu, Numeric.eventually_exp_term c v 18 hv,
    h30.eventually Eu, h30.eventually Ev] with n hn hcount hdom hmod htrue hgu hgv
  obtain ⟨hP, hZ, hM, hNlo, hNhi, hXmod, hXtrue⟩ := hcount
  let k := n ^ 30
  let R := 2 * k
  let m := n ^ 12
  let U := b ^ (n ^ 18)
  let L := n ^ 15
  let H := n ^ 19
  let Q := 2 ^ (n ^ 14)
  let M := 1 + m * (R * U) ^ 2
  have hn2 : 2 ≤ n := by omega
  have hk : 2 ≤ k := hn2.trans (Nat.le_self_pow (by decide) n)
  have hU : 0 < U := pow_pos (by omega : 0 < b) _
  have hL : 0 < L := pow_pos (by omega : 0 < n) _
  have hH : 2 ≤ H := hn2.trans (Nat.le_self_pow (by decide) n)
  let : NeZero R := ⟨by dsimp only [R]; omega⟩

  -- Each exceptional tag costs at most `64 * H` positions. The unused three
  -- powers of `n` in `k` absorb the factor `64`.
  have hbudget : 64 * H * n ^ 8 ≤ k := calc
    64 * H * n ^ 8 = 64 * n ^ 27 := by dsimp only [H]; rw [mul_assoc, ← pow_add]
    _ ≤ n ^ 3 * n ^ 27 := Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) n))
    _ = k := (pow_add n 3 27).symm
  obtain ⟨p, hp, hkp, hpQ, hbad⟩ := Numeric.primes_for_tags (Z := Fin m → Fin R)
    (k := k) (M := M) (show 40 ≤ n by omega) rfl
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using hZ) hM

  obtain ⟨C, hC⟩ := finite_palette k R U m L H Q u v hk le_rfl hU hL hH hu hv p hp hkp hpQ
    (fun D hD hDM => (Nat.mul_le_mul_left (64 * H) (hbad D hD hDM)).trans hbudget)
    (hdom _ hP)
    (add_lt_one_of_halves (hmod _ hXmod) (hgu _ hNhi))
    (add_lt_one_of_halves (htrue _ hXtrue) (hgv _ hNhi))
  exact ⟨C, fun a d hd ha => hC a d hd (ha.trans_le hNlo)⟩

end AP138
