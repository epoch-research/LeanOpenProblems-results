import Submission.ClassesBlocks
import Submission.ClassesBounds

/-! # Reserve for edges between rich classes

Use `⌈n^.10⌉` blocks of capacity `⌈n^.90⌉`. A maximizing pair of blocks
retains at least a `1/(4n^.20)` fraction, more than enough at the richness
threshold `n^1.50`. Taking two blocks per ordered class pair costs at most
`4 n^.94` vertices.
-/

namespace EG.Classes

open Filter

universe u

/-- For a family of at most `n^.02` subsets of `U`, simultaneously retain
at least `n^1.26` actual edges of every pair having at least `n^1.50` edges. -/
theorem exists_edge_reserve : ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type u} [DecidableEq V] (U : Finset V) (E : ES V) (P : Finset (Finset V)),
    U.card = n → (∀ C ∈ P, C ⊆ U) → (P.card : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) →
    ∃ R ⊆ U, (R.card : ℝ) ≤ 4 * (n : ℝ)^(0.94 : ℝ) ∧ ∀ C ∈ P, ∀ D ∈ P,
      (n : ℝ)^(1.50 : ℝ) ≤ (edgesBetween E C D).card →
        (n : ℝ)^(1.26 : ℝ) ≤ (edgesBetween (inside E R) C D).card := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_mul_rpow_le 4 (show (1.46 : ℝ) < 1.50 by norm_num)] with n hn hgap
  intro V _ U E P hc hP hcount
  let t := ⌈(n : ℝ)^(0.10 : ℝ)⌉₊
  let b := ⌈(n : ℝ)^(0.90 : ℝ)⌉₊
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have ht : (t : ℝ) ≤ 2*(n : ℝ)^(0.10 : ℝ) := ceil_rpow_le_twice hn (by norm_num)
  have hb : (b : ℝ) ≤ 2*(n : ℝ)^(0.90 : ℝ) := ceil_rpow_le_twice hn (by norm_num)
  have htb : n ≤ t*b := by
    have h : (n : ℝ) ≤ (t : ℝ)*(b : ℝ) := calc
      _ = (n : ℝ)^(0.10 : ℝ) * (n : ℝ)^(0.90 : ℝ) := by rw [← Real.rpow_add hn']; norm_num
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (Nat.cast_nonneg _)
    exact_mod_cast h
  obtain ⟨B, hB, hlenB, hsize⟩ := partition_into_blocks U t b (hc ▸ htb)
  obtain ⟨R, hR, hlen, hretain⟩ := exists_block_reserve hU hB hsize E hP
  refine ⟨R, hR, ?_, ?_⟩
  · calc
      _ ≤ ((P.card : ℝ)*P.card)*(2*(b : ℝ)) := by exact_mod_cast hlen
      _ ≤ ((n : ℝ)^(0.02 : ℝ)*(n : ℝ)^(0.02 : ℝ))*(2*(2*(n : ℝ)^(0.90 : ℝ))) := by gcongr
      _ = 4 * ((n : ℝ)^(0.02 : ℝ) * (n : ℝ)^(0.02 : ℝ) * (n : ℝ)^(0.90 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn', ← Real.rpow_add hn']; norm_num
  · intro C hC D hD hrich
    let e := (edgesBetween (inside E R) C D).card
    have hB' : (B.card : ℝ) ≤ 2*(n : ℝ)^(0.10 : ℝ) := (show (B.card : ℝ) ≤ t by exact_mod_cast hlenB).trans ht
    have hmul : (4*(n : ℝ)^(0.20 : ℝ)) * (n : ℝ)^(1.26 : ℝ) ≤ (4*(n : ℝ)^(0.20 : ℝ)) * e := calc
      _ = 4*(n : ℝ)^(1.46 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hn']; norm_num
      _ ≤ _ := hgap
      _ ≤ _ := hrich
      _ ≤ ((B.card : ℝ)*B.card)*e := by exact_mod_cast hretain C hC D hD
      _ ≤ ((2*(n : ℝ)^(0.10 : ℝ))*(2*(n : ℝ)^(0.10 : ℝ)))*e := by gcongr
      _ = (4*((n : ℝ)^(0.10 : ℝ)*(n : ℝ)^(0.10 : ℝ)))*e := by ring
      _ = _ := by rw [← Real.rpow_add hn']; norm_num
    exact le_of_mul_le_mul_left hmul (by positivity)

end EG.Classes
