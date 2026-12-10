import Submission.Compiler713.Paths

/-! # Finite density consequences of the pinned-path double counts

The order of the choices is important: first there is a **tail mass** budget
`τ>0`, then for *any* codegree cutoff `R` supplied by wedge uniform
integrability there is a host order `N`. These theorems consume such a bound;
they do not assume a bound on individual codegrees and do not prove UI.
-/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Pinned
universe v

/-- In hosts of maximum degree ≤ `D*√n`, sufficiently small normalized
codegree tail mass forces an arbitrarily small bad-path count on scale `n²√n`.
The choices `τ` and `N` are independent of the host. -/
theorem Pbad_small_tail (k : ℕ) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ R : ℕ, ∃ N : ℕ,
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V →
        (∀ x, (G.degree x : ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
        (tail G R : ℝ) ≤ τ*(Fintype.card V : ℝ)^2 →
        (Pbad G k : ℝ) ≤ ε*(Fintype.card V : ℝ)^2*Real.sqrt (Fintype.card V) := by
  let τ := ε / (4*(D+1))
  have hp : 0 < 4*(D+1) := by linarith
  have hτ : 0 < τ := div_pos hε hp
  have hfac : ε/2 + 2*D*τ ≤ ε := by
    have h : τ*(4*(D+1)) = ε := div_mul_cancel₀ ε hp.ne'
    linarith
  refine ⟨τ,hτ,?_⟩
  intro R
  obtain ⟨N,hN⟩ := exists_nat_gt ((8*(k:ℝ)*R/ε)^2)
  refine ⟨N,?_⟩
  intro V _ G _ hn deg htail
  let n : ℝ := Fintype.card V
  let q := Real.sqrt n
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg n
  have hNn : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hlarge : 8*(k:ℝ)*R/ε ≤ q := Real.le_sqrt_of_sq_le (hN.le.trans hNn)
  have hleft : 4*(k:ℝ)*R ≤ ε/2*q := by linarith [(div_le_iff₀ hε).mp hlarge]
  let Δ := ⌊D*q⌋₊
  have deg' (x : V) : G.degree x ≤ Δ := Nat.le_floor (deg x)
  have cap : (Δ:ℝ) ≤ D*q := Nat.floor_le (mul_nonneg hD hq)
  calc
    (Pbad G k : ℝ) ≤ 4*(k:ℝ)*R*n^2 + 2*(Δ:ℝ)*tail G R := by
      dsimp only [n]; exact_mod_cast Pbad_le G k R Δ deg'
    _ ≤ (ε/2*q)*n^2 + (2*(D*q))*(τ*n^2) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hleft (sq_nonneg n))
        (mul_le_mul (mul_le_mul_of_nonneg_left cap (by norm_num)) htail (by positivity) (by positivity))
    _ = (ε/2 + 2*D*τ)*n^2*q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (sq_nonneg n)) hq

/-- A low pair either has some open kernel or occurs in the nonopen error
count, independent of the port subset. -/
theorem low_le_open_add_nonopen {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u B K : ℕ) (X : Finset V) : (lowPairs G K X).card ≤
      (openPairs G u B X).card + (lowNonopenPairs G u B K X).card := by
  classical
  apply (card_le_card ?_).trans (card_union_le ..)
  intro z hz
  by_cases ho : OpenPair G u B z.1 z.2
  · exact mem_union_left _ ((mem_openPairs G).mpr ⟨((mem_lowPairs G).mp hz).1,ho⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hz,ho⟩)

/-- Finite ε/N form of bounded-corner → open density. A sufficiently small
single off-diagonal tail at a fixed cutoff suffices, eventually in `n`. Neither
threshold depends on the ports `X`, and the bound holds for every `X` at once.
For `Bare.S` take `u=57`, `B=Bare.K₀` or `5000`, `k=u+B+4`. -/
theorem low_open_small_tail (u B k K : ℕ) (hk : u+B+4 ≤ k)
    (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ R : ℕ, ∃ N : ℕ,
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V →
        (∀ x, (G.degree x : ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
        (tail G R : ℝ) ≤ τ*(Fintype.card V : ℝ)^2 → ∀ X : Finset V,
        ((lowNonopenPairs G u B K X).card : ℝ) ≤ ε*(Fintype.card V : ℝ)^2 ∧
        ((lowPairs G K X).card : ℝ) ≤ (openPairs G u B X).card + ε*(Fintype.card V : ℝ)^2 := by
  let a := Real.sqrt (ε/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a^2 = ε/2 := Real.sq_sqrt (by positivity)
  let μ := ε*a / (4*((K:ℝ)+1))
  have den : 0 < 4*((K:ℝ)+1) := by positivity
  have hμ : 0 < μ := div_pos (mul_pos hε ha) den
  have hK : (K:ℝ)*μ ≤ ε*a/4 := by
    have h : μ*(4*((K:ℝ)+1)) = ε*a := div_mul_cancel₀ _ den.ne'
    linarith
  obtain ⟨τ,hτ,bad⟩ := Pbad_small_tail.{v} k D μ hD hμ
  refine ⟨τ,hτ,?_⟩
  intro R
  obtain ⟨N₁,h₁⟩ := bad R
  obtain ⟨N₂,h₂⟩ := exists_nat_gt ((2*((B:ℝ)+4)/a)^2)
  refine ⟨max N₁ N₂,?_⟩
  intro V _ G _ hn deg htail X
  let n : ℝ := Fintype.card V
  let q := Real.sqrt n
  have hq : 0 ≤ q := Real.sqrt_nonneg n
  have hpath : (Pbad G k : ℝ) ≤ μ*n^2*q := h₁ G ((le_max_left ..).trans hn) deg htail
  have hNn : (N₂:ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)
  have hlarge : 2*((B:ℝ)+4)/a ≤ q := Real.le_sqrt_of_sq_le (h₂.le.trans hNn)
  have twice : 2*((B:ℝ)+4) ≤ a*q := by simpa [mul_comm] using (div_le_iff₀ ha).mp hlarge
  have hcut : (B:ℝ)+4 < a*q := by have hB := Nat.cast_nonneg (α:=ℝ) B; linarith
  have denom : a*q/2 ≤ a*q-((B:ℝ)+4) := by linarith
  have high : (K:ℝ)/(a*q-((B:ℝ)+4)) * Pbad G k ≤ ε/2*n^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    calc
      (K:ℝ) * Pbad G k ≤ K*(μ*n^2*q) := mul_le_mul_of_nonneg_left hpath (Nat.cast_nonneg _)
      _ = ((K:ℝ)*μ)*n^2*q := by ring
      _ ≤ (ε*a/4)*n^2*q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (sq_nonneg n)) hq
      _ = (ε/2*n^2)*(a*q/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left denom (by positivity)
  have small : ((lowNonopenPairs G u B K X).card : ℝ) ≤ ε*n^2 := calc
    _ ≤ a^2*n^2 + (K:ℝ)/(a*q-((B:ℝ)+4))* Pbad G k := low_nonopen_le_sqrt G u B k K X a hk hcut
    _ ≤ a^2*n^2 + ε/2*n^2 := add_le_add_right high _
    _ = _ := by rw [ha2]; ring
  refine ⟨small,?_⟩
  have cover := low_le_open_add_nonopen G u B K X
  calc
    _ ≤ ((openPairs G u B X).card : ℝ) + (lowNonopenPairs G u B K X).card := by exact_mod_cast cover
    _ ≤ _ := add_le_add_right small _

end Compiler713.Pinned
