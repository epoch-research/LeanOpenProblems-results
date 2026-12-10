import Submission.PaletteTools9
import Submission.PackFree9

/-! Combine the bounded-load packing dichotomy with square-root scale budgets. -/

open SimpleGraph Filter
namespace E713.Packing
open scoped Classical

/-- Capped spines can be obtained at the `8n√n` scale unless the input can be cleaned. -/
theorem real_pack_or_prune {s n : ℕ} {A : ℝ} (G : SimpleGraph (Fin n))
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hdeg : (G.maxDegree : ℝ) ≤ A * Real.sqrt n) :
    (∃ (J : SimpleGraph (Fin n)) (B : ℕ), J ≤ G ∧ 8*(n:ℝ)*Real.sqrt n ≤ J.edgeFinset.card ∧
        Nonempty (Palette G J s B) ∧ (B:ℝ) ≤ (2*s+2:ℕ)*(A+1)*Real.sqrt n) ∨
    (∃ R : SimpleGraph (Fin n), R ≤ G ∧ Book713.IsBookFree R s ∧
      (G.edgeFinset.card : ℝ) ≤ R.edgeFinset.card + 18*(n:ℝ)*Real.sqrt n) := by
  classical
  let K := ⌈8*(n:ℝ)*Real.sqrt n⌉₊
  let Δ := ⌈A*Real.sqrt n⌉₊
  have dpos : 0 ≤ A*Real.sqrt n := by positivity
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr₁ : 1 ≤ Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hn₁
  have hΔ : G.maxDegree ≤ Δ := by
    exact_mod_cast hdeg.trans (Nat.le_ceil _)
  rcases pack_or_delete G s K Δ (fun v ↦ (G.degree_le_maxDegree v).trans hΔ) with
    ⟨J,hle,hk,p⟩ | ⟨R,hle,hfree,hcard⟩
  · have hk' : (K:ℝ) ≤ (J.edgeFinset.card:ℝ) := by exact_mod_cast hk
    left; refine ⟨J,_,hle,(Nat.le_ceil _).trans hk',p,?_⟩
    push_cast
    have hΔ' : (Δ : ℝ) < A*Real.sqrt n+1 := Nat.ceil_lt_add_one dpos
    have : (Δ : ℝ) ≤ (A+1)*Real.sqrt n := by linarith
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ)≤2*s+2)
      _ = _ := by ring
  · right; refine ⟨R,hle,(isEmpty_books_iff_isBookFree R s).mp hfree,?_⟩
    have hk : (K : ℝ) < 8*(n:ℝ)*Real.sqrt n+1 := Nat.ceil_lt_add_one (by positivity)
    have hd' : (G.edgeFinset.card : ℝ) ≤ (R.edgeFinset.card:ℝ) + 2*(K:ℝ) := by exact_mod_cast hcard
    nlinarith only [hd', hk, one_le_mul_of_one_le_of_one_le hn₁ hr₁]

/-- Uniform pruning, stated over arbitrary host predicates for a fixed page count.
For the marked-selector endgame, use `s=2*d+3`, `Bad n G=(MarkNF d).Free G`. -/
theorem prune_at_of_no_rich (s : ℕ) (Bad : (n:ℕ) → SimpleGraph (Fin n) → Prop)
    (hh : ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      Bad n G → (G.maxDegree : ℝ) ≤ A*Real.sqrt n →
      ∀ (J : SimpleGraph (Fin n)) (B : ℕ), J ≤ G →
        8*(n:ℝ)*Real.sqrt n ≤ J.edgeFinset.card →
        Palette G J s B → (B:ℝ) ≤ (2*s+2:ℕ)*(A+1)*Real.sqrt n → False) :
    ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Bad n G →
      (G.maxDegree : ℝ) ≤ A*Real.sqrt n →
        ∃ R ≤ G, Book713.IsBookFree R s ∧
        (G.edgeFinset.card : ℝ) ≤ R.edgeFinset.card + 18*(n:ℝ)*Real.sqrt n := by
  intro A hA
  filter_upwards [hh A hA,eventually_ge_atTop (1:ℕ)] with n hi hn G hB hΔ
  rcases real_pack_or_prune (s:=s) G hn hA.le hΔ with ⟨J,B,hle,hen,⟨P⟩,hcap⟩ | h
  · exact (hi G hB hΔ J B hle hen P hcap).elim
  · exact h

end E713.Packing
