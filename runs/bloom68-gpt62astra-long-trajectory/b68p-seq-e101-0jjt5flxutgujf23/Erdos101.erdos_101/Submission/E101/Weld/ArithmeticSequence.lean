import Submission.E101.Weld.ArithmeticFinish

/-! The crop can choose its own word in the menu. Along arbitrarily large
passing crops, a *single word* occurs cofinally. -/
namespace E101.Weld.Arithmetic
open Finset Filter
open scoped Classical
noncomputable section
variable {K : Type*}

/-- No interchange of `∀` and `∃` across primes or across gauges. The
infinite pigeonhole principle is used only *after* actual scalars have
been confined to a fixed finite menu. -/
theorem frequent_word (menu : Finset K) {pass : ℕ → Prop} (often : ∃ᶠ n in atTop, pass n)
    (a : ℕ → Fin 2 → Fin 2 → K) (mem : ∀ n, pass n → ∀ k j, a n k j ∈ menu) :
    ∃ word : Fin 2 → Fin 2 → K, (∀ k j, word k j ∈ menu) ∧ ∃ᶠ n in atTop, pass n ∧ a n = word := by
  let words := univ.image fun (b : Fin 2 → Fin 2 → ↥menu) i j => (b i j : K)
  have hit : ∃ᶠ n in atTop, ∃ b ∈ words, pass n ∧ a n = b := often.mono fun n hn =>
    ⟨a n,mem_image.mpr ⟨fun k j => ⟨_,mem n hn k j⟩,mem_univ _,rfl⟩,hn,rfl⟩
  obtain ⟨b,hb,h⟩ := words.frequently_exists.mp hit
  obtain ⟨c,_,rfl⟩ := mem_image.mp hb
  exact ⟨_,fun k j => (c k j).property,h⟩

end
end E101.Weld.Arithmetic
