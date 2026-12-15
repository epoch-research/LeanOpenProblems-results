import Submission.Erdos647Bound.Core

/-! Explicit divisor witnesses for the finitely many sieve exceptions. -/
open scoped ArithmeticFunction.sigma
open ArithmeticFunction
namespace Erdos647Bound.Exceptions
open Erdos647Bound
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem bad_9 : ¬ Good24 (M*9) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*9-5) := by
    let S : Finset ℕ := {1, 5, 37, 47, 185, 235, 373, 1739}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*9-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*9-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_53 : ¬ Good24 (M*53) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*53-5) := by
    let S : Finset ℕ := {1, 5, 17, 25, 85, 425, 44939, 224695}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*53-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*53-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_536 : ¬ Good24 (M*536) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*536-5) := by
    let S : Finset ℕ := {1, 5, 19, 95, 2033189, 10165945, 38630591, 193152955}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*536-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*536-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_1870 : ¬ Good24 (M*1870) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*1870-5) := by
    let S : Finset ℕ := {1, 5, 31, 155, 4347569, 21737845, 134774639, 673873195}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*1870-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*1870-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_3937 : ¬ Good24 (M*3937) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*3937-5) := by
    let S : Finset ℕ := {1, 5, 19, 95, 14934077, 74670385, 283747463, 1418737315}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*3937-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*3937-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_3942 : ¬ Good24 (M*3942) := by
  intro h
  have hgood := h 8 (by decide) (by decide)
  have hlarge : 11 ≤ σ 0 (M*3942-8) := by
    let S : Finset ℕ := {1, 2, 4, 8, 4943, 9886, 19772, 35923, 39544, 71846, 143692}
    have hcard : S.card = 11 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*3942-8 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*3942-8) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_5642 : ¬ Good24 (M*5642) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*5642-5) := by
    let S : Finset ℕ := {1, 5, 10501, 38723, 52505, 193615, 406630223, 2033151115}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*5642-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*5642-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_7053 : ¬ Good24 (M*7053) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*7053-5) := by
    let S : Finset ℕ := {1, 5, 19, 25, 95, 475, 499, 2495}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*7053-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*7053-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_9328 : ¬ Good24 (M*9328) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*9328-5) := by
    let S : Finset ℕ := {1, 5, 25, 409, 547, 601, 2045, 2735}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*9328-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*9328-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_9968 : ¬ Good24 (M*9968) := by
  intro h
  have hgood := h 8 (by decide) (by decide)
  have hlarge : 11 ≤ σ 0 (M*9968-8) := by
    let S : Finset ℕ := {1, 2, 4, 8, 4099, 8198, 16396, 32792, 109541, 219082, 438164}
    have hcard : S.card = 11 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*9968-8 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*9968-8) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_12450 : ¬ Good24 (M*12450) := by
  intro h
  have hgood := h 8 (by decide) (by decide)
  have hlarge : 11 ≤ σ 0 (M*12450-8) := by
    let S : Finset ℕ := {1, 2, 4, 8, 2903, 5806, 11612, 23224, 193183, 386366, 772732}
    have hcard : S.card = 11 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*12450-8 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*12450-8) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_12508 : ¬ Good24 (M*12508) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*12508-5) := by
    let S : Finset ℕ := {1, 5, 25, 125, 3931, 9173, 19655, 45865}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*12508-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*12508-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_16058 : ¬ Good24 (M*16058) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*16058-5) := by
    let S : Finset ℕ := {1, 5, 25, 125, 577, 2885, 14425, 72125}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*16058-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*16058-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_17047 : ¬ Good24 (M*17047) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*17047-5) := by
    let S : Finset ℕ := {1, 5, 19, 95, 397, 1985, 7543, 37715}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*17047-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*17047-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_21512 : ¬ Good24 (M*21512) := by
  intro h
  have hgood := h 5 (by decide) (by decide)
  have hlarge : 8 ≤ σ 0 (M*21512-5) := by
    let S : Finset ℕ := {1, 5, 19, 95, 2617, 13085, 31181, 49723}
    have hcard : S.card = 8 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*21512-5 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*21512-5) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_24087 : ¬ Good24 (M*24087) := by
  intro h
  have hgood := h 8 (by decide) (by decide)
  have hlarge : 11 ≤ σ 0 (M*24087-8) := by
    let S : Finset ℕ := {1, 2, 4, 8, 16, 19, 38, 76, 152, 304, 28552603}
    have hcard : S.card = 11 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*24087-8 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*24087-8) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem bad_27037 : ¬ Good24 (M*27037) := by
  intro h
  have hgood := h 8 (by decide) (by decide)
  have hlarge : 11 ≤ σ 0 (M*27037-8) := by
    let S : Finset ℕ := {1, 2, 4, 8, 16, 32, 64, 128, 256, 397, 512}
    have hcard : S.card = 11 := by decide
    have hdvd : ∀ a ∈ S, a ∣ M*27037-8 := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [M]
    have hh := Erdos647More.sigma_ge_of_divisors (M*27037-8) S
      (by norm_num [M]) hdvd
    rw [hcard] at hh
    exact hh
  omega

theorem exception_bad (k : ℕ) (hk : k ∈ exceptions) :
    ¬ Good24 (M*k) := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad_9
  · exact bad_53
  · exact bad_536
  · exact bad_1870
  · exact bad_3937
  · exact bad_3942
  · exact bad_5642
  · exact bad_7053
  · exact bad_9328
  · exact bad_9968
  · exact bad_12450
  · exact bad_12508
  · exact bad_16058
  · exact bad_17047
  · exact bad_21512
  · exact bad_24087
  · exact bad_27037

#print axioms exception_bad
end Erdos647Bound.Exceptions
