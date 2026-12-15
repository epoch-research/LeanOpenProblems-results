import Submission.DiagonalFree
import Mathlib

/-!
Finite combinatorial parts of the difference-of-squares upper bound in
`Erdos773DifferenceUpper.md`. This does not formalize its analytic estimates.
-/

namespace Erdos773Difference

def positiveDiffFiber (S : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (S.product S).filter (fun p => p.2 < p.1 ∧ p.1 - p.2 = n)

/-- Two equal positive differences in a four-distinct-free set must intersect. -/
theorem difference_intersect {S : Finset ℕ}
    (h4 : Erdos773Diagonal.FourDistinctFree (S : Set ℕ))
    {a b c d n : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hn : 0 < n) (hab : a = b + n) (hcd : c = d + n) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra h
  push Not at h
  have hsum : a + d = b + c := by omega
  exact h4 a ha d hd b hb c hc h.2.1 (by omega) h.1 (by omega)
    (by omega) h.2.2.1 hsum

/-- Three representations of a positive difference cannot all be distinct. -/
theorem three_differences_not_distinct {S : Finset ℕ}
    (h4 : Erdos773Diagonal.FourDistinctFree (S : Set ℕ))
    {a b c d e f n : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (he : e ∈ S) (hf : f ∈ S) (hn : 0 < n)
    (hab : a = b+n) (hcd : c = d+n) (hef : e = f+n)
    (h₁₂ : (a,b) ≠ (c,d)) (h₁₃ : (a,b) ≠ (e,f))
    (h₂₃ : (c,d) ≠ (e,f)) : False := by
  have hac : a ≠ c := by
    intro h; have hb' : b = d := by omega
    exact h₁₂ (Prod.ext h hb')
  have hbd : b ≠ d := by
    intro h; have ha' : a = c := by omega
    exact h₁₂ (Prod.ext ha' h)
  have hae : a ≠ e := by
    intro h; have hb' : b = f := by omega
    exact h₁₃ (Prod.ext h hb')
  have hbf : b ≠ f := by
    intro h; have ha' : a = e := by omega
    exact h₁₃ (Prod.ext ha' h)
  have hce : c ≠ e := by
    intro h; have hd' : d = f := by omega
    exact h₂₃ (Prod.ext h hd')
  have hdf : d ≠ f := by
    intro h; have hc' : c = e := by omega
    exact h₂₃ (Prod.ext hc' h)
  have h12 := difference_intersect h4 ha hb hc hd hn hab hcd
  have h13 := difference_intersect h4 ha hb he hf hn hab hef
  have h23 := difference_intersect h4 hc hd he hf hn hcd hef
  rcases h12 with h | h | h | h <;>
    rcases h13 with h' | h' | h' | h' <;>
    rcases h23 with h'' | h'' | h'' | h'' <;> omega

/-- At most two ordered representations of any positive difference. -/
theorem positiveDiffFiber_card_le_two (S : Finset ℕ) (n : ℕ)
    (hn : 0 < n) (h4 : Erdos773Diagonal.FourDistinctFree (S : Set ℕ)) :
    (positiveDiffFiber S n).card ≤ 2 := by
  classical
  by_contra h
  have h' : 2 < (positiveDiffFiber S n).card := by omega
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp h'
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := Finset.mem_filter.mp hp |>.imp Finset.mem_product.mp id
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := Finset.mem_filter.mp hq |>.imp Finset.mem_product.mp id
  obtain ⟨⟨hr1, hr2⟩, hr3⟩ := Finset.mem_filter.mp hr |>.imp Finset.mem_product.mp id
  have hp3' : p.1 = p.2 + n := by omega
  have hq3' : q.1 = q.2 + n := by omega
  have hr3' : r.1 = r.2 + n := by omega
  exact three_differences_not_distinct h4 hp1 hp2 hq1 hq2 hr1 hr2 hn
    hp3' hq3' hr3' hpq hpr hqr

/-- All ordered pairs with a positive difference. -/
def positivePairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S.product S).filter (fun p => p.2 < p.1)

/-- The finite weighted upper bound used by the difference method. -/
theorem weighted_positive_difference_bound (S U : Finset ℕ) (w : ℕ → ℝ)
    (h4 : Erdos773Diagonal.FourDistinctFree (S : Set ℕ))
    (hpos : ∀ n ∈ U, 0 < n)
    (hnonneg : ∀ n ∈ U, 0 ≤ w n)
    (hmaps : ∀ a ∈ S, ∀ b ∈ S, b < a → a-b ∈ U) :
    (∑ p ∈ positivePairs S, w (p.1-p.2)) ≤ 2 * ∑ n ∈ U, w n := by
  classical
  have hmap : ∀ p ∈ positivePairs S, p.1-p.2 ∈ U := by
    intro p hp
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    exact hmaps p.1 hp1 p.2 hp2 hlt
  have hregroup := Finset.sum_fiberwise_of_maps_to hmap (fun p => w (p.1-p.2))
  have hle : ∀ n ∈ U, (∑ p ∈ positiveDiffFiber S n, w (p.1-p.2)) ≤ 2*w n := by
    intro n hn
    have hfiber : (∑ p ∈ positiveDiffFiber S n, w (p.1-p.2)) =
        ((positiveDiffFiber S n).card : ℝ) * w n := by
      calc
        (∑ p ∈ positiveDiffFiber S n, w (p.1-p.2)) =
            ∑ _p ∈ positiveDiffFiber S n, w n := by
          apply Finset.sum_congr rfl
          intro p hp
          have hdiff := (Finset.mem_filter.mp hp).2.2
          rw [hdiff]
        _ = ((positiveDiffFiber S n).card : ℝ) * w n := by simp [nsmul_eq_mul]
    rw [hfiber]
    have hc : ((positiveDiffFiber S n).card : ℝ) ≤ 2 := by
      exact_mod_cast positiveDiffFiber_card_le_two S n (hpos n hn) h4
    exact mul_le_mul_of_nonneg_right hc (hnonneg n hn)
  calc
    (∑ p ∈ positivePairs S, w (p.1-p.2)) =
        ∑ n ∈ U, ∑ p ∈ positiveDiffFiber S n, w (p.1-p.2) := by
          simpa [positiveDiffFiber, positivePairs, Finset.filter_filter, and_assoc] using hregroup.symm
    _ ≤ ∑ n ∈ U, 2*w n := Finset.sum_le_sum hle
    _ = 2 * ∑ n ∈ U, w n := by rw [Finset.mul_sum]

/-- Cauchy--Schwarz for the class counts in the sign-orbit argument. -/
theorem class_count_cauchy {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ s, v i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (v i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v
  simpa [mul_comm] using h

/-- The two-representation bound is attained by squares: 25-1=49-25. -/
theorem sharp_example :
    Erdos773Diagonal.FourDistinctFree ({1,25,49} : Finset ℕ) ∧
      (positiveDiffFiber {1,25,49} 24).card = 2 := by
  constructor
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd heq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl <;> omega
  · decide

/-- Cauchy--Schwarz for an arbitrary finite classification of a set. -/
theorem class_pair_count {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (S : Finset α) (T : Finset ι) (f : α → ι) (hf : ∀ a ∈ S, f a ∈ T) :
    (S.card : ℝ)^2 ≤ (T.card : ℝ) *
      (((S.product S).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
  classical
  let c : ι → ℝ := fun i => ((S.filter (fun a => f a = i)).card : ℝ)
  let Q : Finset (α × α) := (S.product S).filter (fun p => f p.1 = f p.2)
  have hsum : (∑ i ∈ T, c i) = (S.card : ℝ) := by
    have h := Finset.sum_fiberwise_of_maps_to hf (fun _ => (1 : ℝ))
    simpa [c] using h
  have hmap : ∀ p ∈ Q, f p.1 ∈ T := by
    intro p hp
    have hm := (Finset.mem_filter.mp hp).1
    exact hf p.1 (Finset.mem_product.mp hm).1
  have hpair : (∑ i ∈ T, (c i)^2) = (Q.card : ℝ) := by
    have h := Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℝ))
    have heq : ∀ i, Q.filter (fun p => f p.1 = i) =
        (S.filter (fun a => f a = i)).product (S.filter (fun a => f a = i)) := by
      intro i
      apply Finset.ext
      intro p
      change (p ∈ ((S.product S).filter (fun p => f p.1 = f p.2)).filter
        (fun p => f p.1 = i)) ↔ p ∈
          (S.filter (fun a => f a = i)).product (S.filter (fun a => f a = i))
      constructor
      · intro hp
        obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
        apply Finset.mem_product.mpr
        exact ⟨Finset.mem_filter.mpr ⟨ha,hi⟩,
          Finset.mem_filter.mpr ⟨hb,he.symm.trans hi⟩⟩
      · intro hp
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
        obtain ⟨ha,hi⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb,hj⟩ := Finset.mem_filter.mp hb
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, hi.trans hj.symm⟩, hi⟩
    simp_rw [heq] at h
    simpa [c, Finset.card_product, pow_two] using h
  have hc := class_count_cauchy T c
  rw [hsum, hpair] at hc
  exact hc

end Erdos773Difference
