import Submission.Proof.Work1.PairMask
import Submission.Proof.Work1.PairPartition

/-! Pointwise and weighted f129 replacement; positivity is in the direction
of a lower bound on survival. Neither a sign nor a nonnegative value of the
*new or old polynomial* is assumed. -/
noncomputable section
open Finset Pass31
namespace PairTree1

/-- Only geometric conditions on selected pairs, no assumptions on `H` or `W`. -/
structure Geometry (s : State) (P Q : Finset ℕ) (D : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → ℕ) : Prop where
  passed : PassedPairs s P Q
  bounds : ∀ p ∈ P, ∀ q ∈ Q, q ≤ Z p q ∧ Z p q ≤ p ∧ (Z p q : ℝ)^2 ≤ D p q

/-- A natural level is coerced directly; only the prime endpoint is rounded. -/
abbrev root (X : ℕ) : State := ⟨(X : ℝ), ⌈Real.sqrt (X : ℝ)⌉₊, false⟩

theorem root_safe (X : ℕ) : Budget18.Safe (root X) := Budget18.safe_sqrt _ (Nat.cast_nonneg _)

/-- At the natural root the exact second edge test is the non-strict real
inequality `p*q³ ≤ X`. There is no `Nat.div` or floor in that comparison. -/
theorem root_eval_two (X : ℕ) (H : ℕ → Prop) :
    eval (root X) H = 1 - ∑ p ∈ below (root X).w, hit H p +
      ∑ p ∈ below (root X).w, ∑ q ∈ (below p).filter (fun q : ℕ => (p : ℝ)*(q : ℝ)^3 ≤ X),
        hit H p * hit H q * eval ⟨(X:ℝ)/((p:ℝ)*q),q,false⟩ H := by
  rw [eval_two, kids_eq_below (root_safe _) rfl]
  congr 1
  apply sum_congr rfl; intro p hp
  have cut : ((root X).child p).kids = (below p).filter fun q : ℕ => (p : ℝ)*(q : ℝ)^3 ≤ X := by
    ext q
    simp only [mem_kids, mem_filter, mem_below]
    change (q < p ∧ q.Prime ∧ (q:ℝ)^3 ≤ (X:ℝ)/p) ↔ _
    rw [le_div_iff₀ (Nat.cast_pos.mpr (mem_below.mp hp).2.pos), mul_comm ((q:ℝ)^3)]
    tauto
  simp only [cut, root, old_eq]

/-- Check the prefix directly from the two band tests at the large natural root. -/
theorem passed_at_root {X : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < Real.sqrt X) (hQ : ∀ q ∈ Q, q.Prime)
    (hpq : ∀ p ∈ P, ∀ q ∈ Q, q < p ∧ (p : ℝ)*(q : ℝ)^3 ≤ X) : PassedPairs (root X) P Q := by
  apply PassedPairs.mk'
  · rw [kids_eq_below (root_safe _) rfl]
    exact fun p hp => mem_below.mpr ⟨Nat.lt_ceil.mpr (hP p hp).2,(hP p hp).1⟩
  · intro p hp q hq
    refine mem_kids.mpr ⟨(hpq p hp q hq).1,hQ q hq,?_⟩
    change (q : ℝ)^3 ≤ (X : ℝ) / p
    exact (le_div_iff₀ (Nat.cast_pos.mpr (hP p hp).1.pos)).mpr (by simpa only [mul_comm] using (hpq p hp q hq).2)

/-- Nonnegative *differences from the true survivor* can be summed on a
subrectangle of the passed pairs. The input summands outside the rectangle
do not have to be evaluators of new trees. -/
private theorem pair_subset_le {s : State} {P Q : Finset ℕ} (h : PassedPairs s P Q)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ s.kids, ∀ q ∈ (s.child p).kids, 0 ≤ f p q) :
    (∑ p ∈ P, ∑ q ∈ Q, f p q) ≤ ∑ p ∈ s.kids, ∑ q ∈ (s.child p).kids, f p q := by
  by_cases hne : Q.Nonempty
  · obtain ⟨q₀,hq₀⟩ := hne
    have sub : P ⊆ s.kids := fun _ hp => (h.edges hp hq₀).1
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ (s.child p).kids, f p q := by
        apply sum_le_sum; intro p hp
        exact sum_le_sum_of_subset_of_nonneg (fun _ hq => (h.edges hp hq).2)
          (fun q hq _ => hf p (sub hp) q hq)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun p hp _ => sum_nonneg (hf p hp)
  · have he := not_nonempty_iff_eq_empty.mp hne
    simpa only [he, sum_empty, sum_const_zero] using sum_nonneg (s := s.kids)
      (fun p hp => sum_nonneg (hf p hp))

/-- Finite, actual two-marker replacement. `q` is erased in the new residual
pool, **not** from the prefix (which still requires hits at both `p` and `q`). -/
theorem pointwise_le {s : State} (hs : Budget18.Safe s) (hσ : s.σ = false)
    {P Q : Finset ℕ} {D : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → ℕ} (g : Geometry s P Q D Z) (H : ℕ → Prop) :
    (∑ l ∈ untouched s P Q, (-1 : ℝ)^l.length * hits H l) +
      (∑ p ∈ P, ∑ q ∈ Q, ∑ l ∈ tails (D p q) (Z p q) q,
        (-1 : ℝ)^l.length * hits H (p :: q :: l)) ≤ survive H s.w := by
  let a (p q : ℕ) := hit H p * hit H q
  let u (p q : ℕ) := a p q * eval (old s p q) H
  let v (p q : ℕ) := a p q * survive H q
  let new (p q : ℕ) := ∑ l ∈ tails (D p q) (Z p q) q, (-1 : ℝ)^l.length * hits H (p :: q :: l)
  let b := 1 - ∑ p ∈ s.kids, hit H p
  let t := ∑ l ∈ untouched s P Q, (-1 : ℝ)^l.length * hits H l
  have ha (p q : ℕ) : 0 ≤ a p q := mul_nonneg (hit_nonneg ..) (hit_nonneg ..)
  have hv : (∑ p ∈ P, ∑ q ∈ Q, new p q) ≤ ∑ p ∈ P, ∑ q ∈ Q, v p q := by
    refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
    have hh := g.bounds p hp q hq
    have pr := (mem_kids.mp (g.passed.edges hp hq).2).2.1
    calc
      new p q = a p q * ∑ l ∈ tails (D p q) (Z p q) q, (-1 : ℝ)^l.length * hits H l := by
        rw [mul_sum]; apply sum_congr rfl; intro l _; simp only [hits_cons, a]; ring
      _ ≤ v p q := mul_le_mul_of_nonneg_left (masked_le hh.2.2 pr hh.1 H) (ha p q)
  have hgap := pair_subset_le g.passed (fun p q => v p q - u p q) fun p hp q hq =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (eval_old_le hσ hp hq H) (ha p q))
  simp only [sum_sub_distrib] at hgap
  have hsplit : eval s H = t + ∑ p ∈ P, ∑ q ∈ Q, u p q := split_eval g.passed H
  have hexp : eval s H = b + ∑ p ∈ s.kids, ∑ q ∈ (s.child p).kids, u p q := eval_two s H
  have htrue : b + ∑ p ∈ s.kids, ∑ q ∈ (s.child p).kids, v p q ≤ survive H s.w := passed_two_le hs hσ H
  change t + (∑ p ∈ P, ∑ q ∈ Q, new p q) ≤ _
  linarith only [hv,hgap,hsplit,hexp,htrue]

/-- Actual weighted row: a list specifies a conjunction of hits, not its
independent expectation. `ι` may be any type of sites. -/
def row {ι : Type*} (I : Finset ι) (W : ι → ℝ) (H : ι → ℕ → Prop) (l : List ℕ) : ℝ :=
  ∑ n ∈ I, W n * hits (H n) l

private def agg {ι : Type*} (I : Finset ι) (W f : ι → ℝ) : ℝ := ∑ n ∈ I, W n * f n

private theorem agg_sum {ι κ : Type*} (I : Finset ι) (W : ι → ℝ) (S : Finset κ)
    (f : κ → ι → ℝ) : agg I W (fun n => ∑ k ∈ S, f k n) = ∑ k ∈ S, agg I W (f k) := by
  simp only [agg, mul_sum]; exact sum_comm

private theorem agg_add {ι : Type*} (I : Finset ι) (W f g : ι → ℝ) :
    agg I W (fun n => f n + g n) = agg I W f + agg I W g := by simp only [agg, mul_add, sum_add_distrib]

private theorem agg_row {ι : Type*} (I : Finset ι) (W : ι → ℝ) (H : ι → ℕ → Prop)
    (c : ℝ) (l : List ℕ) : agg I W (fun n => c * hits (H n) l) = c * row I W H l := by
  simp only [agg, row, mul_sum, mul_left_comm _ c]

/-- Weighted replacement, with all site sums commuted *before* any estimate. -/
theorem weighted_le {s : State} (hs : Budget18.Safe s) (hσ : s.σ = false)
    {P Q : Finset ℕ} {D : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → ℕ} (g : Geometry s P Q D Z)
    {ι : Type*} (I : Finset ι) (W : ι → ℝ) (hW : ∀ n ∈ I, 0 ≤ W n) (H : ι → ℕ → Prop) :
    (∑ l ∈ untouched s P Q, (-1 : ℝ)^l.length * row I W H l) +
      (∑ p ∈ P, ∑ q ∈ Q, ∑ l ∈ tails (D p q) (Z p q) q,
        (-1 : ℝ)^l.length * row I W H (p :: q :: l)) ≤ ∑ n ∈ I, W n * survive (H n) s.w := by
  have h := sum_le_sum (s := I) fun n hn => mul_le_mul_of_nonneg_left (pointwise_le hs hσ g (H n)) (hW n hn)
  change agg I W _ ≤ _ at h
  simpa only [agg_add, agg_sum, agg_row] using h

end PairTree1
