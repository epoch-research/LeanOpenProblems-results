import Submission.Cycle

/-!
# Averaging auxiliary statistics

For each vertex, several auxiliary observables ("tiers") can be used instead
of one. We only need a coarse bound on each separate second moment. The sharper
estimates on mixed moments are needed for *different* tiers only. In these
estimates one of the factors is a sum of the prime count and a tier statistic.
-/

open Filter Real Finset
open scoped Topology

namespace Erdos5.Sample

variable (S : Sample)

lemma corr_comm (f g : ℕ → ℝ) : S.corr f g = S.corr g f := by
  simp only [corr, mul_comm]

lemma corr_add_right (f g h : ℕ → ℝ) : S.corr f (fun n => g n + h n) =
    S.corr f g + S.corr f h := by
  simp only [corr, avg, mul_add, Finset.sum_add_distrib]

lemma corr_nonneg {f g : ℕ → ℝ} (hf : ∀ n ∈ S.rows, 0 ≤ f n) (hg : ∀ n ∈ S.rows, 0 ≤ g n) :
    0 ≤ S.corr f g := by
  exact sum_nonneg fun n hn => mul_nonneg (S.nonneg n hn) (mul_nonneg (hf n hn) (hg n hn))

lemma corr_upper {f g : ℕ → ℝ} {D : ℝ} (hf : S.corr f f ≤ D) (hg : S.corr g g ≤ D) :
    S.corr f g ≤ D := by
  have he : 2 * S.corr f g ≤ S.corr f f + S.corr g g := by
    unfold corr avg
    rw [Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun n hn => ?_)
    have h := mul_nonneg (S.nonneg n hn) (sq_nonneg (f n - g n))
    linarith
  linarith

noncomputable def mix (R : ℕ) (B : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ t ∈ range R, B t n) / R

lemma avg_mix_eq (R : ℕ) (B : ℕ → ℕ → ℝ) : S.avg (mix R B) =
    (∑ t ∈ range R, S.avg (B t)) / R := by
  unfold mix avg
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma avg_mix_ge {R : ℕ} (hR : 0 < R) (B : ℕ → ℕ → ℝ) {x : ℝ}
    (h : ∀ t < R, x ≤ S.avg (B t)) : x ≤ S.avg (mix R B) := by
  rw [S.avg_mix_eq, le_div_iff₀ (by positivity)]
  have hs := Finset.sum_le_sum (s := range R)
    (fun t ht => h t (Finset.mem_range.mp ht))
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm x] using hs

lemma corr_mix_right_eq (R : ℕ) (f : ℕ → ℝ) (B : ℕ → ℕ → ℝ) :
    S.corr f (mix R B) = (∑ t ∈ range R, S.corr f (B t)) / R := by
  unfold corr avg mix
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Only the terms with coinciding tier numbers require the coarse upper bound `D`. -/
lemma corr_mix_le {R : ℕ} (hR : 0 < R) (B B' : ℕ → ℕ → ℝ) {x D : ℝ} (hx : 0 ≤ x)
    (hd : ∀ t < R, S.corr (B t) (B' t) ≤ D)
    (ho : ∀ t < R, ∀ s < R, t ≠ s → S.corr (B t) (B' s) ≤ x) :
    S.corr (mix R B) (mix R B') ≤ x + D / R := by
  have hr : (0 : ℝ) < R := by positivity
  rw [S.corr_mix_right_eq, div_le_iff₀ hr]
  calc
    _ ≤ ∑ _ ∈ range R, (x + D / R) := by
      apply sum_le_sum
      intro s hs
      have hs' := mem_range.mp hs
      rw [S.corr_comm, S.corr_mix_right_eq, div_le_iff₀ hr]
      calc
        _ ≤ ∑ t ∈ range R, (x + if t = s then D else 0) := by
          apply sum_le_sum
          intro t ht
          rw [S.corr_comm]
          split
          · next he => subst t; exact (hd s hs').trans (by linarith)
          · next hne => simpa using ho t (mem_range.mp ht) s hs' hne
        _ = _ := by
          rw [Finset.sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Finset.sum_ite_eq',
            if_pos hs, add_mul, div_mul_cancel₀ _ hr.ne', mul_comm x]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma corr_center (f g : ℕ → ℝ) :
    S.corr (fun n => f n - 1) (fun n => g n - 1) =
      S.corr f g - S.avg f - S.avg g + S.avg (fun _ => 1) := by
  unfold corr avg
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Sufficient first and second moment estimates. The block counts `P i` are
normalized by reference masses. Each `B i t` is an auxiliary count for block
`i` and tier `t`. The strict inequality `t < s` in `upper` allows the size
ranges of the different tiers to be chosen very far apart. The tiers can
be signed: only a lower bound for their same-block overlap with primes is
needed, automatic for nonnegative tiers. -/
structure TierBounds (r R : ℕ) (P : ℕ → ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℝ) (η D : ℝ) : Prop where
  prob : S.avg (fun _ => 1) = 1
  hR : 0 < R
  hη : 0 ≤ η
  cyclic : B r = B 0
  positive : ∀ i ≤ r, ∀ n ∈ S.rows, 0 ≤ P i n
  overlap : ∀ i ≤ r, ∀ t < R, -η ≤ S.corr (B i t) (P i)
  mean : ∀ i ≤ r, ∀ t < R, 1 - η ≤ S.avg (B i t)
  second : ∀ i ≤ r, ∀ t < R, S.corr (B i t) (B i t) ≤ D
  upper : ∀ i ≤ r, ∀ j ≤ r, Nat.dist i j ≤ 1 → ∀ t < R, ∀ s < R, t < s →
    S.corr (B i t) (fun n => P j n + B j s n) ≤ 2 + η
  lower : ∀ i ≤ r, ∀ j ≤ r, Nat.dist i j = 1 → ∀ t < R,
    2 - η ≤ S.corr (P j) (fun n => P i n + B i t n)

variable {S} {r R : ℕ} {P : ℕ → ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℝ} {η D : ℝ}

namespace TierBounds

variable (H : S.TierBounds r R P B η D)

include H in
lemma corr_off {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (hij : Nat.dist i j = 1)
    {t s : ℕ} (ht : t < R) (hs : s < R) (hne : t ≠ s) :
    S.corr (B i t) (B j s) ≤ S.corr (P i) (P j) + 2 * η := by
  rcases hne.lt_or_gt with h | h
  · have hu := H.upper i hi j hj hij.le t ht s hs h
    have hl := H.lower i hi j hj hij t ht
    rw [S.corr_add_right] at hu hl
    rw [S.corr_comm (P j), S.corr_comm (P j)] at hl
    linarith
  · rw [Nat.dist_comm] at hij
    have hu := H.upper j hj i hi hij.le s hs t ht h
    have hl := H.lower j hj i hi hij s hs
    rw [S.corr_add_right, S.corr_comm (B j s), S.corr_comm (B j s)] at hu
    rw [S.corr_add_right] at hl
    linarith

include H in
lemma corr_same {i : ℕ} (hi : i ≤ r) {t s : ℕ} (ht : t < R) (hs : s < R) (hne : t ≠ s) :
    S.corr (B i t) (B i s) ≤ 2 + 2 * η := by
  have hl (a b : ℕ) (ha : a < R) (hb : b < R) (hab : a < b) :
      S.corr (B i a) (B i b) ≤ 2 + 2 * η := by
    have hu := H.upper i hi i hi (by simp) a ha b hb hab
    rw [S.corr_add_right] at hu
    linarith [H.overlap i hi a ha]
  rcases hne.lt_or_gt with h | h
  · exact hl t s ht hs h
  · rw [S.corr_comm]; exact hl s t hs ht h

include H in
/-- Tier-averaged proxies have small diagonal and satisfy the required
lower bound for the prime cross moment along each edge. -/
theorem proxies :
    ∃ u : ℕ → ℕ → ℝ, u r = u 0 ∧
      (∀ i ≤ r, S.corr (u i) (u i) ≤ 1 + (4 * η + D / R)) ∧
      (∀ i < r, 1 + S.corr (u i) (u (i+1)) - (4 * η + D / R) ≤
        S.corr (P i) (P (i+1))) := by
  have hm (i : ℕ) (hi : i ≤ r) := S.avg_mix_ge H.hR (B i) (H.mean i hi)
  have hη := H.hη
  refine ⟨fun i n => mix R (B i) n - 1, by dsimp only; rw [H.cyclic], ?_, ?_⟩
  · intro i hi
    rw [S.corr_center, H.prob]
    have h := S.corr_mix_le H.hR (B i) (B i) (show 0 ≤ 2 + 2 * η by linarith)
      (H.second i hi) (fun _ ht _ hs hne => H.corr_same hi ht hs hne)
    linarith [hm i hi]
  · intro i hi
    rw [S.corr_center, H.prob]
    have hn := S.corr_nonneg (H.positive i hi.le) (H.positive (i+1) hi)
    have hd (t : ℕ) (ht : t < R) := S.corr_upper (H.second i hi.le t ht)
      (H.second (i+1) hi t ht)
    have h := S.corr_mix_le H.hR (B i) (B (i+1))
      (show 0 ≤ S.corr (P i) (P (i+1)) + 2 * η by linarith) hd
      (fun _ ht _ hs hne => H.corr_off hi.le hi (by simp [Nat.dist]) ht hs hne)
    linarith [hm i hi.le, hm (i+1) hi]

end TierBounds
end Erdos5.Sample

namespace Erdos5

/-- A form of the criterion expressed with auxiliary statistics and no
assumption on the pair correlation of primes by itself. -/
theorem atScale_of_tiers {C ε X : ℝ} {S : Sample} {r R L : ℕ} {A : ℕ → Finset ℕ}
    {μ : ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℝ} {η D δ : ℝ}
    (hr : Odd r)
    (hscale : ∀ n ∈ S.rows, X ≤ n ∧ ((n + L : ℕ) : ℝ) ≤ 3 * X)
    (hinside : ∀ i ≤ r, ∀ a ∈ A i, a ≤ L)
    (hband : ∀ i < r, ∀ a ∈ A i, ∀ b ∈ A (i+1),
      a ≠ b ∧ |(Nat.dist a b : ℝ) / log X - C| < ε)
    (hpos : ∀ i ≤ r, 0 < μ i)
    (hsmall : (2 * (r : ℝ)^2 + 3) * δ < 1)
    (herror : 4 * η + D / R ≤ δ)
    (hstats : S.TierBounds r R (fun i n => blockCount (A i) n / μ i) B η D)
    (htriples : ∀ i < r, S.avg (fun n =>
        (blockCount (A i) n : ℝ) * (blockCount (A (i+1)) n : ℝ) *
          ((blockCount (Icc 0 L) n - 2 : ℕ) : ℝ)) ≤ μ i * μ (i+1) * δ) :
    AtScale C ε X := by
  obtain ⟨u, hu, hnorm, hp⟩ := hstats.proxies
  refine CycleEstimate.atScale ⟨L, S, r, hr, δ, hsmall, A, μ, u, hu, hscale,
    hinside, hband, hpos, fun i hi => (hnorm i hi).trans (by linarith), ?_, htriples⟩
  intro i hi
  have h₁ := hpos i hi.le
  have h₂ := hpos (i+1) hi
  refine (mul_le_mul_of_nonneg_left ((sub_le_sub_left herror _).trans (hp i hi))
    (mul_pos h₁ h₂).le).trans ?_
  unfold Sample.corr Sample.avg
  rw [Finset.mul_sum]
  refine le_of_eq (sum_congr rfl fun n _ => ?_)
  field_simp

end Erdos5
