import Submission.GraphBase
import Submission.ResampleBase

/-! Decoupling directed graph counts by an independent random cut. -/
namespace Erdos66
open Finset Real Filter
noncomputable section

variable {V : Type}

/-- Count only edges directed from the true side to the false side. -/
private def cutSum (s : Finset V) (g : V → V → ℕ) (x : V → ℝ) (c : V → Bool) : ℝ :=
  quadSum (s.filter fun i ↦ c i = true) (s.filter fun j ↦ c j = false) g x

private lemma cutSum_eq (s : Finset V) (g : V → V → ℕ) (x : V → ℝ) (c : V → Bool) :
    cutSum s g x c = ∑ i ∈ s, ∑ j ∈ s,
      if c i = true ∧ c j = false then (g i j : ℝ) * x i * x j else 0 := by
  simp only [cutSum, quadSum, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  cases c i <;> simp

private lemma cutSum_bounds {s : Finset V} (g : V → V → ℕ) {x : V → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (c : V → Bool) :
    cutSum s g x c ∈ Set.Icc 0 (quadSum s s g x) := by
  have hw (i : V) (hi : i ∈ s) (j : V) (hj : j ∈ s) : 0 ≤ (g i j : ℝ) * x i * x j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i hi)) (hx j hj)
  rw [cutSum_eq, quadSum]
  constructor
  · exact sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ ite_nonneg (hw i hi j hj) le_rfl
  · refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
    split
    · exact le_rfl
    · exact hw i hi j hj

/-- Resample the two distinct endpoints of a directed edge. -/
private lemma cut_term_avg {s : Finset V} {ν : Law (V → Bool)}
    (hc : ν.Indep s (Law.bern fun _ ↦ 1/2)) {i j : V} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (a : ℝ) :
    ν.avg (fun c ↦ if c i = true ∧ c j = false then a else 0) = a / 4 := by
  classical
  have half (k : V) (f : Bool → ℝ) :
      (Law.bern (fun _ ↦ 1/2) k).avg f = 1/2 * f false + 1/2 * f true := by
    rw [Law.bern_avg (by norm_num)]
    ring
  rw [hc i hi, hc j hj]
  simp only [half, Function.update_of_ne hij.symm, Function.update_self]
  simp
  ring

private lemma cutSum_avg {s : Finset V} {ν : Law (V → Bool)}
    (hc : ν.Indep s (Law.bern fun _ ↦ 1/2)) {g : V → V → ℕ}
    (hg : ∀ i ∈ s, g i i = 0) (x : V → ℝ) :
    ν.avg (fun c ↦ cutSum s g x c) = quadSum s s g x / 4 := by
  simp only [cutSum_eq, Law.avg_sum, quadSum, sum_div]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  by_cases hij : i = j
  · subst j
    simp [hg i hi]
  · exact cut_term_avg hc hi hj hij _

private lemma abs_sub_avg_le {Ω : Type} (ν : Law Ω) (F G : Ω → ℝ) :
    |ν.avg F - ν.avg G| ≤ ν.avg (fun c ↦ |F c - G c|) := by
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add, ← ν.avg_add] <;>
    refine ν.avg_mono fun c ↦ sub_le_iff_le_add.mp ?_
  · exact le_abs_self _
  · rw [abs_sub_comm]
    exact le_abs_self _

/-- If the full masses are far apart, their cuts are far apart with probability
bounded below uniformly in the masses and the scale. -/
private lemma cut_prob_lower {Ω : Type} (ν : Law Ω) {F G : Ω → ℝ} {X m ε b U : ℝ}
    (hε : 0 < ε) (hU : 0 < U) (hb : 0 ≤ b)
    (hF : ∀ c, F c ∈ Set.Icc 0 X) (hG : ∀ c, G c ∈ Set.Icc 0 m)
    (aF : ν.avg F = X / 4) (aG : ν.avg G = m / 4)
    (hm : m ≤ U*b) (hx : ε*b < |X - m|) :
    ε / (8 * (2*U + ε)) ≤ ν.prob (fun c ↦ ε*b/8 < |F c - G c|) := by
  let P (c : Ω) := ε*b/8 < |F c - G c|
  have lower : |X - m| / 4 ≤ ν.avg (fun c ↦ |F c - G c|) := by
    have h := abs_sub_avg_le ν F G
    rwa [aF, aG, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  have upper : ν.avg (fun c ↦ |F c - G c|) ≤ ε*b/8 + ν.prob P * (X + m) := by
    rw [Law.prob, ← ν.avg_mul, ← ν.avg_const (ε*b/8), ← ν.avg_add]
    refine ν.avg_mono fun c ↦ ?_
    split
    · rw [one_mul]
      refine le_add_of_nonneg_of_le (by positivity) ((abs_sub _ _).trans ?_)
      rw [abs_of_nonneg (hF c).1, abs_of_nonneg (hG c).1]
      exact add_le_add (hF c).2 (hG c).2
    · rename_i hn
      rw [zero_mul, add_zero]
      exact le_of_not_gt hn
  have h₁ : |X - m| ≤ 8 * ν.prob P * (X + m) := by
    linear_combination 8 * (lower.trans upper) + hx.le
  have h₂ : ε * (X + m) ≤ (2*U + ε) * |X - m| := by
    linear_combination ε * le_abs_self (X - m) + 2*ε * hm + 2*U * hx.le
  have hp := ν.prob_nonneg P
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (lt_of_le_of_lt (by positivity) hx)
  linear_combination ε * h₁ + (8 * ν.prob P) * h₂

/-- Compare a bad event to a family of events by averaging in the two orders. -/
private lemma prob_via_cuts {Ω C : Type} (μ : Law Ω) (ν : Law C)
    (P : Ω → Prop) (Q : Ω → C → Prop) {d e : ℝ}
    (hω : ∀ ω, P ω → d ≤ ν.prob (Q ω))
    (hc : ∀ c, μ.prob (fun ω ↦ Q ω c) ≤ e) : μ.prob P * d ≤ e := by
  classical
  calc
    _ ≤ μ.avg (fun ω ↦ ν.prob (Q ω)) := by
      rw [Law.prob, ← μ.avg_mul]
      refine μ.avg_mono fun ω ↦ ?_
      split
      · rw [one_mul]
        exact hω ω ‹_›
      · rw [zero_mul]
        exact ν.prob_nonneg _
    _ = ν.avg (fun c ↦ μ.prob fun ω ↦ Q ω c) :=
      μ.avg_comm ν (fun ω c ↦ if Q ω c then 1 else 0)
    _ ≤ e := by
      rw [← ν.avg_const e]
      exact ν.avg_mono hc

private lemma graphOK_restrict {b W : ℕ} {β : ℝ} {s t L R : Finset V}
    {p : V → ℝ} {g : V → V → ℕ} (h : GraphOK b β W s t p g) (hL : L ⊆ s) (hR : R ⊆ t) :
    GraphOK b β W L R p g where
  sizeL := (Nat.cast_le.mpr (card_le_card hL)).trans h.sizeL
  sizeR := (Nat.cast_le.mpr (card_le_card hR)).trans h.sizeR
  probL i hi := h.probL i (hL hi)
  probR j hj := h.probR j (hR hj)
  weight i hi j hj := h.weight i (hL hi) j (hR hj)
  row i hi := (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hR))).trans (h.row i (hL hi))
  col j hj := (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hL))).trans (h.col j (hR hj))

/-- A tail bound for disjoint sides implies the induced graph bound. -/
theorem graph_of_bip (res : Law.Resample) (bip : BipTail) : GraphTail := by
  intro β ε Z U lam K W h
  -- One of the two exponential factors pays for the loss in the random cut.
  have small : ∀ᶠ b : ℕ in atTop, exp (-(Z*b)) ≤ ε / (8 * (2*U + ε)) := by
    have ht := tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop h.z (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hε := h.eps
    have hU := h.u
    exact ht.eventually_le_const (by positivity)
  filter_upwards [bip h, small] with b hb hsmall
  intro V μ s p g hi hG hg hm
  have hp : ∀ i ∈ s, 0 ≤ p i := fun i his ↦ (hG.probL i his).1
  obtain ⟨ρ, hind, _⟩ := res s (Law.bern fun _ ↦ 1/2)
  let ν := ρ (fun _ ↦ false)
  have hc : ν.Indep s (Law.bern fun _ ↦ 1/2) := hind _
  let Q (ω c : V → Bool) := ε*b/8 < |cutSum s g (draw ω) c - cutSum s g p c|
  refine le_of_mul_le_mul_right ?_ (exp_pos (-(Z*b)))
  rw [← exp_add, show -(Z*b) + -(Z*b) = -(2*Z*b) by ring]
  refine prob_via_cuts μ ν _ Q ?_ ?_
  · intro ω hω
    have hx : ∀ i ∈ s, 0 ≤ draw ω i := fun _ _ ↦ ite_nonneg zero_le_one le_rfl
    exact hsmall.trans (cut_prob_lower ν h.eps h.u (Nat.cast_nonneg b)
      (cutSum_bounds g hx) (cutSum_bounds g hp) (cutSum_avg hc hg _) (cutSum_avg hc hg _) hm hω)
  · intro c
    let L := s.filter fun i ↦ c i = true
    let R := s.filter fun j ↦ c j = false
    have hL : L ⊆ s := filter_subset ..
    have hR : R ⊆ s := filter_subset ..
    have hd : Disjoint L R := by
      refine disjoint_left.mpr fun i hil hir ↦ ?_
      exact (by decide : true ≠ false) ((mem_filter.mp hil).2.symm.trans (mem_filter.mp hir).2)
    exact hb μ L R p g hd (hi.mono hL) (hi.mono hR) (graphOK_restrict hG hL hR)
      ((cutSum_bounds g hp c).2.trans hm)

end
end Erdos66
