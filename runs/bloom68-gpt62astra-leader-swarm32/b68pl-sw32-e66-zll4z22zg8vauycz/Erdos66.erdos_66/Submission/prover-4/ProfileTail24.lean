import Submission.GlobalBernoulli24
import Submission.NestedTilt7

/-! Global profile probability wrappers for signed concentration and rare-event upper
bounds. The row cutoff is chosen from the entropy budget `B` by `r*L/W ≥ B+log I+1`. -/
noncomputable section
open Finset
namespace Erdos66.Bern

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem prob_or_le {p : K → ℝ} (hp : Valid p) (P Q : (K → Bool) → Prop) :
    prob p (fun z => P z ∨ Q z) ≤ prob p P + prob p Q := by
  classical
  unfold prob; rw [← ave_add]; refine ave_mono hp (fun z => ?_)
  by_cases h : P z <;> by_cases h' : Q z <;> simp [h, h']

/-- Bound the exceptional row term by a single exponential, independently of the test
parameter used in the main Chernoff estimate. `cardUB` need not be log of the exact
cardinality (thus it works even if the vertex class is empty). -/
theorem row_cutoff {W R L r B cardUB : ℝ} (hW : 0 < W) (hr : 0 < r)
    (hR : R ≤ W * Real.exp (-r)) (hcard : (Fintype.card I : ℝ) ≤ Real.exp cardUB)
    (hcut : B + cardUB + 1 ≤ r * L / W) :
    (Fintype.card I : ℝ) * Real.exp (psi W (r/W)*R - (r/W)*L) ≤ Real.exp (-B) := by
  have hp : 0 ≤ psi W (r/W) := psi_nonneg hW.le (div_nonneg hr.le hW.le)
  have hps : psi W (r/W) * R ≤ 1 := by
    calc
      _ ≤ psi W (r/W)*(W*Real.exp (-r)) := mul_le_mul_of_nonneg_left hR hp
      _ = 1-Real.exp (-r) := by
        unfold psi; field_simp [hW.ne']; rw [Real.exp_neg]; field_simp
      _ ≤ 1 := by linarith [Real.exp_pos (-r)]
  calc
    _ ≤ Real.exp cardUB * Real.exp (psi W (r/W)*R - r/W*L) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp, div_mul_eq_mul_div]; linarith

/-- Put the two graph classes at injective, mutually disjoint addresses in the global
mask table and clip the rows. The last hypothesis is a *numerical* inequality for
nested `psi`, to be supplied by e.g. the good/bad packet bound independently of the
address maps and profile. -/
theorem global_tail_signed {p : K → ℝ} {f : I → K} {g : J → K} {w : I → J → ℝ}
    (hp : Valid p) (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ i j, f i ≠ g j)
    {W C L R r B cardUB : ℝ} (hW : 0 < W) (hC : 0 < C) (hL : 0 < L)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ W)
    (hc : ∀ j, col (p ∘ f) w j ≤ C) (hr : ∀ i, mean (p ∘ g) (w i) ≤ R)
    (hr' : 0 < r) (hR : R ≤ W * Real.exp (-r))
    (hcard : (Fintype.card I : ℝ) ≤ Real.exp cardUB) (hcut : B + cardUB + 1 ≤ r * L / W)
    {s t : ℝ} (htest : psi C (psi L s) * mean (p ∘ g) (col (p ∘ f) w) - s*t ≤ -B) :
    prob p (fun z => s*t ≤ s*edgeScore w (z ∘ f) (z ∘ g)) ≤ 2 * Real.exp (-B) := by
  have hf' : Valid (p ∘ f) := fun i => hp (f i)
  have hg' : Valid (p ∘ g) := fun j => hp (g j)
  rw [prob_subtables p f g hf hg hd (fun x y => s*t ≤ s*edgeScore w x y)]
  refine (bipartite_tail hf' hg' hW hC hL hw hc hr (div_pos hr' hW) s t).trans ?_
  rw [two_mul]; exact add_le_add (row_cutoff hW hr' hR hcard hcut) (Real.exp_le_exp.2 htest)

/-- Deterministic inputs to the concentration step. All geometric estimates for a
profile enter only here (expected row/column mass, edge bound, log left-cardinality).
`B` is the desired positive tail exponent, even when analyzing very rare large tails. -/
structure GraphControl (p : K → ℝ) (f : I → K) (g : J → K) (w : I → J → ℝ)
    (W C L R r B cardUB : ℝ) : Prop where
  hp : Valid p
  hf : Function.Injective f
  hg : Function.Injective g
  hd : ∀ i j, f i ≠ g j
  hW : 0 < W
  hC : 0 < C
  hL : 0 < L
  hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ W
  hc : ∀ j, col (p ∘ f) w j ≤ C
  hr : ∀ i, mean (p ∘ g) (w i) ≤ R
  hr' : 0 < r
  hR : R ≤ W * Real.exp (-r)
  hcard : (Fintype.card I : ℝ) ≤ Real.exp cardUB
  hcut : B + cardUB + 1 ≤ r * L / W

variable {p : K → ℝ} {f : I → K} {g : J → K} {w : I → J → ℝ}
  {W C L R r B cardUB : ℝ} (G : GraphControl p f g w W C L R r B cardUB)
include G

/-- Probability bound for one side of the profile (test `s` may have either sign). -/
theorem GraphControl.signed {s t : ℝ}
    (h : psi C (psi L s) * mean (p ∘ g) (col (p ∘ f) w) - s*t ≤ -B) :
    prob p (fun z => s*t ≤ s*edgeScore w (z ∘ f) (z ∘ g)) ≤ 2 * Real.exp (-B) :=
  global_tail_signed G.hp G.hf G.hg G.hd G.hW G.hC G.hL G.hw G.hc G.hr G.hr'
    G.hR G.hcard G.hcut h

/-- Upper tail (rare bad edges / remote sums). -/
theorem GraphControl.upper {s t : ℝ} (hs : 0 ≤ s)
    (h : psi C (psi L s) * mean (p ∘ g) (col (p ∘ f) w) - s*t ≤ -B) :
    prob p (fun z => t ≤ edgeScore w (z ∘ f) (z ∘ g)) ≤ 2 * Real.exp (-B) :=
  (prob_mono G.hp (fun _ ht => mul_le_mul_of_nonneg_left ht hs)).trans (G.signed h)

/-- Lower tail (the test is supplied as a nonnegative magnitude). -/
theorem GraphControl.lower {s t : ℝ} (hs : 0 ≤ s)
    (h : psi C (psi L (-s)) * mean (p ∘ g) (col (p ∘ f) w) - (-s)*t ≤ -B) :
    prob p (fun z => edgeScore w (z ∘ f) (z ∘ g) ≤ t) ≤ 2 * Real.exp (-B) :=
  (prob_mono G.hp (fun _ ht => mul_le_mul_of_nonpos_left ht (neg_nonpos.2 hs))).trans (G.signed h)

/-- Two-sided near-good packet tail, where `a` is a possibly approximate central mean.
The same base `p` is used for every target profile in a union bound. -/
theorem GraphControl.around {s s' a δ : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hu : psi C (psi L s) * mean (p ∘ g) (col (p ∘ f) w) - s * (a+δ) ≤ -B)
    (hl : psi C (psi L (-s')) * mean (p ∘ g) (col (p ∘ f) w) - (-s') * (a-δ) ≤ -B) :
    prob p (fun z => δ ≤ |edgeScore w (z ∘ f) (z ∘ g) - a|) ≤ 4 * Real.exp (-B) := by
  have H (z : K → Bool) (h : δ ≤ |edgeScore w (z ∘ f) (z ∘ g) - a|) :
      (a+δ ≤ edgeScore w (z ∘ f) (z ∘ g)) ∨ (edgeScore w (z ∘ f) (z ∘ g) ≤ a-δ) := by
    rw [abs_eq_max_neg, le_max_iff] at h; rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ((prob_mono G.hp H).trans (prob_or_le G.hp _ _)).trans ?_
  have := G.upper hs hu
  have := G.lower hs' hl
  linarith

omit G in
/-- `psi` in the product probability module agrees with the normalization in the
numerical tilt module (arguments of the real product were interchanged). -/
theorem psi_eq_cumulant (u v : ℝ) : psi u v = Erdos66.Slots.Psi u v := by
  simp [psi, Erdos66.Slots.Psi, mul_comm]

omit [Fintype K] in
/-- The unsigned reference mean in the nested bound. -/
theorem GraphControl.mean_nonneg : 0 ≤ mean (p ∘ g) (col (p ∘ f) w) :=
  sum_nonneg fun j _ => mul_nonneg (G.hp (g j)).1
    (sum_nonneg fun i _ => mul_nonneg (G.hp (f i)).1 (G.hw i j).1)

/-- Per-profile GOOD estimate: the tolerance is `ε*T`, not `ε*μ` (some slices have
small mean). The target power `B` can be much smaller than the gaussian exponent so
that a bounded row cutoff can pay the key-table cardinality cost. -/
theorem GraphControl.moderate {ε T : ℝ} (hCL : C ≤ L)
    (hT : mean (p ∘ g) (col (p ∘ f) w) ≤ T) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hB : B ≤ ε^2*T/(20*L)) :
    prob p (fun z => ε*T ≤ |edgeScore w (z ∘ f) (z ∘ g) - mean (p ∘ g) (col (p ∘ f) w)|)
      ≤ 4 * Real.exp (-B) := by
  have hs : 0 ≤ ε / (10*L) := div_nonneg hε (by have := G.hL; positivity)
  apply G.around hs hs <;> simp only [psi_eq_cumulant]
  · refine (Erdos66.Slots.psi_nested_upper G.hC hCL G.mean_nonneg hT hε hε').trans ?_
    simpa [neg_div] using neg_le_neg hB
  · refine (Erdos66.Slots.psi_nested_lower G.hC hCL G.mean_nonneg hT hε hε').trans ?_
    simpa [neg_div] using neg_le_neg hB

/-- Per-target LARGE upper tail: use an upper bound `m` on the mean, not the mean itself.
This is useful for remote/bad cells with very small or vanishing expected weight. -/
theorem GraphControl.rare {m t : ℝ} (hm : 0 < m) (hm' : mean (p ∘ g) (col (p ∘ f) w) ≤ m)
    (hmt : m ≤ t) (htiny : C*t ≤ L*m) (hB : B ≤ (t/L)*(Real.log (t/m)-2)) :
    prob p (fun z => t ≤ edgeScore w (z ∘ f) (z ∘ g)) ≤ 2 * Real.exp (-B) := by
  have hs : 0 ≤ Real.log (t/m)/L :=
    div_nonneg (Real.log_nonneg <| (one_le_div hm).2 hmt) G.hL.le
  apply G.upper hs; simp only [psi_eq_cumulant]
  refine (Erdos66.Slots.psi_nested_rare G.hC G.hL hm G.mean_nonneg hm' hmt htiny).trans ?_
  linarith

end Erdos66.Bern
