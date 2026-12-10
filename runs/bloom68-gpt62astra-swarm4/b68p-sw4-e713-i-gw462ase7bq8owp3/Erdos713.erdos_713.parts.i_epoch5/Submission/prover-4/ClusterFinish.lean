import Submission.ClusterCandidates
import Submission.ClusterEnd

/-! # Finite extraction at the critical capacity 28

First fix the accuracy of the auxiliary clique capture (`endTax`). Its degree cap `L`
may be arbitrarily large; we request a *finer* oversized-codegree estimate at scale
`min endTau (endTax * endLocal L)` only after `L` is fixed. Thus there is no cyclic
choice of error thresholds. All mass estimates are before deletion of the macro cover.
-/

open Finset SimpleGraph
namespace E713.Cluster

set_option exponentiation.threshold 4096

abbrev endTau : ℝ := 1e-2000
abbrev endTax : ℝ := 1e-406
noncomputable def endLocal (L : ℕ) : ℝ :=
  endZeta^2 / (4 * ((2^(L+1) : ℕ) : ℝ)^4)

theorem endLocal_pos (L : ℕ) : 0 < endLocal L := by
  unfold endLocal
  positivity

/-- Order cutoff in degree units. Both entries depend only on a fixed capture.
The second controls the diagonal correction in the upper bound on the intersection
of two different candidate books. -/
noncomputable def endScale (L : ℕ) : ℝ := max (1 / endTau) (1 / endLocal L)

noncomputable def endHigh (L : ℕ) : ℝ := min endTau (endTax * endLocal L)

theorem endHigh_pos (L : ℕ) : 0 < endHigh L := lt_min (by norm_num [endTau])
  (mul_pos (by norm_num [endTax]) (endLocal_pos L))

variable {V : Type*} [Fintype V]

private theorem startMass (G : SimpleGraph V) {d : ℝ} (hd : 1 / endTau ≤ d)
    (h : (1 - endTau) * nV V * d ≤ volume G) :
    (1 - 3 * endTau) * nV V * d^2 ≤ degreeSqSum G - volume G := by
  have ht : 0 < endTau := by norm_num [endTau]
  have htd : 1 ≤ endTau*d := by simpa [mul_comm] using (div_le_iff₀ ht).mp hd
  have hd1 : 1 ≤ d := le_trans (by norm_num [endTau]) hd
  have hn : 0 ≤ nV V := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*d-1 by linarith)
  have h2 := dev_nonneg G d
  rw [dev_eq_degreeSqSum] at h2
  have h3 := mul_nonneg (mul_nonneg hn (zero_le_one.trans hd1)) (sub_nonneg.mpr htd)
  nlinarith only [h1,h2,h3,mul_nonneg (mul_nonneg ht.le hn) (zero_le_one.trans hd1)]

private theorem scale_sq (L : ℕ) {d : ℝ} (hd : endScale L ≤ d) :
    ((2^(L+1) : ℕ) : ℝ)^4 * (endLocal L*d^2 + (1+endZeta)*d) ≤ (endZeta*d)^2 := by
  have hz : endZeta ≤ 1 := by norm_num [endZeta]
  have hl := endLocal_pos L
  have hld : 1 / endLocal L ≤ d := (le_max_right _ _).trans hd
  have h1 := (div_le_iff₀ hl).mp hld
  have hd0 : 0 ≤ d := le_trans (div_nonneg zero_le_one hl.le) hld
  have hk : 0 < ((2^(L+1) : ℕ) : ℝ)^4 := by positivity
  have heq : 4 * ((2^(L+1) : ℕ) : ℝ)^4 * endLocal L = endZeta^2 := by
    unfold endLocal; field_simp
  calc
    _ ≤ ((2^(L+1) : ℕ) : ℝ)^4 * (4 * endLocal L * d^2) := by
      gcongr
      nlinarith only [mul_le_mul_of_nonneg_right h1 hd0, mul_le_mul_of_nonneg_right hz hd0,
        mul_nonneg hl.le (sq_nonneg d)]
    _ = (endZeta*d)^2 := by rw [mul_pow, ← heq]; ring

/-- If `J` captures almost all ordered wedges, the oversized-wedge mass can be made
small independently at the finer scale `endHigh L`, and `Z₀` contains all exceptions
to robustness for this `J`, there is a partition of almost every label into robust
28-bags whose common neighborhoods have the critical degree scale. -/
theorem extract_bags (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (rel : V → V → Prop) (Z₀ : Finset V) (L : ℕ) {d : ℝ}
    (hd : d = Real.sqrt (28 * nV V)) (hscale : endScale L ≤ d)
    (hvol : (1 - endTau) * nV V * d ≤ volume G)
    (hcapt : failMass G (fun S => ¬ (S : Set V).Pairwise J.Adj) ≤ endTax * nV V * d^2)
    (hhi : failMass G (fun S => 28 < S.card) ≤ endHigh L * nV V * d^2)
    (hZ : (Z₀.card : ℝ) ≤ endTax * nV V) (hL : J.maxDegree ≤ L)
    (hsafe : ∀ u ∉ Z₀, ∀ v ∉ Z₀, J.Adj u v → rel u v) :
    ∃ B : Bags G 28 rel, dev G d ≤ 4 * endTau * nV V * d^2 ∧
      (1-4*endZeta/endEta) * nV V ≤ (28:ℝ)*B.blocks.card ∧
      ∀ F ∈ B.blocks, (1-endEta)*d ≤ ((common G F).card : ℝ) ∧
        ∀ u ∈ F, (G.degree u : ℝ) ≤ (1+endZeta)*d := by
  classical
  have ht : 0 < endTau := by norm_num [endTau]
  have hz : 0 < endZeta := by norm_num [endZeta]
  have hn : 0 ≤ nV V := Nat.cast_nonneg _
  have hdτ : 1 / endTau ≤ d := (le_max_left _ _).trans hscale
  have hd0 : 0 < d := (div_pos zero_lt_one ht).trans_le hdτ
  have hhτ := hhi.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left endTau (endTax*endLocal L)) hn) (sq_nonneg d)
  have hhv := hhi.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right endTau (endTax*endLocal L)) hn) (sq_nonneg d)
  obtain ⟨hdev,hlo⟩ := near_cap_moment_bounds G (t := 28) hd ht (by norm_num [endTau]) hdτ hvol hhτ
  let Z₁ := univ.filter fun u : V => (1+endZeta)*d < G.degree u
  let Z₂ := univ.filter fun u : V => endLocal L*d^2 < localFail G (fun S => 28 < S.card) u
  let Z := (Z₀ ∪ Z₁) ∪ Z₂
  have hc1 : (Z₁.card : ℝ) ≤ endTax*nV V := by
    have h := card_degree_outliers_le G Z₁ hd0 hz hdev (fun u hu => by
      have hx := (mem_filter.mp hu).2
      exact le_trans (by linarith only [hx]) (le_abs_self _))
    exact h.trans <| mul_le_mul_of_nonneg_right (by norm_num [endTau,endTax,endZeta]) hn
  have hc2 : (Z₂.card : ℝ) ≤ endTax*nV V := by
    have h := card_localFail_outliers_le G (fun S => 28 < S.card) Z₂ hd0 (endLocal_pos L)
      hhv (fun u hu => (mem_filter.mp hu).2.le)
    simpa only [mul_div_cancel_right₀ endTax (endLocal_pos L).ne'] using h
  have hcZ : (Z.card : ℝ) ≤ (3*endTax)*nV V := by
    have h' : Z.card ≤ Z₀.card + Z₁.card + Z₂.card := (card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _)
    have h'' : (Z.card : ℝ) ≤ Z₀.card + (Z₁.card : ℝ) + Z₂.card := by exact_mod_cast h'
    linarith only [hZ,hc1,hc2,h'']
  have hsumZ := sum_degree_sq_on_le_of_small G Z hcZ hdev
  have hsize := startMass G hdτ hvol
  let N := nV V * d^2
  have habs : 0 ≤ N := mul_nonneg hn (sq_nonneg _)
  have hnum : 1 - endZeta ≤ (1 - 3*endTau) - 4*(27:ℝ)*endTau - endTau -
      endTax - 28*(2*(3*endTax) + 2*(4*endTau)) := by norm_num [endTau,endTax,endZeta]
  have hbudget := mul_le_mul_of_nonneg_right hnum habs
  have hsafe' : ∀ u ∉ Z, ∀ v ∉ Z, J.Adj u v → rel u v := by
    intro u hu v hv; exact hsafe u (fun h => hu (mem_union_left _ (mem_union_left _ h))) v
      (fun h => hv (mem_union_left _ (mem_union_left _ h)))
  obtain ⟨B,-,hc,hb⟩ := pack_cleanCandidates G J 28 rel Z hd0 hz.le (by norm_num [endEta])
    (show 2*endEta+2*endZeta<1 by norm_num [endEta,endZeta])
    (fun u => (J.degree_le_maxDegree u).trans hL) hsafe' hlo hhτ hcapt
    (by change (1-endZeta)*nV V*d^2 ≤ degreeSqSum G-volume G-4*27*endTau*nV V*d^2-endTau*nV V*d^2-endTax*nV V*d^2-28*(∑ u ∈ Z, (G.degree u : ℝ)^2)
        dsimp only [N] at hbudget
        nlinarith only [hbudget,hsize,hsumZ])
    (fun u hu => le_of_not_gt fun h => hu (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))))
    (fun u hu => le_of_not_gt fun h => hu (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    (scale_sq L hscale)
  exact ⟨B,hdev,hc,hb⟩

/-- Ready for the arithmetic contradiction via any supplied forbidden pattern. -/
theorem finish_capture (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (rel : V → V → Prop) (Z₀ : Finset V) (L k : ℕ) {d : ℝ}
    (hd : d = Real.sqrt (28 * nV V)) (hscale : endScale L ≤ d)
    (hvol : (1 - endTau) * nV V * d ≤ volume G)
    (hcapt : failMass G (fun S => ¬ (S : Set V).Pairwise J.Adj) ≤ endTax * nV V * d^2)
    (hhi : failMass G (fun S => 28 < S.card) ≤ endHigh L * nV V * d^2)
    (hZ : (Z₀.card : ℝ) ≤ endTax * nV V) (hL : J.maxDegree ≤ L)
    (hsafe : ∀ u ∉ Z₀, ∀ v ∉ Z₀, J.Adj u v → rel u v)
    (hq : 10^125 ≤ (2 : ℕ)^k) (hord : EndOrder (nV V) k) :
    ∃ m : ℕ, EndData G rel m k := by
  obtain ⟨B,hdev,hcov,hB⟩ := extract_bags G J rel Z₀ L hd hscale hvol hcapt hhi hZ hL hsafe
  exact ⟨_, B.end_contract_data k hd (by norm_num [endTau,endZeta]) hvol hdev hcov hB hq hord⟩

end E713.Cluster
