import Submission.Book713.Defect

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Inverse-codegree counting, with a simultaneous charge for disagreement. -/
namespace Book713.EnergyAux
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def bit (P : Prop) [Decidable P] : ℝ := if P then 1 else 0
private lemma bit_nonneg (P : Prop) [Decidable P] : 0 ≤ bit P := by unfold bit; split <;> norm_num
private lemma bit_le (P : Prop) [Decidable P] : bit P ≤ 1 := by unfold bit; split <;> norm_num
private lemma bit_yes {P : Prop} [Decidable P] (h : P) : bit P = 1 := if_pos h
private lemma bit_no {P : Prop} [Decidable P] (h : ¬P) : bit P = 0 := if_neg h

noncomputable def ds (f : V → V → ℝ) : ℝ := ∑ y, ∑ p ∈ G.neighborFinset y, f y p
private noncomputable def ws (f : V → V → V → ℝ) : ℝ :=
  ∑ y, ∑ p ∈ G.neighborFinset y, ∑ q ∈ G.neighborFinset y, f y p q
private noncomputable def iw (p q : V) : ℝ := if p = q then 0 else 1 / (cn G p q).card

omit [DecidableEq V] in
private lemma ws_add (f g : V → V → V → ℝ) :
    ws G (fun y p q => f y p q + g y p q) = ws G f + ws G g := by simp [ws, sum_add_distrib]
omit [DecidableEq V] in
private lemma ws_mul (k : ℝ) (f : V → V → V → ℝ) :
    ws G (fun y p q => k * f y p q) = k * ws G f := by simp [ws, mul_sum]
omit [DecidableEq V] in
private lemma ws_head (f : V → V → ℝ) :
    ws G (fun y p _ => f y p) = ds G (fun y p => (G.degree y : ℝ) * f y p) := by
  simp [ws, ds, nsmul_eq_mul]
omit [DecidableEq V] in
private lemma ws_tail (f : V → V → ℝ) :
    ws G (fun y _ q => f y q) = ds G (fun y p => (G.degree y : ℝ) * f y p) := by
  rw [← ws_head]
  exact sum_congr rfl fun y _ => sum_comm

private lemma ws_diag : ws G (fun _ p q => bit (p = q)) = (dartCount G : ℝ) := by
  unfold ws bit dartCount
  rw [Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = ∑ _p ∈ G.neighborFinset y, (1 : ℝ) := sum_congr rfl fun p hp => by simp [hp]
    _ = _ := by simp

private lemma ws_card (s : Finset (V × V × V)) (hs : s ⊆ wedges G) :
    ws G (fun y p q => bit ((y,p,q) ∈ s)) = (s.card : ℝ) := by
  rw [card_triples_by_dart G s (fun _ _ _ h => ((mem_wedges G).mp (hs h)).1)]
  unfold ws bit
  push_cast
  refine sum_congr rfl fun y _ => sum_congr rfl fun p _ => ?_
  rw [sum_boole]
  congr 2
  ext q
  simp only [mem_filter, mem_univ, true_and, mem_neighborFinset]
  exact and_iff_right_of_imp fun h => ((mem_wedges G).mp (hs h)).2.1

/-- A covered ordered pair has exactly its codegree many centers. -/
private lemma ws_inv : ws G (fun _ p q => iw G p q) = ((covered G).card : ℝ) := by
  have he : ws G (fun _ p q => iw G p q) = ∑ a : V × V, ∑ _y ∈ cn G a.1 a.2, iw G a.1 a.2 := by
    unfold ws
    calc
      _ = ∑ y, ∑ a ∈ G.neighborFinset y ×ˢ G.neighborFinset y, iw G a.1 a.2 := by
        simp only [sum_product']
      _ = _ := sum_comm' (by intro y a; simp [G.adj_comm y])
  rw [he, covered, ← sum_boole]
  refine sum_congr rfl fun ⟨p,q⟩ _ => ?_
  by_cases hpq : p = q
  · simp [iw, hpq]
  by_cases hc : 0 < (cn G p q).card
  · have hn : ((cn G p q).card : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [iw, hpq, hc, nsmul_eq_mul, hn]
  · simp [iw, hpq, show (cn G p q).card = 0 by omega]

/-- Diagonal and unfit walks are charged outright. At a fit wedge, the two
endpoint groups contain all common neighbors. If both groups have size five,
a disagreement forces codegree at most four, giving a strictly larger inverse. -/
private lemma walk_charge (J : ℕ) {y p q : V} (hp : G.Adj y p) (hq : G.Adj y q) :
    2000 * (1 / ((group G J y p).card : ℝ)) + bit ((y,p,q) ∈ disagree G J) ≤
    2000 * iw G p q + 4000 * bit (p = q) + 4000 * bit ((y,p,q) ∈ unfit G J) +
      bit ((group G J y p).card ≠ 5) + bit ((group G J y q).card ≠ 5) := by
  have h1 : (1 : ℝ) ≤ (group G J y p).card := by exact_mod_cast (by simp : 1 ≤ (group G J y p).card)
  have hsmall : 1 / ((group G J y p).card : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hi : 0 ≤ iw G p q := by unfold iw; split <;> positivity
  have hbad := bit_le ((y,p,q) ∈ disagree G J)
  have hf := bit_nonneg ((y,p,q) ∈ unfit G J)
  have ha := bit_nonneg ((group G J y p).card ≠ 5)
  have hb := bit_nonneg ((group G J y q).card ≠ 5)
  by_cases hpq : p = q
  · rw [bit_yes hpq]; linarith only [hsmall, hi, hbad, hf, ha, hb]
  rw [bit_no hpq]
  by_cases hu : (y,p,q) ∈ unfit G J
  · rw [bit_yes hu]; linarith only [hsmall, hi, hbad, ha, hb]
  rw [bit_no hu, iw, if_neg hpq]
  have hw := (mem_wedges G).mpr ⟨hp,hq,hpq⟩
  have hsub : cn G p q ⊆ group G J y p ∧ cn G p q ⊆ group G J y q := by
    have hh := fun h => hu ((mem_unfit G).mpr ⟨hw,h⟩)
    tauto
  have hc : (0 : ℝ) < (cn G p q).card := by
    exact_mod_cast card_pos.mpr ⟨y, (mem_cn G).mpr ⟨hp.symm,hq.symm⟩⟩
  have hfrac := one_div_le_one_div_of_le hc (Nat.cast_le.mpr (card_le_card hsub.1))
  by_cases hA : (group G J y p).card = 5
  · by_cases hB : (group G J y q).card = 5
    · by_cases hC : (cn G p q).card = 5
      · have heq : group G J y p = group G J y q :=
          (eq_of_subset_of_card_le hsub.1 (by omega)).symm.trans (eq_of_subset_of_card_le hsub.2 (by omega))
        have hg : (y,p,q) ∉ disagree G J := fun hh => ((mem_filter.mp hh).2).elim (fun h => h hA) (fun h => h heq)
        rw [bit_no hg]; linarith only [hfrac, ha, hb]
      · have h4 : (cn G p q).card ≤ 4 := by have := card_le_card hsub.1; omega
        have hgain := one_div_le_one_div_of_le hc (show ((cn G p q).card : ℝ) ≤ 4 by exact_mod_cast h4)
        have hh : (1 : ℝ) / (group G J y p).card = 1/5 := by rw [hA]; norm_num
        rw [hh]; linarith only [hgain, hbad, ha, hb]
    · rw [bit_yes hB]; linarith only [hfrac, hbad, ha]
  · rw [bit_yes hA]; linarith only [hfrac, hbad, hb]

/-- Simultaneous inverse count and disagreement charge over physical walks. -/
theorem walk_balance (J : ℕ) :
    2000 * ds G (fun y p => (G.degree y : ℝ) / (group G J y p).card) + ((disagree G J).card : ℝ) ≤
    2000 * ((covered G).card : ℝ) + 4000 * (dartCount G : ℝ) + 4000 * ((unfit G J).card : ℝ) +
    2 * ds G (fun y p => (G.degree y : ℝ) * bit ((group G J y p).card ≠ 5)) := by
  have mono {f g : V → V → V → ℝ}
      (h : ∀ y p q, G.Adj y p → G.Adj y q → f y p q ≤ g y p q) : ws G f ≤ ws G g :=
    sum_le_sum fun y _ => sum_le_sum fun p hp => sum_le_sum fun q hq =>
      h y p q ((G.mem_neighborFinset ..).mp hp) ((G.mem_neighborFinset ..).mp hq)
  have h := mono (fun y p q => walk_charge G J (y := y) (p := p) (q := q))
  simp only [ws_add, ws_mul, ws_card G (disagree G J) (filter_subset ..),
    ws_card G (unfit G J) (filter_subset ..), ws_diag, ws_inv] at h
  rw [ws_head, ws_head, ws_tail] at h
  simpa only [mul_one_div, two_mul, add_assoc] using h

end Book713.EnergyAux
