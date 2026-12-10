import Submission.HubReservoir

/-! Finite components of the many-heavy-paths argument: common rows with a
quantified reservoir, and actual last-edge peeling (not peeling path weights).
Nothing here postulates a new Turán bound. -/
namespace Hub.Heavy

/-- If each surviving column has at least `m` compatible rows, select `r`
**distinct** rows with more than `B` common columns under the binomial budget. -/
theorem spare_rows {α β : Type*} [DecidableEq α] (X : Finset α) (Z : Finset β)
    (N : β → Finset α) (r m B : ℕ) (hN : ∀ z ∈ Z, N z ⊆ X)
    (hd : ∀ z ∈ Z, m ≤ (N z).card)
    (budget : X.card.choose r * B < Z.card * m.choose r) :
    ∃ S ∈ X.powersetCard r, B < (Z.filter fun z => S ⊆ N z).card := by
  classical
  by_contra! h
  let rel := fun (z : β) (S : Finset α) => S ⊆ N z
  have hh := Finset.card_mul_le_card_mul (s := Z) (t := X.powersetCard r) rel
    (m := m.choose r) (n := B) ?_ h
  · rw [Finset.card_powersetCard] at hh
    omega
  · intro z hz
    refine (Nat.choose_le_choose r (hd z hz)).trans ?_
    rw [← Finset.card_powersetCard r (N z)]
    apply Finset.card_le_card
    intro S hS
    exact (Finset.mem_bipartiteAbove rel).mpr ⟨Finset.powersetCard_mono (hN z hz) hS,
      (Finset.mem_powersetCard.mp hS).1⟩

/-- Peeling an *ordinary simple relation*: if the edge count exceeds M times
its total order, there are nonempty sublayers with both minimum degrees ≥ M. -/
theorem last_edge_peel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rel : α → β → Prop) [∀ a b, Decidable (rel a b)] (M : ℕ)
    (X : Finset α) (Z : Finset β)
    (budget : M * (X.card + Z.card) < ∑ x ∈ X, (Z.bipartiteAbove rel x).card) :
    ∃ U ⊆ X, ∃ W ⊆ Z, U.Nonempty ∧ W.Nonempty ∧
      (∀ x ∈ U, M ≤ (W.bipartiteAbove rel x).card) ∧
      (∀ z ∈ W, M ≤ (U.bipartiteBelow rel z).card) := by
  classical
  induction fuel : X.card + Z.card using Nat.strong_induction_on generalizing X Z with
  | h fuel ih =>
    by_cases hX : ∀ x ∈ X, M ≤ (Z.bipartiteAbove rel x).card
    · by_cases hZ : ∀ z ∈ Z, M ≤ (X.bipartiteBelow rel z).card
      · have hnX : X.Nonempty := by
          by_contra! hn
          simp [hn] at budget
        have hnZ : Z.Nonempty := by
          by_contra! hn
          simp [hn, Finset.bipartiteAbove] at budget
        exact ⟨X, Finset.Subset.rfl,Z, Finset.Subset.rfl,hnX,hnZ,hX,hZ⟩
      · push Not at hZ
        obtain ⟨z,hz,hbad⟩ := hZ
        have hcard := Finset.card_erase_add_one hz
        have he := Finset.sum_erase_add Z (fun z => (X.bipartiteBelow rel z).card) hz
        have hb := budget
        rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at hb
        have hnew : M * (X.card + (Z.erase z).card) <
            ∑ x ∈ X, ((Z.erase z).bipartiteAbove rel x).card := by
          rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
          have hOrd : X.card + Z.card = (X.card + (Z.erase z).card) + 1 := by omega
          rw [hOrd, Nat.mul_add, Nat.mul_one] at hb
          omega
        obtain ⟨U,hU,W,hW,rest⟩ := ih (X.card + (Z.erase z).card) (by omega) X (Z.erase z) hnew rfl
        exact ⟨U,hU,W,hW.trans (Finset.erase_subset _ _),rest⟩
    · push Not at hX
      obtain ⟨x,hx,hbad⟩ := hX
      have hcard := Finset.card_erase_add_one hx
      have he := Finset.sum_erase_add X (fun x => (Z.bipartiteAbove rel x).card) hx
      have hnew : M * ((X.erase x).card + Z.card) <
          ∑ x ∈ X.erase x, (Z.bipartiteAbove rel x).card := by
        have hOrd : X.card + Z.card = ((X.erase x).card + Z.card) + 1 := by omega
        rw [hOrd, Nat.mul_add, Nat.mul_one] at budget
        omega
      obtain ⟨U,hU,W,hW,rest⟩ := ih ((X.erase x).card + Z.card) (by omega) (X.erase x) Z hnew rfl
      exact ⟨U,hU.trans (Finset.erase_subset _ _),W,hW,rest⟩

open Finset

/-- Loss for distinct-row stars; it depends on the *shorter* fiber bound and
on the number of rows, not on the heavy-fiber threshold. -/
def starCost (K r : ℕ) := (8*K)^r * r.factorial

def columnLoss (K r : ℕ) := (2*K) * starCost K r

theorem columnLoss_pos {K : ℕ} (hK : 0 < K) (r : ℕ) : 0 < columnLoss K r := by
  unfold columnLoss starCost
  positivity

/-- Keep the high-degree columns, and then use distinct `r`-stars to keep a
positive fraction of the `Q` scale as common columns. All rounding is in ℕ. -/
theorem dense_stars {α β : Type*} (X : Finset α) (Z : Finset β) (N : β → Finset α)
    (K r Δ Q : ℕ) (hK : 0 < K) (hΔ : (4*K)*(r+1) ≤ Δ)
    (hX : X.card ≤ Δ) (hZ : Z.card ≤ Q) (hN : ∀ z ∈ Z, N z ⊆ X)
    (dense : Δ*Q < K * ∑ z ∈ Z, (N z).card) :
    ∃ S ∈ X.powersetCard r, ∃ W ⊆ Z, Q < columnLoss K r * W.card ∧ ∀ z ∈ W, S ⊆ N z := by
  classical
  let d := Δ / (4*K)
  have h4 : 0 < 4*K := by positivity
  have hdr : r+1 ≤ d := (Nat.le_div_iff_mul_le h4).mpr (by simpa [mul_comm] using hΔ)
  let W := Z.filter fun z => 2*d ≤ (N z).card
  have hWZ : W ⊆ Z := filter_subset ..
  have hsum : (∑ z ∈ Z, (N z).card) ≤ Q*(2*d) + W.card*Δ := by
    rw [← sum_sdiff (f := fun z => (N z).card) hWZ]
    apply Nat.add_le_add
    · calc
        _ ≤ (Z \ W).card * (2*d) := (Z \ W).sum_le_card_nsmul _ _ (by
          intro z hz
          obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
          exact le_of_not_ge (fun hd => h₂ (mem_filter.mpr ⟨h₁,hd⟩)))
        _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hZ)
    · exact W.sum_le_card_nsmul _ _ fun z hz => (card_le_card (hN z (hWZ hz))).trans hX
  have hhi : Q < (2*K)*W.card := by
    have hl := dense.trans_le (Nat.mul_le_mul_left K hsum)
    have hs := Nat.mul_le_mul_right Q (Nat.mul_div_le Δ (4*K))
    change (4*K)*d*Q ≤ Δ*Q at hs
    apply Nat.lt_of_mul_lt_mul_left (a := Δ)
    nlinarith only [hl,hs]
  have hu : Δ ≤ (8*K)*d := calc
    Δ ≤ (4*K)*(d+1) := (Nat.lt_mul_div_succ Δ h4).le
    _ ≤ (4*K)*(2*d) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hchoose : X.card.choose r ≤ starCost K r * (2*d).choose r := calc
    X.card.choose r ≤ X.card^r := Nat.choose_le_pow ..
    _ ≤ ((8*K)*d)^r := Nat.pow_le_pow_left (hX.trans hu) _
    _ = (8*K)^r * d^r := mul_pow ..
    _ ≤ (8*K)^r * (2*d).descFactorial r := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (show d ≤ 2*d+1-r by omega) r).trans (Nat.pow_sub_le_descFactorial ..))
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, starCost, mul_assoc]
  let B := Q / columnLoss K r
  have hB : columnLoss K r * B ≤ Q := Nat.mul_div_le ..
  have hTB : starCost K r * B < W.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*K)
    simpa only [columnLoss,mul_assoc] using hB.trans_lt hhi
  have hbudget : X.card.choose r * B < W.card * (2*d).choose r := calc
    _ ≤ (starCost K r * (2*d).choose r)*B := Nat.mul_le_mul_right B hchoose
    _ = (starCost K r * B) * (2*d).choose r := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hTB (Nat.choose_pos (by omega))
  obtain ⟨S,hS,hc⟩ := spare_rows X W N r (2*d) B (fun z hz => hN z (hWZ hz))
    (fun _ hz => (mem_filter.mp hz).2) hbudget
  refine ⟨S,hS,W.filter (fun z => S ⊆ N z),(filter_subset ..).trans hWZ,?_,
    fun _ hz => (mem_filter.mp hz).2⟩
  simpa [mul_comm] using (Nat.div_lt_iff_lt_mul (columnLoss_pos hK r)).mp hc

end Hub.Heavy
