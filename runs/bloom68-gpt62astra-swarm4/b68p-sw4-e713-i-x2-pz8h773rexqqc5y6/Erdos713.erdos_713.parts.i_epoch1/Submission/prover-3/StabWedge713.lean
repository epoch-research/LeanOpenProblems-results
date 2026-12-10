import Submission.StabDefs713

/-! Ordered wedge counts for the relative stability estimate. -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos713.Stab

variable {V : Type*} [Fintype V]

private noncomputable def wTot (G : SimpleGraph V) (f : V → V → V → ℝ) : ℝ :=
  ∑ v, ∑ x ∈ N G v, ∑ y ∈ N G v, f v x y

private lemma wLe (G : SimpleGraph V) {f g : V → V → V → ℝ}
    (h : ∀ v x, x ∈ N G v → ∀ y, y ∈ N G v → f v x y ≤ g v x y) :
    wTot G f ≤ wTot G g :=
  sum_le_sum fun v _ => sum_le_sum fun x hx => sum_le_sum (h v x hx)

private lemma wAdd (G : SimpleGraph V) (f g : V → V → V → ℝ) :
    wTot G (fun v x y => f v x y + g v x y) = wTot G f + wTot G g := by
  simp only [wTot, sum_add_distrib]

private lemma wSub (G : SimpleGraph V) (f g : V → V → V → ℝ) :
    wTot G (fun v x y => f v x y - g v x y) = wTot G f - wTot G g := by
  simp only [wTot, sum_sub_distrib]

private lemma wScale (G : SimpleGraph V) (k : ℝ) (f : V → V → V → ℝ) :
    wTot G (fun v x y => k * f v x y) = k * wTot G f := by
  simp only [wTot, mul_sum]

/-- Count each ordered wedge by its endpoints, retaining its center as a witness. -/
private lemma wSwap (G : SimpleGraph V) (f : V → V → V → ℝ) :
    wTot G f = ∑ x, ∑ y, ∑ v ∈ N G x ∩ N G y, f v x y := by
  classical
  have hi (x y : V) : N G x ∩ N G y = univ.filter (fun v => G.Adj v x ∧ G.Adj v y) := by
    ext v
    simp only [N, mem_inter, mem_filter, mem_univ, true_and, mem_neighborFinset]
    rw [G.adj_comm x v, G.adj_comm y v]
  simp only [hi]
  simp only [wTot, N, SimpleGraph.neighborFinset_eq_filter, sum_filter, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro v _
  by_cases hx : G.Adj v x <;> simp [hx]

private lemma wQ (G : SimpleGraph V) (L : V → Finset V) :
    wTot G (fun v x _ => 1 / a G L v x) = Q G L := by
  simp only [wTot, Q, d, sum_const, nsmul_eq_mul, mul_sum]

private noncomputable def wExc (G : SimpleGraph V) (L : V → Finset V) (v x y : V) : ℝ :=
  (if x = y then 1 else 0) + (if x ≠ y ∧ ¬ N G x ∩ N G y ⊆ L v then 1 else 0)

private lemma wExc_nonneg (G : SimpleGraph V) (L : V → Finset V) (v x y : V) :
    0 ≤ wExc G L v x y := by unfold wExc; positivity

private lemma wExc_of_fail (G : SimpleGraph V) (L : V → Finset V) {v x y : V}
    (h : ¬ N G x ∩ N G y ⊆ L v) : wExc G L v x y = 1 := by
  by_cases he : x = y <;> simp [wExc, he, h]

private lemma wExceptions (G : SimpleGraph V) (L : V → Finset V) :
    wTot G (wExc G L) = bad G L + flags G := by
  classical
  unfold wExc
  rw [wAdd, add_comm]
  congr 1
  · simp only [wTot, sum_boole, bad]
  · unfold wTot flags
    apply sum_congr rfl
    intro v _
    calc
      _ = ∑ x ∈ N G v, (1 : ℝ) := sum_congr rfl fun x hx => by simp [hx]
      _ = _ := by simp [d]

private lemma wRecip (G : SimpleGraph V) :
    wTot G (fun _ x y => 1 / codeg G x y) ≤ (nr V)^2 := by
  rw [wSwap]
  calc
    _ ≤ ∑ _x : V, ∑ _y : V, (1 : ℝ) := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
      simp only [sum_const, nsmul_eq_mul]
      change codeg G x y * (1 / codeg G x y) ≤ 1
      by_cases h : codeg G x y = 0 <;> simp [h]
    _ = _ := by simp [nr, sq]

private lemma wFlip (G : SimpleGraph V) {v x : V} (hx : x ∈ N G v) : v ∈ N G x :=
  (G.mem_neighborFinset x v).2 ((G.mem_neighborFinset v x).1 hx).symm

private lemma wCodeg_pos (G : SimpleGraph V) {v x y : V}
    (hx : x ∈ N G v) (hy : y ∈ N G v) : 0 < codeg G x y :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨v, mem_inter.mpr ⟨wFlip G hx, wFlip G hy⟩⟩)

private lemma wCap_one (G : SimpleGraph V) (L : V → Finset V) (hs : ∀ v, v ∈ L v)
    {v x : V} (hx : x ∈ N G v) : 1 ≤ a G L v x := by
  have h := card_pos.mpr ⟨v, mem_inter.mpr ⟨wFlip G hx, hs v⟩⟩
  exact_mod_cast h

private lemma wClean_le (G : SimpleGraph V) (L : V → Finset V) {v x y : V}
    (h : N G x ∩ N G y ⊆ L v) : codeg G x y ≤ a G L v x := by
  exact Nat.cast_le.mpr <| card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, h hz⟩

/-- After excluding backtracks and bad wedges, a pair contributes at most one. -/
theorem Q_le {V : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset V)
    (hs : ∀ v, v ∈ L v) : Q G L ≤ (nr V)^2 + bad G L + flags G := by
  have h := wLe G (f := fun v x _ => 1 / a G L v x)
      (g := fun v x y => 1 / codeg G x y + wExc G L v x y) (fun v x hx y hy => by
        by_cases hc : N G x ∩ N G y ⊆ L v
        · have h := one_div_le_one_div_of_le (wCodeg_pos G hx hy) (wClean_le G L hc)
          linarith only [h, wExc_nonneg G L v x y]
        · rw [wExc_of_fail G L hc]
          have ha := one_div_le_one_div_of_le (zero_lt_one : (0:ℝ)<1) (wCap_one G L hs hx)
          rw [div_one] at ha
          linarith only [ha, (one_div_pos.mpr (wCodeg_pos G hx hy))])
  rw [wQ, wAdd, wExceptions] at h
  linarith only [h, wRecip G]

private noncomputable def wLost (G : SimpleGraph V) (L : V → Finset V) (v x y : V) : ℝ :=
  (((N G x ∩ L v) \ N G y).card : ℝ)

private lemma wLost_le (G : SimpleGraph V) (L : V → Finset V) (v x y : V) :
    wLost G L v x y ≤ a G L v x := Nat.cast_le.mpr (card_le_card sdiff_subset)

private lemma wLost_clean (G : SimpleGraph V) (L : V → Finset V) {v x y : V}
    (h : N G x ∩ N G y ⊆ L v) : wLost G L v x y = a G L v x - codeg G x y := by
  have heq : (N G x ∩ L v) ∩ N G y = N G x ∩ N G y := by
    apply Subset.antisymm
    · exact fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1, (mem_inter.mp hz).2⟩
    · exact fun z hz => mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, h hz⟩, (mem_inter.mp hz).2⟩
  have hk := card_sdiff_add_card_inter (N G x ∩ L v) (N G y)
  rw [heq] at hk
  apply eq_sub_of_add_eq
  unfold wLost codeg a
  exact_mod_cast hk

/-- A clean wedge spends reciprocal gap in proportion to the part of its cap that is lost. -/
private lemma wGap {C A R : ℝ} (hc : 0 < C) (hca : C ≤ A) (ha : A ≤ 2*R) :
    A-C ≤ 4*R^2*(1/C-1/A) := by
  have ha0 := hc.trans_le hca
  have hp := mul_le_mul ha (hca.trans ha) hc.le (ha0.le.trans ha)
  calc
    A-C = (A*C)*(1/C-1/A) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hp])
      (sub_nonneg.mpr (one_div_le_one_div_of_le hc hca))

private lemma wLossBudget (G : SimpleGraph V) (L : V → Finset V) {R D ζ : ℝ}
    (hR : 1 ≤ R) (hC : Caps G L R D ζ) :
    loss G L ≤ 4*R^2*((nr V)^2-Q G L+2*(bad G L+flags G)) := by
  have hR0 := (zero_lt_one : (0:ℝ)<1).trans_le hR
  have h := wLe G (f := wLost G L) (g := fun v x y =>
      4*R^2*((1 / codeg G x y - 1 / a G L v x) + 2*wExc G L v x y)) (fun v x hx y hy => by
        have ha : a G L v x ≤ 2*R := by
          linarith only [hC.sum_le v x ((G.mem_neighborFinset v x).1 hx),
            (Nat.cast_nonneg _ : 0 ≤ a G L x v)]
        have hc := wCodeg_pos G hx hy
        by_cases hg : N G x ∩ N G y ⊆ L v
        · rw [wLost_clean G L hg]
          apply (wGap hc (wClean_le G L hg) ha).trans
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [wExc_nonneg G L v x y]
        · rw [wExc_of_fail G L hg]
          have hwt := one_div_le_one_div_of_le (zero_lt_one : (0:ℝ)<1) (wCap_one G L hC.self_mem hx)
          rw [div_one] at hwt
          have hone : 1 ≤ 1 / codeg G x y - 1 / a G L v x + 2 * 1 := by
            linarith only [hwt, one_div_pos.mpr hc]
          calc
            _ ≤ 2*R := (wLost_le G L v x y).trans ha
            _ ≤ 4*R^2*1 := by nlinarith only [mul_nonneg hR0.le (sub_nonneg.mpr hR), hR]
            _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity))
  rw [wScale, wAdd, wSub, wScale, wQ, wExceptions] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [wRecip G]) (by positivity))

private noncomputable def wPay (G : SimpleGraph V) (L : V → Finset V) (R : ℝ) (v x y : V) : ℝ :=
  |a G L v x / R - 1| + wExc G L v x y

private lemma wPay_nonneg (G : SimpleGraph V) (L : V → Finset V) (R : ℝ) (v x y : V) :
    0 ≤ wPay G L R v x y := add_nonneg (abs_nonneg _) (wExc_nonneg G L v x y)

/-- At a pair with `c > R`, its surplus `c-R` can be paid by its `c` wedges. -/
private lemma wSurplus (G : SimpleGraph V) (L : V → Finset V) {R : ℝ} (hR : 0 < R)
    (v x y : V) (hrc : R ≤ codeg G x y) : 1 - R / codeg G x y ≤ wPay G L R v x y := by
  let c := codeg G x y
  have hc : 0 < c := hR.trans_le hrc
  change 1-R/c ≤ |a G L v x / R-1| + wExc G L v x y
  by_cases hg : N G x ∩ N G y ⊆ L v
  · calc
      1-R/c = (c-R)/c := by field_simp
      _ ≤ (c-R)/R := div_le_div_of_nonneg_left (sub_nonneg.mpr hrc) hR hrc
      _ = c/R-1 := by field_simp
      _ ≤ a G L v x / R-1 := sub_le_sub_right (div_le_div_of_nonneg_right (wClean_le G L hg) hR.le) 1
      _ ≤ |a G L v x / R-1| := le_abs_self _
      _ ≤ _ := le_add_of_nonneg_right (wExc_nonneg G L v x y)
  · rw [wExc_of_fail G L hg]
    linarith only [div_nonneg hR.le hc.le, abs_nonneg (a G L v x / R-1)]

private lemma wPairCharge (G : SimpleGraph V) (L : V → Finset V) {R : ℝ} (hR : 0 < R)
    (ε : ℝ) (x y : V) :
    ε*R*(if codeg G x y < (1-ε)*R then 1 else 0) + codeg G x y ≤
      R + ∑ v ∈ N G x ∩ N G y, wPay G L R v x y := by
  have hn := sum_nonneg (s := N G x ∩ N G y) (fun v _ => wPay_nonneg G L R v x y)
  by_cases hs : codeg G x y < (1-ε)*R
  · rw [if_pos hs]; linarith only [hs, hn]
  · rw [if_neg hs, mul_zero, zero_add]
    by_cases hr : codeg G x y ≤ R
    · linarith only [hr, hn]
    · have hrc := (lt_of_not_ge hr).le
      have hc := hR.trans_le hrc
      have hh : codeg G x y - R ≤ ∑ v ∈ N G x ∩ N G y, wPay G L R v x y := calc
        _ = ∑ _v ∈ N G x ∩ N G y, (1-R / codeg G x y) := by
          simp only [sum_const, nsmul_eq_mul]
          change codeg G x y - R = codeg G x y * (1-R / codeg G x y)
          field_simp
        _ ≤ _ := sum_le_sum fun v _ => wSurplus G L hR v x y hrc
      linarith only [hh]

private lemma wDegrees (G : SimpleGraph V) :
    (∑ x, ∑ y, codeg G x y) = ∑ v, (d G v)^2 := by
  simpa only [wTot, codeg, d, sum_const, nsmul_eq_mul, mul_one, sq] using
    (wSwap G (fun _ _ _ => 1)).symm

/-- Total endpoint deficit: truncating the codegrees at `R` costs at most the cap
    deviations (repeated once per wedge) and the exceptional wedges. -/
private lemma wPairBudget (G : SimpleGraph V) (L : V → Finset V) {R : ℝ} (hR : 0 < R) (ε : ℝ) :
    ε*R*smallPairs G ((1-ε)*R) + (∑ v, (d G v)^2) ≤
      R*(nr V)^2 + wTot G (fun v x _ => |a G L v x / R-1|) + (bad G L+flags G) := by
  classical
  have hind : (∑ x, ∑ y, if codeg G x y < (1-ε)*R then (1:ℝ) else 0) = smallPairs G ((1-ε)*R) := by
    rw [smallPairs, natCast_card_filter, Fintype.sum_prod_type]
  have hconst : (∑ _x : V, ∑ _y : V, R) = R*(nr V)^2 := by simp [nr]; ring
  have h := sum_le_sum (s := (univ : Finset V)) fun x _ =>
    sum_le_sum (s := (univ : Finset V)) fun y _ => wPairCharge G L hR ε x y
  simp only [sum_add_distrib, ← mul_sum, hind, hconst, wDegrees, ← wSwap] at h
  unfold wPay at h
  rw [wAdd, wExceptions] at h
  linarith only [h]

private lemma wDevBudget (G : SimpleGraph V) (L : V → Finset V) (R D : ℝ)
    (hd : ∀ v, d G v ≤ 2*D) :
    wTot G (fun v x _ => |a G L v x / R-1|) ≤ (2*D)*capDev G L R := by
  simp only [wTot, sum_const, nsmul_eq_mul, capDev, mul_sum]
  exact sum_le_sum fun v _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hd v) (abs_nonneg _)

private lemma wEnergy (G : SimpleGraph V) (D : ℝ) :
    2*D*flags G - nr V*D^2 ≤ ∑ v, (d G v)^2 := by
  calc
    _ = ∑ v, (2*D*d G v - D^2) := by simp [flags, nr, sum_sub_distrib, ← mul_sum]
    _ ≤ _ := sum_le_sum fun v _ => by nlinarith only [sq_nonneg (d G v - D)]

/-- Simultaneous quantitative stability of wedge loss and the lower codegree tail. -/
theorem wedges {ε : ℝ} (he : 0 < ε) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset V) {R D : ℝ},
      0 < nr V → 1 ≤ R → 0 < D → D^2=R*nr V → D ≤ ζ*nr V → Caps G L R D ζ →
      (∀ v, d G v ≤ 2*D) → (1-ζ)*nr V*D ≤ flags G → (1-ζ)*(nr V)^2 ≤ Q G L →
      capDev G L R ≤ ζ*nr V*D →
      loss G L ≤ ε*R^2*(nr V)^2 ∧ smallPairs G ((1-ε)*R) ≤ ε*(nr V)^2 := by
  let ζ := min (ε/28) (ε^2/7)
  have hζ : 0 < ζ := lt_min (by positivity) (by positivity)
  have hζl : 28*ζ ≤ ε := by linarith only [show ζ ≤ ε/28 from min_le_left ..]
  have hζp : 7*ζ ≤ ε^2 := by linarith only [show ζ ≤ ε^2/7 from min_le_right ..]
  refine ⟨ζ, hζ, ?_⟩
  intro V _ G L R D hn hR1 hD hD2 hDn hC hd hf hQ hDev
  have hR := (zero_lt_one : (0:ℝ)<1).trans_le hR1
  have hfhi : flags G ≤ nr V * (2*D) := calc
    _ ≤ ∑ _v : V, (2*D) := sum_le_sum fun v _ => hd v
    _ = _ := by simp [nr]
  have hExc : bad G L + flags G ≤ 3*ζ*(nr V)^2 := by
    linarith only [hC.bad_le, hfhi, mul_le_mul_of_nonneg_left hDn hn.le]
  constructor
  · have hgap : (nr V)^2 - Q G L + 2*(bad G L + flags G) ≤ 7*ζ*(nr V)^2 := by
      linarith only [hQ, hExc]
    calc
      _ ≤ 4*R^2*((nr V)^2 - Q G L + 2*(bad G L+flags G)) := wLossBudget G L hR1 hC
      _ ≤ 4*R^2*(7*ζ*(nr V)^2) := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = (28*ζ)*(R^2*(nr V)^2) := by ring
      _ ≤ ε*(R^2*(nr V)^2) := mul_le_mul_of_nonneg_right hζl (by positivity)
      _ = _ := by ring
  · have hscale : nr V*D^2 = R*(nr V)^2 := by rw [hD2]; ring
    have hlow : (1-2*ζ)*(R*(nr V)^2) ≤ ∑ v, (d G v)^2 := calc
      _ = 2*D*((1-ζ)*nr V*D) - nr V*D^2 := by rw [← hscale]; ring
      _ ≤ 2*D*flags G - nr V*D^2 := sub_le_sub_right (mul_le_mul_of_nonneg_left hf (by positivity)) _
      _ ≤ _ := wEnergy G D
    have hdev : wTot G (fun v x _ => |a G L v x / R-1|) ≤ 2*ζ*(R*(nr V)^2) := calc
      _ ≤ (2*D)*capDev G L R := wDevBudget G L R D hd
      _ ≤ (2*D)*(ζ*nr V*D) := mul_le_mul_of_nonneg_left hDev (by positivity)
      _ = _ := by rw [← hscale]; ring
    have hexcR : bad G L + flags G ≤ 3*ζ*(R*(nr V)^2) := hExc.trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hR1) (by positivity))
    have hsp : ε*R*smallPairs G ((1-ε)*R) ≤ 7*ζ*(R*(nr V)^2) := by
      linarith only [wPairBudget G L hR ε, hlow, hdev, hexcR]
    apply (mul_le_mul_iff_right₀ (mul_pos he hR)).mp
    calc
      _ ≤ 7*ζ*(R*(nr V)^2) := hsp
      _ ≤ ε^2*(R*(nr V)^2) := mul_le_mul_of_nonneg_right hζp (by positivity)
      _ = _ := by ring

end Erdos713.Stab
