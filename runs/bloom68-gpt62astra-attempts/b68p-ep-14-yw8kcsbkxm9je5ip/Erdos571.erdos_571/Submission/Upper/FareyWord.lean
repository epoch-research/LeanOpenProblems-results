import Submission.Upper.FareyTemplate

/-! # The floor word for `m = h+1` hubs and `p > m` long links

All inequalities are integral. In particular the growth test uses the actual
`Interval.Y`, not just the count of links on the gap. No coprimality or strict
slack is required.
-/

namespace Erdos571.Hub.Farey
open Finset

variable {h p : ℕ}

/-- Correct only the final partial sum: `Q_m = p-1`, not `p`. -/
def Q (h p j : ℕ) := if j = h+1 then p-1 else j*p/(h+1)

@[simp] theorem Q_zero : Q h p 0 = 0 := by simp [Q]
@[simp] theorem Q_end : Q h p (h+1) = p-1 := by simp [Q]
theorem Q_of_lt {j : ℕ} (hj : j < h+1) : Q h p j = j*p/(h+1) := if_neg hj.ne

/-- Zero-based hub indices, so `q i = Q (i+1) - Q i`. -/
def q (h p : ℕ) (i : Hubs h) := Q h p (i.val+1) - Q h p i.val

/-- The predecessor and successor backbone edges that exist at `i`. -/
def backboneDegree (i : Hubs h) : ℕ :=
  (if i.val = 0 then 0 else 1) + (if i.val = h then 0 else 1)

/-- The *actual* long links incident to `i` before subdivision. Only `dst`'s
outer constructor matters, not the auxiliary length used to type it. -/
def incidentLinks (a : Hubs h → ℕ) (i : Hubs h) : Finset (Link a) :=
  univ.filter fun l ↦ src l = i ∨ dst (k:=1) l = hub i

lemma mem_incidentLinks {a : Hubs h → ℕ} (k : ℕ) (i : Hubs h) (l : Link a) :
    l ∈ incidentLinks a i ↔ src l = i ∨ dst (k:=k) l = hub i := by
  rw [incidentLinks, mem_filter, and_iff_right (mem_univ _)]
  cases l <;> simp [src, dst]

lemma card_incidentLinks (a : Hubs h → ℕ) (i : Hubs h) :
    (incidentLinks a i).card = backboneDegree i + a i := by
  have splitEdge (e : Fin h) : (if e.castSucc = i ∨ e.succ = i then 1 else 0 : ℕ) =
      (if e.castSucc = i then 1 else 0) + (if e.succ = i then 1 else 0) := by
    by_cases hl : e.castSucc = i
    · have hr : e.succ ≠ i := hl ▸ Fin.castSucc_lt_succ.ne'
      simp [hl, hr]
    · simp [hl]
  have allHubs : (∑ j : Hubs h, if j = i then 1 else 0 : ℕ) = 1 := by simp
  have incoming := allHubs
  have outgoing := allHubs
  rw [Fin.sum_univ_succ] at incoming
  rw [Fin.sum_univ_castSucc] at outgoing
  rw [incidentLinks, card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [src, dst, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false, splitEdge, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true, add_left_inj]
  have h0 : (0 : Hubs h) = i ↔ i.val = 0 := Fin.ext_iff.trans eq_comm
  have hh : Fin.last h = i ↔ i.val = h := Fin.ext_iff.trans eq_comm
  simp only [h0] at incoming
  simp only [hh] at outgoing
  unfold backboneDegree
  have complement (P : Prop) [Decidable P] :
      (if P then 1 else 0) + (if P then 0 else 1 : ℕ) = 1 := by by_cases v : P <;> simp [v]
  have left := complement (i.val = 0)
  have right := complement (i.val = h)
  omega

/-- Fill the unsplit long-link degree to `q i + 1`. The additional short root
is **not** counted in that degree. -/
def terminals (h p : ℕ) (i : Hubs h) := q h p i + 1 - backboneDegree i

private lemma Q_step_lt (hp : h+1 < p) (i : Hubs h) : Q h p i.val < Q h p (i.val+1) := by
  rw [Q_of_lt i.isLt]
  by_cases he : i.val = h
  · rw [he, Q_end]
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos h)).mpr
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one]
    nlinarith only [hp]
  · rw [Q_of_lt (by omega : i.val+1 < h+1)]
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos h)).mpr
    calc
      (i.val*p/(h+1)+1)*(h+1) = i.val*p/(h+1)*(h+1)+(h+1) := by ring
      _ ≤ i.val*p+p := Nat.add_le_add (Nat.div_mul_le_self ..) hp.le
      _ = (i.val+1)*p := by ring

theorem q_pos (hp : h+1 < p) (i : Hubs h) : 0 < q h p i := Nat.sub_pos_of_lt (Q_step_lt hp i)

/-- Feasibility of the degree prescription, including both ends and `h=0`. -/
theorem degree_fill (hp : h+1 < p) (i : Hubs h) :
    backboneDegree i + terminals h p i = q h p i + 1 := by
  have hb : backboneDegree i ≤ 2 := by unfold backboneDegree; split <;> split <;> decide
  have := q_pos hp i
  unfold terminals; omega

theorem core_degree (hp : h+1 < p) (i : Hubs h) :
    (incidentLinks (terminals h p) i).card = q h p i + 1 :=
  (card_incidentLinks _ i).trans (degree_fill hp i)

/-- A cumulative count for telescoping: the ordinary floor with a unit pad
except at zero. The end correction in `Q` cancels the missing successor at
the last hub. -/
private def padded (h p j : ℕ) := j*p/(h+1) + (if j = 0 then 0 else 1)

private lemma padded_mono : Monotone (padded h p) := by
  intro i j hij
  apply Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_right p hij))
  split <;> split <;> omega

private lemma padded_step (hp : h+1 < p) (i : Hubs h) :
    terminals h p i + 1 + padded h p i.val = padded h p (i.val+1) := by
  have hq : q h p i + i.val*p/(h+1) = Q h p (i.val+1) := by
    rw [← Q_of_lt i.isLt]; exact Nat.sub_add_cancel (Q_step_lt hp i).le
  have hd := degree_fill hp i
  unfold backboneDegree at hd
  simp only [padded, Nat.add_one_ne_zero, if_false]
  by_cases he : i.val = h
  · rw [he, Q_end] at hq
    rw [he, Nat.mul_div_cancel_left _ (Nat.succ_pos h)]
    simp only [he, if_true] at hd
    split at hd <;> split <;> omega
  · rw [Q_of_lt (by omega : i.val+1 < h+1)] at hq
    simp only [if_neg he] at hd
    split at hd <;> split <;> omega

/-- Telescope differences in the actual inclusive `Fin` interval. -/
private lemma telescope (B : Interval h) {P : ℕ → ℕ} (mono : Monotone P) :
    (∑ i ∈ B.inside, (P (i.val+1) - P i.val)) + P B.l.val = P (B.r.val+1) := by
  have hl : B.l.val ≤ B.r.val + 1 := Nat.le_succ_of_le B.le
  refine Eq.trans (congrArg (· + P B.l.val) ?_) (Nat.sub_add_cancel (mono hl))
  calc
    _ = ∑ j ∈ Icc B.l.val B.r.val, (P (j+1)-P j) := by
      rw [← Fin.map_valEmbedding_Icc B.l B.r, sum_map]; rfl
    _ = _ := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      have H := sum_range_tsub (f := fun j ↦ P (B.l.val+j))
        (fun i j hij ↦ mono (Nat.add_le_add_left hij B.l.val)) (B.r.val+1-B.l.val)
      simpa only [← Nat.add_assoc, Nat.add_zero, show B.l.val+(B.r.val+1-B.l.val) = B.r.val+1 by omega]
        using H

/-- Exact fully credited gap count. The padded lower endpoint works for all
four cap configurations without a case distinction at `r`. -/
theorem gap_prefix (hp : h+1 < p) (B : Interval h) :
    B.z (terminals h p) + (B.l.val*p/(h+1) + (if B.l.val = 0 then 0 else 1)) =
      (B.r.val+1)*p/(h+1) := by
  have hs := telescope B (padded_mono (h:=h) (p:=p))
  have row (i : Hubs h) : padded h p (i.val+1) - padded h p i.val = terminals h p i + 1 := by
    rw [← padded_step hp i, Nat.add_sub_cancel]
  simp_rw [row] at hs
  rw [sum_add_distrib] at hs
  simp only [sum_const, smul_eq_mul, mul_one, padded, Nat.add_one_ne_zero, if_false] at hs
  have hl : B.inside.card = B.r.val - B.l.val + 1 := B.u_eq
  rw [B.z_eq]
  omega

/-- Specializing the exact gap count to the whole path counts all long links. -/
theorem card_link (hp : h+1 < p) : Fintype.card (Link (terminals h p)) = p := by
  have he := gap_prefix hp (Interval.full h)
  rw [Interval.full_z] at he
  simpa [Interval.full, Nat.mul_div_cancel_left _ (Nat.succ_pos h)] using he

private lemma le_padded_mul (j : ℕ) : j*p ≤ padded h p j * (h+1) := by
  by_cases hj : j = 0
  · simp [hj, padded]
  · simpa only [padded, if_neg hj] using
      ((Nat.div_lt_iff_lt_mul (Nat.succ_pos h)).mp (Nat.lt_succ_self (j*p/(h+1)))).le

theorem gap_z_le (hp : h+1 < p) (B : Interval h) : (h+1) * B.z (terminals h p) ≤ p * B.u := by
  have zl : (B.z (terminals h p) + padded h p B.l.val) * (h+1) ≤ (B.r.val+1)*p := by
    rw [show B.z (terminals h p) + padded h p B.l.val = _ from gap_prefix hp B]
    exact Nat.div_mul_le_self ..
  have len : B.l.val + B.u = B.r.val+1 := by
    rw [B.u_eq]; have hl : B.l.val ≤ B.r.val := B.le; omega
  nlinarith only [zl, le_padded_mul (h:=h) (p:=p) B.l.val, congrArg (· * p) len]

/-- The weak all-gaps bound, including the uncredited cut. In a two-cap
singleton with no terminal one has `u = Y = 1`, so `m < p` pays for it. -/
theorem gap_Y_le (hp : h+1 < p) (B : Interval h) : (h+1) * B.Y (terminals h p) ≤ p * B.u := by
  by_cases hm : B.miss (terminals h p)
  · obtain ⟨hu, _, hY⟩ := B.miss_parameters hm
    simpa only [hu, hY, Nat.mul_one] using (show h+1 ≤ p from hp.le)
  · simpa only [Interval.Y, Interval.U₀, if_neg hm, Nat.add_zero] using gap_z_le hp B

/-- The same inequality in the exponents of the interval growth test. -/
theorem gap_growth (hp : h+1 < p) (k : ℕ) (B : Interval h) :
    Interval.b (terminals h p) k * B.Y (terminals h p) ≤ p * (k * B.Y (terminals h p) + B.u) := by
  rw [Interval.b, card_link hp]; nlinarith only [gap_Y_le hp B]

end Erdos571.Hub.Farey
