import Submission.Z.Linear
import Submission.Z.Bill

noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {f g : Cost}

def Many (z : Lens Y C F) (s : ℕ → Finset V) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in z.U, δ*(k i:ℝ) ≤ (s i).card

private lemma expense_nonneg {i : ℕ} (hc : ∀ p ∈ (z.atI i).P, 1 ≤ C (parent i) p)
    (H : ℝ) (l : V) : 0 ≤ z.expense H i l := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun p hp => zero_le_one.trans
    (hc p (View.mem_patch.mp (mem_row.mp hp).1).1)

private lemma expense_mono {i : ℕ} (hc : ∀ p ∈ (z.atI i).P, 1 ≤ C (parent i) p)
    {H J : ℝ} (h : H ≤ J) (l : V) : z.expense H i l ≤ z.expense J i l := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,hl⟩ := mem_row.mp hp
    obtain ⟨hp,hx⟩ := View.mem_patch.mp hp
    exact mem_row.mpr ⟨View.mem_patch.mpr ⟨hp,hx.trans h⟩,hl⟩
  · exact fun p hp _ => zero_le_one.trans (hc p (View.mem_patch.mp (mem_row.mp hp).1).1)

-- The rows over any set of lines count each point of the patch at most once.
lemma expense_sum (z : Lens Y C F) (s : ℕ → Finset V) (H : ℝ) :
    ∃ B : ℝ, ∀ᶠ i in z.U, ∑ l ∈ s i, |z.expense H i l| ≤ B * (k i:ℝ) := by
  obtain ⟨B,_,hb⟩ := z.patch H
  refine ⟨B, ?_⟩
  filter_upwards [z.charge,hb] with i hc hi
  have hk : 0 < (k i:ℝ) := by unfold k; positivity
  have he (l : V) := abs_of_nonneg (expense_nonneg (z := z) hc H l)
  simp_rw [he, Lens.expense, row]
  rw [← Finset.sum_div, div_le_iff₀ hk, mul_assoc, ← pow_two,
    Finset.sum_fiberwise_eq_sum_filter _ _ Prod.fst]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p hp _ => zero_le_one.trans (hc p (View.mem_patch.mp hp).1))) hi

theorem pick_line {s : ℕ → Finset V} {H : ℝ} (hs : ∀ᶠ i in z.U, s i ⊆ (z.atI i).zone H)
    (h : Many z s) : ∃ l : Line z, ∀ᶠ i in z.U, l.seq i ∈ s i := by
  obtain ⟨δ,hd,hm⟩ := h
  obtain ⟨x,hx,paid⟩ := select_paid (t := z.time) s (fun i => (k i:ℝ))
    (fun i => by unfold k; positivity) hd hm (fun j => z.expense j)
    (fun j => expense_sum z s j)
  have hzone := (hs.and hx).mono fun _ hi => View.mem_zone.mp (hi.1 hi.2)
  refine ⟨⟨x,hzone.mono fun _ hi => hi.1,⟨H,?_⟩,?_⟩,hx⟩
  · exact hzone.mono fun _ hi => by rw [Real.norm_eq_abs]; exact hi.2
  · intro J
    obtain ⟨j,hj⟩ := exists_nat_gt J
    obtain ⟨B,hB⟩ := paid j
    refine ⟨B,?_⟩
    filter_upwards [z.charge,hB] with i hc hi
    rw [Real.norm_eq_abs, abs_of_nonneg (expense_nonneg (z := z) hc J _)]
    rw [Real.norm_eq_abs] at hi
    exact (expense_mono (z := z) hc hj.le _).trans ((le_abs_self _).trans hi)

-- Outside the exceptional set we pay only ε per line of the zone.
private lemma sum_estimate (w : View a) {H ε : ℝ} (he : 0 < ε) (q : V → ℝ)
    (hq : ∀ l ∈ w.L, |q l| ≤ H ∧ (q l ≠ 0 → |w.b l| ≤ H)) :
    ∑ l ∈ w.L, q l ≤ (w.zone H).card * ε + ((w.zone H).filter fun l => ε < q l).card * H := by
  calc
    _ = ∑ l ∈ w.zone H, q l := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun l hl hn => ?_).symm
      exact by_contra fun h => hn (View.mem_zone.mpr ⟨hl,(hq l hl).2 h⟩)
    _ ≤ ∑ l ∈ w.zone H, (ε + if ε < q l then H else 0) := by
      refine Finset.sum_le_sum fun l hl => ?_
      split
      · exact (le_abs_self _).trans (((hq l (View.mem_zone.mp hl).1).1).trans
          (le_add_of_nonneg_left he.le))
      · rename_i h
        rw [add_zero]
        exact le_of_not_gt h
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]

theorem has_mass {q : Cost} {d : ℝ} (hq : Localized z q) (hd : 0 < d)
    (ht : Tendsto (tot z q) z.U (𝓝 d)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℝ, Many z (fun i => ((z.atI i).zone H).filter fun l => ε < q i l) := by
  obtain ⟨H,hH,hq⟩ := hq
  obtain ⟨B,hB,hzone⟩ := z.lines H
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let c := d / 4
  have hc : 0 < c := by unfold c; positivity
  let ε := c / B
  have he : 0 < ε := div_pos hc hB'
  have hgt : ∀ᶠ i in z.U, c + c < tot z q i :=
    ht.eventually (lt_mem_nhds (show c + c < d by unfold c; linarith))
  let s (i : ℕ) := ((z.atI i).zone H).filter fun l => ε < q i l
  have hm : Many z s := by
    refine ⟨c/H, div_pos hc hH, ?_⟩
    filter_upwards [hzone,hgt,hq] with i hn hi hqi
    have hk : 0 < (k i:ℝ) := by unfold k; positivity
    have hl := (lt_div_iff₀ hk).mp hi
    have hu := sum_estimate (z.atI i) he (q i) hqi
    have hb := mul_le_mul_of_nonneg_right hn he.le
    rw [mul_right_comm B, mul_comm B ε, show ε * B = c from div_mul_cancel₀ _ hB'.ne'] at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ hH]
    unfold s
    linarith only [hl,hu,hb]
  exact ⟨ε,he,H,hm⟩

theorem massL_le (hf : Localized z f) (hg : Localized z g) (h : ∀ l : Line z, l.val f ≤ l.val g) :
    massL z f ≤ massL z g := by
  by_contra! hn
  have hdiff : Localized z (f - g) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.mul (-1))
  have ht : Tendsto (tot z (f - g)) z.U (𝓝 (massL z f - massL z g)) := by
    unfold tot
    simpa only [tot, Pi.sub_apply, Finset.sum_sub_distrib, sub_div] using hf.tend.sub hg.tend
  obtain ⟨ε,he,H,hm⟩ := has_mass hdiff (sub_pos.mpr hn) ht
  obtain ⟨l,hl⟩ := pick_line (H := H) (Eventually.of_forall fun i => Finset.filter_subset _ _) hm
  have hle : ε ≤ l.val f - l.val g :=
    ge_of_tendsto ((hf.val l).sub (hg.val l)) (hl.mono fun _ hi => (Finset.mem_filter.mp hi).2.le)
  exact (not_lt_of_ge (h l)) (sub_pos.mp (he.trans_le hle))

end Erdos104.Z
