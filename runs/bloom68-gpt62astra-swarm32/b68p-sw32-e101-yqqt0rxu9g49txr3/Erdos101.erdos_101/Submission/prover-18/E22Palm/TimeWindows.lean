import Submission.E22Palm.TimeRate

/-!
# Integer observer invariance and actual half-open roster windows

`CellLaw.rateEligible_shift` is *pointwise*, even off the conull set, for every integer
change of observer. The proof uses only finite-prefix arithmetic, not bounded cell sizes.
`intervalCount` below uses one indicator of a real-time interval on each actual event.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Erdos101.LinePalm

private def natMean (u : ℕ → ℝ) (n : ℕ) := (∑ k ∈ Finset.range n, u k) / (n : ℝ)

/-- Discarding one finite cell doesn't change whether the real Cesàro limit is `r`.
No uniform boundedness of the entries. -/
private theorem natMean_tail_iff (u : ℕ → ℝ) (r : ℝ) :
    Tendsto (natMean (fun k => u (k+1))) atTop (𝓝 r) ↔ Tendsto (natMean u) atTop (𝓝 r) := by
  let v := fun k => u (k+1)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn' : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop := (tendsto_add_atTop_iff_nat 1).mpr hn
  have hpos : ∀ᶠ n : ℕ in atTop, n ≠ 0 := eventually_ne_atTop 0
  have heq (n : ℕ) (hp : n ≠ 0) :
      natMean u (n+1) = natMean v n + (u 0 - natMean v n) / ((n+1 : ℕ) : ℝ) := by
    simp only [natMean, v, Finset.sum_range_succ', Nat.cast_add, Nat.cast_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have heq' (n : ℕ) (hp : n ≠ 0) :
      natMean v n = natMean u (n+1) + (natMean u (n+1) - u 0) / (n : ℝ) := by
    simp only [natMean, v, Finset.sum_range_succ', Nat.cast_add, Nat.cast_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  constructor
  · intro h
    apply (tendsto_add_atTop_iff_nat 1).mp
    rw [← add_zero r]
    exact (h.add ((tendsto_const_nhds.sub h).div_atTop hn')).congr' (hpos.mono fun n hp => (heq n hp).symm)
  · intro h
    have hs := (tendsto_add_atTop_iff_nat 1).mpr h
    rw [← add_zero r]
    exact (hs.add ((hs.sub tendsto_const_nhds).div_atTop hn)).congr' (hpos.mono fun n hp => (heq' n hp).symm)

variable {X : Type*}

namespace CellLaw
variable [MeasurableSpace X] {μ : Measure X} {A : Observers X μ} {C : ℤ → X → ℝ≥0∞}
    (H : CellLaw A C)
include H

private theorem hasCellRate_one (x : X) (r : ℝ) :
    HasCellRate C (A.shift 1 0 x) r ↔ HasCellRate C x r := by
  have hfin : (∀ d : ℤ, C d (A.shift 1 0 x) ≠ ∞) ↔ ∀ d : ℤ, C d x ≠ ∞ := by
    simp only [H.cov]
    exact ⟨fun h d => by simpa using h (d-1), fun h d => h (1+d)⟩
  have hpos : Tendsto (fun n => cellMean C 1 n (A.shift 1 0 x)) atTop (𝓝 r) ↔
      Tendsto (fun n => cellMean C 1 n x) atTop (𝓝 r) := by
    have ht := natMean_tail_iff (fun n => (C (n : ℤ) x).toReal) r
    unfold natMean at ht
    simpa only [cellMean, H.cov, mul_one, Nat.cast_add, Nat.cast_one, add_comm (1:ℤ)] using ht
  have hs (k : ℕ) : 1 + -((k+1 : ℕ) : ℤ) = -(k : ℤ) := by omega
  have hneg : Tendsto (fun n => cellMean C (-1) n (A.shift 1 0 x)) atTop (𝓝 r) ↔
      Tendsto (fun n => cellMean C (-1) n x) atTop (𝓝 r) := by
    have ht := (natMean_tail_iff (fun n => (C (1 + -(n : ℤ)) x).toReal) r).symm
    unfold natMean at ht
    simpa only [cellMean, H.cov, hs, mul_neg_one] using ht
  exact ⟨fun z => ⟨hfin.mp z.finite, hpos.mp z.forward, hneg.mp z.backward⟩,
    fun z => ⟨hfin.mpr z.finite, hpos.mpr z.forward, hneg.mpr z.backward⟩⟩

/-- Both limits and their *values* are intrinsic to the integer observer orbit.
The finiteness clause is transported on all cells simultaneously. -/
theorem hasCellRate_shift (n k : ℤ) (x : X) (r : ℝ) :
    HasCellRate C (A.shift n k x) r ↔ HasCellRate C x r := by
  suffices ht : HasCellRate C (A.shift n 0 x) r ↔ HasCellRate C x r by
    simpa only [A.add, zero_add, add_zero] using (H.hasCellRate_vert k (A.shift n 0 x) r).trans ht
  induction n using Int.induction_on with
  | zero => rw [A.zero]
  | succ n ih =>
    simpa only [A.add, zero_add, add_comm (1 : ℤ)] using (H.hasCellRate_one (A.shift n 0 x) r).trans ih
  | pred n ih =>
    have ht := (H.hasCellRate_one (A.shift (-(n : ℤ)-1) 0 x) r).symm
    simp only [A.add, zero_add, show (1 : ℤ) + (-(n : ℤ) - 1) = -n by omega] at ht
    exact ht.trans ih

/-- The actual numerical rate, not just threshold membership, is unchanged on the
entire integer orbit of any good observer. -/
theorem cellRate_shift_of_hasCellRate {x : X} {r : ℝ} (hx : HasCellRate C x r) (n k : ℤ) :
    cellRate C (A.shift n k x) = cellRate C x :=
  ((H.hasCellRate_shift n k x r).mpr hx).rate_eq.trans hx.rate_eq.symm

/-- An exact integer-translation-equivariant set, not merely invariant modulo Palm null sets. -/
theorem rateEligible_shift (c : ℝ) (n k : ℤ) (x : X) :
    A.shift n k x ∈ rateEligible C c ↔ x ∈ rateEligible C c := by
  simp only [rateEligible, mem_ofPred_eq, H.hasCellRate_shift]

/-- The state-dependent vertical correction in `step` cannot spoil the exact test. -/
theorem preimage_step_rateEligible (c : ℝ) (m b : X → ℝ) (n : ℤ) :
    A.step m b n ⁻¹' rateEligible C c = rateEligible C c := by
  ext x
  exact H.rateEligible_shift c n _ x

/-- Adapter for one pruning stage: take precisely the *newly* deleted lines. The old
retained set need only be invariant modulo Palm null sets. -/
theorem prune_step_intensity_le {m b : X → ℝ} (h : A.LineLaw m b) (hm : Measurable m)
    (hb : Measurable b) (h0 : μ (strip b) ≠ 0) (hfin : μ (strip b) ≠ ∞)
    (hcell : ∫⁻ x in strip b, C 0 x ∂μ ≠ ∞) (c : ℝ)
    {S : Set X} (hS : MeasurableSet S) (hSi : A.step m b 1 ⁻¹' S =ᵐ[μ.restrict (strip b)] S) :
    ∫⁻ x in S \ rateEligible C c, C 0 x ∂μ.restrict (strip b) ≤
      ENNReal.ofReal c * (μ.restrict (strip b)) (S \ rateEligible C c) := by
  have hD := hS.diff (H.measurableSet_rateEligible c)
  apply H.deleted_intensity_le_of_ineligible h hm hb h0 hfin hcell hD.nullMeasurableSet
  · rw [preimage_sdiff, H.preimage_step_rateEligible]
    filter_upwards [hSi] with x hx
    exact propext ((iff_of_eq hx).and Iff.rfl)
  · exact (ae_restrict_mem hD).mono fun _ hx => hx.2

end CellLaw

section RosterWindows

variable {I : Type*} (t : X × I → ℝ) (w : X × I → ℝ≥0∞)

/-- Total weight on *one* half-open physical interval, with no ordering assumption on the
roster and no restriction on multiplicity of marks at a time. -/
def intervalCount (a b : ℝ) (x : X) : ℝ≥0∞ :=
  ∑' i, (Ico a b).indicator (fun _ => w (x,i)) (t (x,i))

theorem intervalCount_cell (d : ℤ) (x : X) :
    intervalCount t w d (d+1) x = cellCount t w d x := rfl

theorem intervalCount_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (x : X) :
    intervalCount t w a c x = intervalCount t w a b x + intervalCount t w b c x := by
  simp only [intervalCount, ← Ico_union_Ico_eq_Ico hab hbc,
    indicator_union_of_disjoint Ico_disjoint_Ico_same, ENNReal.tsum_add]

/-- Reindexing formula even for an arbitrary real time shift, before taking limits.
This identifies the input to a shifted-endpoint stability theorem. -/
theorem intervalCount_relabel_shift {Y J : Type*} {t' : Y × J → ℝ} {w' : Y × J → ℝ≥0∞}
    (x : X) (y : Y) (e : I ≃ J) (s : ℝ)
    (ht : ∀ i, t' (y,e i) = t (x,i) - s) (hw : ∀ i, w' (y,e i) = w (x,i)) (a b : ℝ) :
    intervalCount t' w' a b y = intervalCount t w (a+s) (b+s) x := by
  classical
  unfold intervalCount
  rw [← e.tsum_eq]
  apply tsum_congr
  intro i
  simp only [indicator_apply, ht, hw, mem_Ico]
  congr 1
  exact propext (and_congr le_sub_iff_add_le sub_lt_iff_lt_add)

/-- Partition of `[0,n)`, with no `toReal` and no exceptional set. -/
theorem intervalCount_forward (n : ℕ) (x : X) : intervalCount t w 0 n x =
    ∑ k ∈ Finset.range n, cellCount t w (k : ℤ) x := by
  induction n with
  | zero => simp [intervalCount]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ,
      intervalCount_split t w (b := (n:ℝ)) (by positivity) (by linarith), ih]
    rfl

/-- Partition of `[1-n,1)` (not `[-n,0)`), in the order of the inverse Birkhoff iterates. -/
theorem intervalCount_backward (n : ℕ) (x : X) : intervalCount t w (1-n) 1 x =
    ∑ k ∈ Finset.range n, cellCount t w (-(k : ℤ)) x := by
  induction n with
  | zero => simp [intervalCount]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, intervalCount_split t w (b := 1-(n:ℝ)) (by linarith)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith), ih, add_comm]
    congr 1
    rw [← intervalCount_cell, Int.cast_neg, Int.cast_natCast]
    congr 1 <;> ring

/-- On any point with finite cells, the exact `cellMean`s are genuine real averages of
the whole-window mass, not sums with hidden `toReal ⊤`. -/
theorem intervalCount_means {x : X} (hf : ∀ d, cellCount t w d x ≠ ∞) (n : ℕ) :
    (intervalCount t w 0 n x).toReal / n = cellMean (cellCount t w) 1 n x ∧
    (intervalCount t w (1-n) 1 x).toReal / n = cellMean (cellCount t w) (-1) n x := by
  simp only [intervalCount_forward, intervalCount_backward, ENNReal.toReal_sum (fun _ _ => hf _),
    cellMean, mul_one, mul_neg_one, and_self]

/-- Both averages are taken on the actual event roster with the displayed half-open bounds.
The separate all-cells-finite clause rules out accidental `toReal ⊤` values. -/
abbrev HasWindowRate (x : X) (r : ℝ) : Prop :=
    (∀ d, cellCount t w d x ≠ ∞) ∧
    Tendsto (fun n : ℕ => (intervalCount t w 0 n x).toReal / n) atTop (𝓝 r) ∧
    Tendsto (fun n : ℕ => (intervalCount t w (1-n) 1 x).toReal / n) atTop (𝓝 r)

/-- The actual event-window characterization is pointwise, hence usable for exact eligibility.
No comparison between different real endpoints is assumed. -/
theorem hasCellRate_iff_windows {x : X} {r : ℝ} :
    HasCellRate (cellCount t w) x r ↔ HasWindowRate t w x r := by
  constructor
  · intro z
    exact ⟨z.finite, z.forward.congr (fun n => (intervalCount_means t w z.finite n).1.symm),
      z.backward.congr (fun n => (intervalCount_means t w z.finite n).2.symm)⟩
  · rintro ⟨hf, hp, hn⟩
    exact ⟨hf, hp.congr (fun n => (intervalCount_means t w hf n).1),
      hn.congr (fun n => (intervalCount_means t w hf n).2)⟩

/-- Borel through `CellLaw.measurableSet_rateEligible`, but defined directly by physical
observable data: exact existence of a common rate at least `c` in the two signed windows. -/
theorem mem_rateEligible_iff_windows (x : X) (c : ℝ) :
    x ∈ rateEligible (cellCount t w) c ↔ ∃ r : ℝ, c ≤ r ∧ HasWindowRate t w x r := by
  simp only [rateEligible, mem_ofPred_eq, hasCellRate_iff_windows]

/-- Exact physical interpretation at an arbitrary translated observer. The right side is a
condition *only* on the original roster, with the actual real translation `s` in the bounds.
Comparing these limits to the ones for `s=0` is a separate deterministic endpoint lemma. -/
theorem hasWindowRate_relabel_shift {Y J : Type*} {t' : Y × J → ℝ} {w' : Y × J → ℝ≥0∞}
    (x : X) (y : Y) (e : I ≃ J) (s : ℝ)
    (ht : ∀ i, t' (y,e i) = t (x,i) - s) (hw : ∀ i, w' (y,e i) = w (x,i)) (r : ℝ) :
    HasWindowRate t' w' y r ↔
      (∀ d : ℤ, intervalCount t w ((d:ℝ)+s) ((d:ℝ)+1+s) x ≠ ∞) ∧
      Tendsto (fun n : ℕ => (intervalCount t w s ((n:ℝ)+s) x).toReal / n) atTop (𝓝 r) ∧
      Tendsto (fun n : ℕ => (intervalCount t w (1-(n:ℝ)+s) (1+s) x).toReal / n) atTop (𝓝 r) := by
  simp only [HasWindowRate, ← intervalCount_cell, intervalCount_relabel_shift t w x y e s ht hw, zero_add]

/-- Even outside the good set the canonical numerical version is unchanged under *any*
relabelled vertical change of chart, including real vertical shifts (time unchanged). -/
theorem cellRate_relabel {Y J : Type*} {t' : Y × J → ℝ} {w' : Y × J → ℝ≥0∞}
    (x : X) (y : Y) (e : I ≃ J)
    (ht : ∀ i, t' (y,e i) = t (x,i)) (hw : ∀ i, w' (y,e i) = w (x,i)) :
    cellRate (cellCount t' w') y = cellRate (cellCount t w) x := by
  have h := intervalCount_relabel_shift t w x y e 0 (by simpa using ht) hw
  simp only [cellRate, cellMean, ← intervalCount_cell, h, add_zero]

end RosterWindows
end Erdos101.LinePalm
