import Submission.Net
import Submission.GroupTransfer.Seeds

/-! # Balanced relations on a decision net

An integral relation in the presentation gives a conserved signed flow. The two
flows out of each vertex differ by at most one, so they have compatible signs.
We use the forward order to propagate the sign at the root, then use the level
to detect resets. -/

namespace Erdos1.Rotor.Net

variable {m : ℕ}

/-- The weight at the destination in the presentation: hits reset, misses leave. -/
private def destWeight (D : Net m) (p : Fin m → ℤ) (o : Out m) : ℤ :=
  o.val (p D.root) 0 p

/-- Conservation tested against arbitrary vertex weights. -/
private def Conserved (D : Net m) (l r : Fin m → ℤ) : Prop :=
  ∀ p : Fin m → ℤ, (∑ i, (l i * (p i - destWeight D p (D.left i)) +
    r i * (p i - destWeight D p (D.right i)))) = 0

private theorem dest_dot (D : Net m) (p : Fin m → ℤ) (o : Out m) :
    dotProduct (D.dest o) p = destWeight D p o := by
  cases o <;> simp [dest, destWeight, Out.val, unitVec]

/-- Lift a quotient relation to the presentation and subtract its columns to
obtain the two conserved flows. -/
private theorem flow_of_relation (D : Net m) (e : Fin m → ℤ)
    (h : (∑ i, e i • D.label i) = 0) :
    ∃ k : Fin m → ℤ, Conserved D (fun i => e i - k i) (fun i => -k i) := by
  let S := LinearMap.range D.pres.mulVecLin
  have hm : (∑ i, e i • D.leftCol i) ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (∑ i, e i • D.leftCol i) = 0
    simpa only [map_sum, map_smul, Submodule.mkQ_apply, label] using h
  obtain ⟨k, hk⟩ := LinearMap.mem_range.mp hm
  have hcols : (∑ i, k i • (D.leftCol i + D.rightCol i)) = ∑ i, e i • D.leftCol i := by
    rw [← hk, Matrix.mulVecLin_apply]
    ext j
    simp [Matrix.mulVec, dotProduct, pres, Finset.sum_apply, zsmul_eq_mul, mul_comm, mul_add]
  refine ⟨k, fun p => ?_⟩
  have hp := congrArg (fun v => dotProduct v p) hcols
  simp only [sum_dotProduct, smul_dotProduct, add_dotProduct, leftCol, rightCol,
    sub_dotProduct, dest_dot, unitVec, single_one_dotProduct] at hp
  simp only [zsmul_eq_mul, Int.cast_id] at hp
  calc
    _ = (∑ i, e i * (p i - destWeight D p (D.left i))) -
        ∑ i, k i * ((p i - destWeight D p (D.left i)) +
          (p i - destWeight D p (D.right i))) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := sub_eq_zero.mpr hp.symm

private theorem conserved_neg (D : Net m) {l r : Fin m → ℤ} (hc : Conserved D l r) :
    Conserved D (fun i => -l i) (fun i => -r i) := by
  intro p
  simp only [neg_mul, ← neg_add, Finset.sum_neg_distrib, hc p, neg_zero]

/-- Testing conservation with a coordinate weight gives outflow = inflow at `j`. -/
private theorem flow_at (D : Net m) {l r : Fin m → ℤ} (hc : Conserved D l r) (j : Fin m) :
    l j + r j = ∑ i, (l i * destWeight D (unitVec j) (D.left i) +
      r i * destWeight D (unitVec j) (D.right i)) := by
  have ht : (∑ i, (l i + r i) * unitVec j i) = ∑ i,
      (l i * destWeight D (unitVec j) (D.left i) + r i * destWeight D (unitVec j) (D.right i)) := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← hc (unitVec j)]
    exact Finset.sum_congr rfl fun i _ => by ring
  change dotProduct (l + r) (Pi.single j 1) = _ at ht
  simpa only [dotProduct_single_one, Pi.add_apply] using ht

/-- A nonzero contribution at `j` is either from a strictly earlier vertex or
is a reset into the root. This works both for propagating a sign and a zero. -/
private theorem incoming_property (D : Net m) {i j : Fin m} {o : Out m} {a : ℤ}
    (hf : o.Forward i) (P : ℤ → Prop) (hz : P 0) (hn : i < j → P a)
    (hh : o = .hit → D.root = j → P a) : P (a * destWeight D (unitVec j) o) := by
  cases o with
  | hit =>
    by_cases h : D.root = j
    · simpa [destWeight, Out.val, unitVec, h] using hh rfl h
    · simpa [destWeight, Out.val, unitVec, Pi.single_apply, h] using hz
  | miss => simpa [destWeight, Out.val] using hz
  | next v =>
    by_cases h : v = j
    · subst v
      simpa [destWeight, Out.val, unitVec] using hn hf
    · simpa [destWeight, Out.val, unitVec, Pi.single_apply, h] using hz

/-- Once the total at the root is nonnegative, all flows are nonnegative. -/
private theorem flow_nonneg (D : Net m) {l r : Fin m → ℤ} (hc : Conserved D l r)
    (hd : ∀ i, |l i - r i| ≤ 1) (hr : 0 ≤ l D.root + r D.root) :
    ∀ j, 0 ≤ l j ∧ 0 ≤ r j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have ht : 0 ≤ l j + r j := by
      by_cases h : D.root = j
      · simpa [← h] using hr
      · rw [flow_at D hc j]
        apply Finset.sum_nonneg
        intro i _
        apply add_nonneg
        · exact incoming_property D (D.left_forward i) (0 ≤ ·) le_rfl
            (fun hij => (ih i hij).1) (fun _ hrj => (h hrj).elim)
        · exact incoming_property D (D.right_forward i) (0 ≤ ·) le_rfl
            (fun hij => (ih i hij).2) (fun _ hrj => (h hrj).elim)
    have := abs_le.mp (hd j)
    omega

/-- Total flow on arcs with a specified outcome (used for the two terminals). -/
private def terminalFlow (D : Net m) (l r : Fin m → ℤ) (t : Out m) : ℤ :=
  ∑ i, ((if D.left i = t then l i else 0) + (if D.right i = t then r i else 0))

private def NoFlowTo (D : Net m) (l r : Fin m → ℤ) (t : Out m) : Prop :=
  ∀ i, (D.left i = t → l i = 0) ∧ (D.right i = t → r i = 0)

private theorem noFlowTo_of_zero (D : Net m) {l r : Fin m → ℤ} {t : Out m}
    (hn : ∀ i, 0 ≤ l i ∧ 0 ≤ r i) (ht : terminalFlow D l r t = 0) : NoFlowTo D l r t := by
  have nonneg (o : Out m) {a : ℤ} (ha : 0 ≤ a) : 0 ≤ (if o = t then a else 0) := by
    split <;> omega
  have hpair := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    add_nonneg (nonneg (D.left i) (hn i).1) (nonneg (D.right i) (hn i).2))).mp ht
  intro i
  obtain ⟨hL, hR⟩ := (add_eq_zero_iff_of_nonneg (nonneg (D.left i) (hn i).1)
    (nonneg (D.right i) (hn i).2)).mp (hpair i (Finset.mem_univ _))
  exact ⟨fun h => by simpa only [if_pos h] using hL, fun h => by simpa only [if_pos h] using hR⟩

/-- Constant weight one counts all the flow lost to misses. -/
private theorem miss_total (D : Net m) {l r : Fin m → ℤ} (hc : Conserved D l r) :
    terminalFlow D l r .miss = 0 := by
  have h (o : Out m) (a : ℤ) : a * (1 - destWeight D (fun _ => 1) o) =
      if o = .miss then a else 0 := by cases o <;> simp [destWeight, Out.val]
  simpa only [terminalFlow, h] using hc (fun _ => 1)

/-- With no miss flow, the level telescopes except at hits. Each hit would
have reached level one but is evaluated at the root, of level zero. -/
private theorem hit_total (D : Net m) {l r : Fin m → ℤ} (hc : Conserved D l r)
    (hm : NoFlowTo D l r .miss) : terminalFlow D l r .hit = ∑ i, (l i - r i) := by
  have step (o : Out m) {a t : ℤ} (hs : o.Step D.level t) (hz : o = .miss → a = 0) :
      (if o = .hit then a else 0) = a * (t - destWeight D D.level o) := by
    cases o with
    | hit => simp [destWeight, Out.val, D.root_zero, ← (show 1 = t from hs)]
    | miss => simp [hz rfl]
    | next j => simp [destWeight, Out.val, (show D.level j = t from hs)]
  calc
    terminalFlow D l r .hit = ∑ i, (l i * (D.level i - destWeight D D.level (D.left i)) +
        r i * (D.level i - destWeight D D.level (D.right i)) + (l i - r i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [step _ (D.left_step i) (hm i).1, step _ (D.right_step i) (hm i).2]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, hc D.level, zero_add]

/-- With all resets zero there is no incoming source, even at the root. -/
private theorem zero_of_no_hits (D : Net m) {l r : Fin m → ℤ} (hc : Conserved D l r)
    (hn : ∀ i, 0 ≤ l i ∧ 0 ≤ r i) (hh : NoFlowTo D l r .hit) :
    ∀ j, l j = 0 ∧ r j = 0 := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    apply (add_eq_zero_iff_of_nonneg (hn j).1 (hn j).2).mp
    rw [flow_at D hc j]
    apply Finset.sum_eq_zero
    intro i _
    have hL := incoming_property D (j := j) (D.left_forward i) (· = 0) rfl
      (fun hij => (ih i hij).1) (fun h _ => (hh i).1 h)
    have hR := incoming_property D (j := j) (D.right_forward i) (· = 0) rfl
      (fun hij => (ih i hij).2) (fun h _ => (hh i).2 h)
    rw [hL, hR, add_zero]

private theorem zero_of_oriented (D : Net m) {l r : Fin m → ℤ} (hc : Conserved D l r)
    (hd : ∀ i, |l i - r i| ≤ 1) (hb : (∑ i, (l i - r i)) = 0)
    (hr : 0 ≤ l D.root + r D.root) : ∀ i, l i = 0 ∧ r i = 0 := by
  have hn := flow_nonneg D hc hd hr
  have hm := noFlowTo_of_zero D hn (miss_total D hc)
  have hh := noFlowTo_of_zero D hn ((hit_total D hc hm).trans hb)
  exact zero_of_no_hits D hc hn hh

/-- The labels of a decision net have no nonzero balanced ternary relation. -/
theorem noBalanced {m : ℕ} (D : Net m) : Erdos1.GroupTransfer.NoBalanced D.label := by
  intro e he hb hq
  obtain ⟨k, hc⟩ := flow_of_relation D e hq
  let l := fun i => e i - k i
  let r := fun i => -k i
  change Conserved D l r at hc
  have hd (i) : l i - r i = e i := by simp [l, r]
  have ha (i) : |l i - r i| ≤ 1 := by simpa only [hd] using he i
  have hs : (∑ i, (l i - r i)) = 0 := by simpa only [hd] using hb
  have hz : ∀ i, l i = 0 ∧ r i = 0 := by
    by_cases hr : 0 ≤ l D.root + r D.root
    · exact zero_of_oriented D hc ha hs hr
    · have hneg (i) : -l i - -r i = -(l i - r i) := by ring
      have hz' := zero_of_oriented D (conserved_neg D hc)
        (fun i => by simpa only [hneg, abs_neg] using ha i)
        (by simpa only [hneg, Finset.sum_neg_distrib, neg_eq_zero] using hs) (by omega)
      simpa only [neg_eq_zero] using hz'
  intro i
  rw [← hd i, (hz i).1, (hz i).2, sub_zero]

end Erdos1.Rotor.Net
