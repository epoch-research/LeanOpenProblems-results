import Submission.Coordinates

/-!
# Uniform separation of velocities

Compactness gives finitely many charts away from collisions. The close-pair analysis
uses the anchoring condition to produce a different alternative: a fixed middle gap
and a very thin first pair. The rank argument in `Separation` rules this out.
-/

/- A finite family of fractional charts for uniformly separated quadruples. -/
namespace Four
noncomputable section
open Finset Filter Topology

private lemma small_of_finite {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ < f i := by
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := s.exists_min_image f hs
    obtain ⟨δ, hδ, hlt⟩ := exists_between (hf i hi)
    exact ⟨δ, hδ, fun j hj => hlt.trans_le (hmin j hj)⟩
  · exact ⟨1, one_pos, fun i hi => (hs ⟨i, hi⟩).elim⟩

/-- Avoid the finitely many poles, then shrink the numerator. -/
private lemma bounded_chart (y : Slot → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    ∃ g : Frac, (∀ i, g.den (y i) ≠ 0) ∧ ∀ i, |g.rat (y i)| < 1 := by
  obtain ⟨d, hd⟩ := (Set.finite_range (fun i => -y i / (1 - |y i|))).exists_notMem
  have hden (i : Slot) : y i + d * (1 - |y i|) ≠ 0 := by
    intro h
    by_cases h0 : 1 - |y i| = 0
    · have h1 : y i = 0 := by simpa [h0] using h
      simp [h1] at h0
    exact hd ⟨i, ((eq_div_iff h0).mpr (by linarith)).symm⟩
  obtain ⟨ε, hε, hmin⟩ := small_of_finite univ (fun i => |y i + d * (1 - |y i|)|)
    (fun i _ => abs_pos.mpr (hden i))
  let g : Frac := ⟨0, ε, 1, d, by simpa using hε.ne⟩
  refine ⟨g, fun i => ?_, fun i => ?_⟩
  · simpa [g, Frac.den] using hden i
  · dsimp [g, Frac.rat, Frac.den]
    rw [zero_mul, zero_add, one_mul, abs_div, abs_mul, abs_of_pos hε,
      abs_of_nonneg (sub_nonneg.mpr (hy i))]
    apply (div_lt_one (abs_pos.mpr (hden i))).mpr
    exact (mul_le_of_le_one_right hε.le (sub_le_self _ (abs_nonneg _))).trans_lt
      (hmin i (mem_univ i))

private lemma chart_inj {θ : ℝ} (hθ : 0 < θ) {y : Slot → ℝ} (hy : Gap θ y)
    (g : Frac) (hd : ∀ i, g.den (y i) ≠ 0) : Function.Injective (fun i => g.rat (y i)) := by
  have hne (i j : Slot) (hij : i < j) : g.rat (y i) ≠ g.rat (y j) := by
    intro h
    have he := (div_eq_div_iff (hd i) (hd j)).mp h
    unfold Frac.den at he
    apply (abs_pos.mp (hθ.trans_le (hy i j hij)))
    apply mul_left_cancel₀ (sub_ne_zero.mpr g.nz)
    linear_combination he
  intro i j h
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hne i j hlt h
  · exact hne j i hlt h.symm

/-- Separation holds even when the two coordinates come from different tuples. -/
private structure FarChart where
  g : Frac
  e : Slot ≃ Slot
  gap : ℝ
  pos : 0 < gap
  U : Set (Slot → ℝ)
  good : ∀ x ∈ U, ∀ i, g.den (x i) ≠ 0 ∧ |g.rat (x i)| < 1
  sep : ∀ i j, i < j → ∀ x ∈ U, ∀ z ∈ U, g.rat (x (e i)) + gap ≤ g.rat (z (e j))

private lemma far_neighborhood {θ : ℝ} (hθ : 0 < θ) (y : Slot → ℝ)
    (hy : ∀ i, |y i| ≤ 1) (hg : Gap θ y) : ∃ c : FarChart, c.U ∈ 𝓝 y := by
  obtain ⟨g, hd, hb⟩ := bounded_chart y hy
  let v (i : Slot) := g.rat (y i)
  let e := Tuple.sort v
  have hs : StrictMono (v ∘ e) := (Tuple.monotone_sort v).strictMono_of_injective
    ((chart_inj hθ hg g hd).comp e.injective)
  obtain ⟨δ, hδ, hmin⟩ := small_of_finite (univ.filter fun p : Slot × Slot => p.1 < p.2)
    (fun p => (v (e p.2) - v (e p.1)) / 3)
    (fun _ hp => div_pos (sub_pos.mpr (hs (mem_filter.mp hp).2)) (by norm_num))
  let ok (i : Slot) (z : Slot → ℝ) := g.den (z i) ≠ 0 ∧ |g.rat (z i)| < 1 ∧
    |g.rat (z i) - v i| < δ
  have hU : ∀ᶠ z in 𝓝 y, ∀ i, ok i z := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun z : Slot → ℝ => g.den (z i)) y := by
      unfold Frac.den
      fun_prop
    have hr : ContinuousAt (fun z : Slot → ℝ => g.rat (z i)) y :=
      ContinuousAt.div (f := fun z : Slot → ℝ => g.a * z i + g.b * (1 - |z i|))
        (by fun_prop) hc (hd i)
    refine (hc.eventually_ne (hd i)).and ((hr.abs.tendsto.eventually_lt_const (hb i)).and ?_)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hr.tendsto δ hδ
  refine ⟨⟨g, e, δ, hδ, {z | ∀ i, ok i z}, ?_, ?_⟩, hU⟩
  · exact fun z hz i => ⟨(hz i).1, (hz i).2.1⟩
  · intro i j hij x hx z hz
    have hlt : δ < (v (e j) - v (e i)) / 3 := hmin (i, j) (mem_filter.mpr ⟨mem_univ _, hij⟩)
    linarith only [hlt, (abs_lt.mp (hx (e i)).2.2).2, (abs_lt.mp (hz (e j)).2.2).1]

private lemma far_cover {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : Finset FarChart, ∀ y : Slot → ℝ, (∀ i, |y i| ≤ 1) → Gap θ y →
      ∃ c ∈ C, y ∈ c.U := by
  let S := Set.Icc (fun _ : Slot => (-1 : ℝ)) (fun _ => 1) ∩ {y | Gap θ y}
  have hS : IsCompact S := by
    apply isCompact_Icc.inter_right
    simp only [Gap, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    apply isClosed_le continuous_const
    unfold diam
    fun_prop
  have hsub : S ⊆ ⋃ c : FarChart, interior c.U := by
    intro y hy
    obtain ⟨c, hc⟩ := far_neighborhood hθ y
      (fun i => abs_le.mpr ⟨hy.1.1 i, hy.1.2 i⟩) hy.2
    exact Set.mem_iUnion.mpr ⟨c, mem_interior_iff_mem_nhds.mpr hc⟩
  obtain ⟨C, hC⟩ := hS.elim_finite_subcover (fun c : FarChart => interior c.U)
    (fun _ => isOpen_interior) hsub
  refine ⟨C, fun y hy hg => ?_⟩
  have hyS : y ∈ S := ⟨⟨fun i => (abs_le.mp (hy i)).1, fun i => (abs_le.mp (hy i)).2⟩, hg⟩
  obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp (hC hyS)
  exact ⟨c, hc, interior_subset hyc⟩

/-- The largest chart suffices, with no disjointness assumption on the cover. -/
private lemma large_chart (C : Finset FarChart) (E : Finset P) (hE : E.Nonempty)
    (y : P → Slot → ℝ) (hcov : ∀ p ∈ E, ∃ c ∈ C, y p ∈ c.U) :
    ∃ c ∈ C, ∃ A : Finset P, A ⊆ E ∧ (∀ p ∈ A, y p ∈ c.U) ∧ E.card ≤ C.card * A.card := by
  classical
  let A (c : FarChart) := E.filter fun p => y p ∈ c.U
  have sub : E ⊆ C.biUnion A := by
    intro p hp
    obtain ⟨c, hc, hpc⟩ := hcov p hp
    exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hp, hpc⟩⟩
  obtain ⟨p, hp⟩ := hE
  obtain ⟨c₀, hc₀, _⟩ := hcov p hp
  obtain ⟨c, hc, hmax⟩ := C.exists_max_image (fun a => (A a).card) ⟨c₀, hc₀⟩
  refine ⟨c, hc, A c, filter_subset _ _, fun p hp => (mem_filter.mp hp).2, ?_⟩
  calc
    E.card ≤ (C.biUnion A).card := card_le_card sub
    _ ≤ ∑ a ∈ C, (A a).card := card_biUnion_le
    _ ≤ C.card • (A c).card := sum_le_card_nsmul _ _ _ hmax
    _ = C.card * (A c).card := by simp

private lemma chart_panel (c : FarChart) {δ : ℝ} (hδ : δ ≤ c.gap)
    (T : Table) (n : ℕ) (hsize : ∀ i, (T.F i).card ≤ n) (A : Finset P) (hA : A ⊆ T.E)
    (h : Frac) (hok : ∀ p ∈ A, ∀ i, h.ok (T.slope p i))
    (hc : ∀ p ∈ A, (fun i => cut (h.val (T.slope p i))) ∈ c.U) :
    ∃ T' : Table, (∀ i, (T'.F i).card ≤ n) ∧ A.card ≤ T'.E.card ∧ T'.Bands δ := by
  obtain ⟨k, hk⟩ := c.g.comp h
  have hv (p : P) (hp : p ∈ A) (i : Slot) : k.ok (T.slope p i) ∧
      k.val (T.slope p i) = c.g.rat (cut (h.val (T.slope p i))) := by
    rw [Frac.rat_cut]
    exact hk _ (hok p hp i) (c.g.ok_cut _ (c.good _ (hc p hp) i).1)
  have horder : ∀ i j, i < j → ∀ p ∈ A, ∀ q ∈ A,
      k.val (T.slope p (c.e i)) < k.val (T.slope q (c.e j)) := by
    intro i j hij p hp q hq
    rw [(hv p hp _).2, (hv q hq _).2]
    exact (lt_add_of_pos_right _ c.pos).trans_le (c.sep i j hij _ (hc p hp) _ (hc q hq))
  obtain ⟨T', hs, hcard, src⟩ := panelLemma T n hsize A hA k c.e
    (fun p hp i => (hv p hp i).1) horder
  refine ⟨T', hs, hcard, ?_, ?_⟩
  · intro i l hl
    obtain ⟨p, hp, ep⟩ := src i l hl
    rw [ep, (hv p hp _).2]
    exact (c.good _ (hc p hp) (c.e i)).2.le
  · intro i j hij l hl m hm
    obtain ⟨p, hp, ep⟩ := src i l hl
    obtain ⟨q, hq, eq⟩ := src j m hm
    rw [ep, eq, (hv p hp _).2, (hv q hq _).2]
    exact (add_le_add_right hδ _).trans (c.sep i j hij _ (hc p hp) _ (hc q hq))

/-- A fixed positive projective gap gives a uniform band gap after changing chart
and keeping a positive proportion of the events. -/
theorem farLemma : FarLemma := by
  intro θ hθ
  obtain ⟨C, hC⟩ := far_cover hθ
  obtain ⟨δ, hδ, hmin⟩ := small_of_finite C FarChart.gap (fun c _ => c.pos)
  -- Allow an empty cover: the premise of a nonempty set of events then never holds.
  refine ⟨(C.card : ℝ) + 1, δ, by positivity, hδ, ?_⟩
  intro T n hsize E hE hET h hok hgap
  let y (p : P) (i : Slot) := cut (h.val (T.slope p i))
  obtain ⟨c, hc, A, hAE, hA, hlarge⟩ := large_chart C E hE y
    (fun p hp => hC (y p) (fun i => cut_bound _) (hgap p hp))
  obtain ⟨T', hs, hcard, hb⟩ := chart_panel c (hmin c hc).le T n hsize A (hAE.trans hET)
    h (fun p hp => hok p (hAE hp)) hA
  refine ⟨T', hs, ?_, hb⟩
  have hle : E.card ≤ (C.card + 1) * T'.E.card :=
    hlarge.trans (Nat.mul_le_mul (Nat.le_succ _) hcard)
  exact_mod_cast hle

end
end Four

/- A uniform fractional chart for anchored quadruples with a close pair. -/
namespace Four
noncomputable section
open Filter Topology

namespace CloseProof

/-- The linear form vanishing on the direction `(u, 1 - |u|)`. -/
private def L (u x : ℝ) : ℝ := x * (1 - |u|) - (1 - |x|) * u

private lemma line_zero {u x : ℝ} (hu : |u| ≤ 1) (hx : |x| ≤ 1) (h : L u x = 0) :
    x = u ∨ |x| = 1 ∧ |u| = 1 := by
  unfold L at h
  have he := congrArg abs (sub_eq_zero.mp h)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu),
    abs_of_nonneg (sub_nonneg.mpr hx)] at he
  have ha : |x| = |u| := by linarith
  rw [ha] at h
  rcases eq_or_ne |u| 1 with hu' | hu'
  · exact Or.inr ⟨ha.trans hu', hu'⟩
  · exact Or.inl (mul_right_cancel₀ (sub_ne_zero.mpr hu'.symm)
      (by linarith : x * (1 - |u|) = u * (1 - |u|)))

private lemma diam_zero {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y)
    (h : diam x y = 0) : x = y ∨ x = -1 ∧ y = 1 := by
  rcases line_zero hy hx (abs_eq_zero.mp h) with e | ⟨e, f⟩
  · exact .inl e
  rcases (abs_eq zero_le_one).mp e with h₁ | h₁ <;>
    rcases (abs_eq zero_le_one).mp f with h₂ | h₂ <;> first | tauto | (left; linarith)

/-- For a fixed cut and fixed slots, all exact pairs have the same direction.
Only outer slots in different sign halves can meet at opposite endpoints. -/
private lemma center (i j k l : Slot) (c : ℝ) (hc : |c| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 1 ∧ ∀ y : Slot → ℝ, Anch i j y → y k ≤ c → c ≤ y l →
      diam (y k) (y l) = 0 → L u (y k) = 0 ∧ L u (y l) = 0 := by
  by_cases h : k < 2 ∧ 2 ≤ l ∧ ¬(k = i ∨ k = j) ∧ ¬(l = i ∨ l = j)
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy hk hl hd
    have hn : y k ≠ y l := by
      have h₁ := (hy k).2
      have h₂ := (hy l).2
      rw [if_pos h.1, if_neg h.2.2.1] at h₁
      rw [if_neg (not_lt.mpr h.2.1)] at h₂
      rw [abs_of_nonpos h₁.1] at h₁
      linarith [h₁.2, h₂.1]
    obtain ⟨e, f⟩ := (diam_zero (hy k).1 (hy l).1 (hk.trans hl) hd).resolve_left hn
    norm_num [L, e, f]
  · refine ⟨c, hc, ?_⟩
    intro y hy hk hl hd
    rcases diam_zero (hy k).1 (hy l).1 (hk.trans hl) hd with e | ⟨e, f⟩
    · have e₁ : y k = c := by linarith
      have e₂ : y l = c := by linarith
      simp [L, e₁, e₂, mul_comm]
    · have h₁ := hy k
      have h₂ := hy l
      norm_num [e] at h₁
      norm_num [f] at h₂
      exact (h ⟨h₁.1, h₂.1, not_or.mpr h₁.2, not_or.mpr h₂.2⟩).elim

/-- The endpoints admit only the two outer slots, zero only the two inner slots,
and every other direction only the two slots of its sign. -/
private lemma only_pair {i j k l : Slot} (hij : i ≠ j) (hkl : k < l) {u : ℝ}
    (hu : |u| ≤ 1) {y : Slot → ℝ} (hy : Anch i j y) (hk : L u (y k) = 0)
    (hl : L u (y l) = 0) (s : Slot) (hs : L u (y s) = 0) : s = k ∨ s = l := by
  by_cases he : |u| = 1
  · have outer (t : Slot) (ht : L u (y t) = 0) : ¬(t = i ∨ t = j) := by
      intro hi
      have ha : |y t| = 1 := (line_zero hu (hy t).1 ht).elim (fun e => e.symm ▸ he) And.left
      have hb := (hy t).2.2
      rw [if_pos hi, ha] at hb
      norm_num at hb
    have h₁ := outer k hk
    have h₂ := outer l hl
    have h₃ := outer s hs
    unfold Slot at *
    omega
  have eq (t : Slot) (ht : L u (y t) = 0) : y t = u :=
    (line_zero hu (hy t).1 ht).resolve_right fun h => he h.2
  by_cases hz : u = 0
  · have inner (t : Slot) (ht : L u (y t) = 0) : t = i ∨ t = j := by
      by_contra hi
      have hb := (hy t).2.2
      rw [if_neg hi, eq t ht, hz] at hb
      norm_num at hb
    have h₁ := inner k hk
    have h₂ := inner l hl
    have h₃ := inner s hs
    unfold Slot at *
    omega
  have side (t : Slot) (ht : L u (y t) = 0) : t < 2 ↔ u < 0 := by
    have hb := (hy t).2.1
    rw [eq t ht] at hb
    split at hb
    · exact iff_of_true ‹_› (lt_of_le_of_ne hb hz)
    · exact iff_of_false ‹_› (not_lt.mpr hb)
  have h₁ := (side k hk).trans (side l hl).symm
  have h₂ := (side l hl).trans (side s hs).symm
  unfold Slot at *
  omega

private lemma compact_anch (i j : Slot) : IsCompact {y | Anch i j y} := by
  refine (isCompact_Icc (a := fun _ : Slot => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset ?_ ?_
  · simp only [Anch, Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun t => ?_
    split_ifs <;> exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  · intro y hy
    exact ⟨fun t => (abs_le.mp (hy t).1).1, fun t => (abs_le.mp (hy t).1).2⟩

private def exactPairs (i j k l : Slot) (c : ℝ) : Set (Slot → ℝ) :=
  {y | Anch i j y ∧ y k ≤ c ∧ c ≤ y l ∧ diam (y k) (y l) = 0}

private lemma compact_exact (i j k l : Slot) (c : ℝ) : IsCompact (exactPairs i j k l c) := by
  simp only [exactPairs, Set.ofPred_and]
  refine (compact_anch i j).inter_right ((isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_eq ?_ continuous_const)))
  unfold diam
  fun_prop

/- Use `H` as the complementary coordinate. We keep `D` and `R` defined even at
parameter zero to study their behavior away from the center. -/
private def H (u x : ℝ) : ℝ := u * x + (1 - |u|) * (1 - |x|)
private def D (u t x : ℝ) : ℝ := L u x + t * H u x
private def R (u t x : ℝ) : ℝ := ((L u x - t * H u x) / 2) / D u t x

private lemma norm_pos (x : ℝ) : 0 < x ^ 2 + (1 - |x|) ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

private lemma chart (u t : ℝ) (ht : 0 < t) :
    ∃ g : Frac, ∀ x, g.den x = D u t x ∧ g.rat x = R u t x := by
  let w := 1 - |u|
  let g : Frac := {
    a := (w - t * u) / 2
    b := (-u - t * w) / 2
    c := w + t * u
    d := -u + t * w
    nz := by
      apply sub_ne_zero.mp
      intro he
      apply (mul_pos ht (norm_pos u)).ne'
      unfold w at he
      linear_combination he }
  refine ⟨g, fun x => ?_⟩
  have hd : g.den x = D u t x := by
    dsimp [g, w, Frac.den, D, L, H]
    ring
  refine ⟨hd, ?_⟩
  rw [Frac.rat, hd, R]
  congr 1
  dsimp [g, w, L, H]
  ring

private lemma at_center {u t x : ℝ} (ht : 0 < t) (hx : L u x = 0) :
    D u t x ≠ 0 ∧ R u t x = -1/2 := by
  have hn : 0 < (L u x) ^ 2 + (H u x) ^ 2 := by
    rw [show (L u x) ^ 2 + (H u x) ^ 2 =
      (u ^ 2 + (1 - |u|) ^ 2) * (x ^ 2 + (1 - |x|) ^ 2) by unfold L H; ring]
    exact mul_pos (norm_pos u) (norm_pos x)
  have hh : H u x ≠ 0 := by
    intro he
    simp [hx, he] at hn
  have hd : D u t x ≠ 0 := by simpa only [D, hx, zero_add] using mul_ne_zero ht.ne' hh
  refine ⟨hd, ?_⟩
  rw [R, div_eq_iff hd, D, hx]
  ring

private lemma off_center {u : ℝ} {y : Slot → ℝ} {s : Slot} (hs : L u (y s) ≠ 0) :
    ∀ᶠ z : ℝ × (Slot → ℝ) in 𝓝 (0, y),
      D u z.1 (z.2 s) ≠ 0 ∧ |R u z.1 (z.2 s) - 1/2| < 1/8 := by
  have hd : D u 0 (y s) ≠ 0 := by simpa [D] using hs
  have he : R u 0 (y s) = 1/2 := by
    rw [R, div_eq_iff hd, D]
    ring
  have hc : ContinuousAt (fun z : ℝ × (Slot → ℝ) => D u z.1 (z.2 s)) (0, y) := by
    unfold D L H
    fun_prop
  have hf : ContinuousAt (fun z : ℝ × (Slot → ℝ) =>
      (L u (z.2 s) - z.1 * H u (z.2 s)) / 2) (0, y) := by
    unfold L H
    fun_prop
  have hr : ContinuousAt (fun z : ℝ × (Slot → ℝ) => R u z.1 (z.2 s)) (0, y) := hf.div hc hd
  refine (hc.eventually_ne hd).and ?_
  simpa only [Real.dist_eq, he] using Metric.tendsto_nhds.mp hr.tendsto (1/8) (by norm_num)

private def Good (a : ℝ) (k l : Slot) (g : Frac) (y : Slot → ℝ) : Prop :=
  ∀ s : Slot, g.den (y s) ≠ 0 ∧
    (if s = k ∨ s = l then |g.rat (y s) + 1/2| < min (1/8) (a/2)
     else |g.rat (y s) - 1/2| < 1/8)

/-- Compactness gives one small positive parameter working on every exact tuple. -/
private lemma exact_chart {a : ℝ} (ha : 0 < a) {i j k l : Slot} (hij : i ≠ j) (hkl : k < l)
    {c : ℝ} (hc : |c| ≤ 1) : ∃ g : Frac, ∀ y ∈ exactPairs i j k l c, Good a k l g y := by
  obtain ⟨u, hu, he⟩ := center i j k l c hc
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ exactPairs i j k l c, ∀ s : Slot, ¬(s = k ∨ s = l) →
      D u t (y s) ≠ 0 ∧ |R u t (y s) - 1/2| < 1/8 := by
    refine (compact_exact i j k l c).eventually_forall_of_forall_eventually ?_
    intro y hy
    obtain ⟨hk, hl⟩ := he y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
    rw [eventually_all]
    intro s
    rw [eventually_all]
    intro hs
    exact off_center fun h => hs (only_pair hij hkl hu hy.1 hk hl s h)
  obtain ⟨t, ht, ht'⟩ := ev.exists_gt
  obtain ⟨g, hg⟩ := chart u t ht
  refine ⟨g, ?_⟩
  intro y hy s
  rw [(hg _).1, (hg _).2]
  split
  · rename_i hs
    obtain ⟨hk, hl⟩ := he y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
    have h₀ : L u (y s) = 0 := by rcases hs with rfl | rfl <;> assumption
    obtain ⟨hd, hr⟩ := at_center ht h₀
    refine ⟨hd, ?_⟩
    rw [hr, neg_div, neg_add_cancel, abs_zero, lt_min_iff]
    constructor <;> positivity
  · exact ht' y hy s ‹_›

private lemma good_near {a : ℝ} {k l : Slot} {g : Frac} {y : Slot → ℝ}
    (h : Good a k l g y) : ∀ᶠ z in 𝓝 y, Good a k l g z := by
  unfold Good
  rw [eventually_all]
  intro s
  obtain ⟨hd, hb⟩ := h s
  have hc : ContinuousAt (fun z : Slot → ℝ => g.den (z s)) y := by
    unfold Frac.den
    fun_prop
  have hr : ContinuousAt (fun z : Slot → ℝ => g.rat (z s)) y :=
    ContinuousAt.div (f := fun z : Slot → ℝ => g.a * z s + g.b * (1 - |z s|))
      (by fun_prop) hc hd
  have hh : ContinuousAt (fun _ : Slot → ℝ => (1 : ℝ) / 2) y := continuousAt_const
  refine (hc.eventually_ne hd).and ?_
  by_cases hs : s = k ∨ s = l
  · simp only [if_pos hs] at hb ⊢
    exact (hr.add hh).abs.tendsto.eventually_lt_const hb
  · simp only [if_neg hs] at hb ⊢
    exact (hr.sub hh).abs.tendsto.eventually_lt_const hb

private def Works (a : ℝ) (i j k l : Slot) (θ c : ℝ) : Prop :=
  ∃ g : Frac, ∀ y : Slot → ℝ, Anch i j y → y k ≤ c → c ≤ y l →
    diam (y k) (y l) < θ → Good a k l g y

/-- The exact chart still works when we move the cut and allow small diameter:
use openness on the exact tuples and a closed constraint on all the others. -/
private lemma near_cut {a : ℝ} (ha : 0 < a) {i j k l : Slot} (hij : i ≠ j) (hkl : k < l)
    {c : ℝ} (hc : |c| ≤ 1) : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, c), Works a i j k l z.1 z.2 := by
  obtain ⟨g, hg⟩ := exact_chart ha hij hkl hc
  have ev : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, c), ∀ y ∈ {y | Anch i j y}, y k ≤ z.2 → z.2 ≤ y l →
      diam (y k) (y l) < z.1 → Good a k l g y := by
    refine (compact_anch i j).eventually_forall_of_forall_eventually ?_
    intro y hy
    let S := {z : (ℝ × ℝ) × (Slot → ℝ) |
      z.2 k ≤ z.1.2 ∧ z.1.2 ≤ z.2 l ∧ diam (z.2 k) (z.2 l) ≤ z.1.1}
    by_cases h : ((0, c), y) ∈ S
    · have hd : diam (y k) (y l) = 0 := le_antisymm h.2.2 (abs_nonneg _)
      have hb := hg y ⟨hy, h.1, h.2.1, hd⟩
      exact (continuousAt_snd.tendsto.eventually (good_near hb)).mono fun _ hz _ _ _ => hz
    · have hS : IsClosed S := by
        simp only [S, Set.ofPred_and]
        refine (isClosed_le (by fun_prop) (by fun_prop)).inter
          ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le ?_ (by fun_prop)))
        unfold diam
        fun_prop
      have hn : ∀ᶠ z in 𝓝 (((0 : ℝ), c), y), z ∉ S := hS.isOpen_compl.mem_nhds h
      exact hn.mono fun _ hz hk hl hd => (hz ⟨hk, hl, hd.le⟩).elim
  exact ev.mono fun _ hz => ⟨g, hz⟩

end CloseProof

open CloseProof in
/-- One positive diameter threshold works for every choice of slots and cut. -/
theorem closeLemma : CloseLemma := by
  intro a ha
  have ev : ∀ᶠ θ : ℝ in 𝓝 0, ∀ i j k l : Slot, i ≠ j → k < l →
      ∀ c ∈ Set.Icc (-1 : ℝ) 1, Works a i j k l θ c := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_all.2 fun k => eventually_all.2 fun l =>
      eventually_all.2 fun hij => eventually_all.2 fun hkl => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro c hc
    exact near_cut ha hij hkl (abs_le.mpr hc)
  obtain ⟨θ, hθ, h⟩ := ev.exists_gt
  exact ⟨θ, hθ, fun i j k l hij hkl c hc => h i j k l hij hkl c (abs_le.mp hc)⟩

end
end Four

/- Normalize the anchored events. Either a positive proportion has a uniform
projective gap, or a close pair of families gives a forbidden thin panel. -/

namespace Four
noncomputable section
open Finset

private lemma common_choice {α : Type} [Fintype α] [Nonempty α]
    {E : Finset P} {b : ℝ} (hb : 0 < b) (hsize : (Fintype.card α : ℝ) * b ≤ E.card)
    {R : P → α → Prop} (hR : ∀ p ∈ E, ∃ c, R p c) :
    ∃ (c : α) (A : Finset P), A ⊆ E ∧ A.Nonempty ∧ b ≤ A.card ∧ ∀ p ∈ A, R p c := by
  classical
  choose! f hf using hR
  have havg : (univ : Finset α).card • b ≤ (E.card : ℝ) := by
    rwa [nsmul_eq_mul, card_univ]
  obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := f) (fun _ _ => mem_univ _) univ_nonempty havg
  refine ⟨c, E.filter (fun p => f p = c), filter_subset _ _,
    card_pos.mp (Nat.cast_pos.mp (hb.trans_le hc)), hc, ?_⟩
  intro p hp
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  rw [← he]
  exact hf p hp

/-- Use one color for a separated tuple and the other sixteen for witnesses
of a failed gap. -/
private lemma gap_or_pair (θ : ℝ) (y : P → Slot → ℝ) {E : Finset P} {b : ℝ}
    (hb : 0 < b) (hsize : 17 * b ≤ E.card) :
    ∃ A : Finset P, A ⊆ E ∧ A.Nonempty ∧ b ≤ A.card ∧
      ((∀ p ∈ A, Gap θ (y p)) ∨
       ∃ k l : Slot, k < l ∧ ∀ p ∈ A, diam (y p k) (y p l) < θ) := by
  let R (p : P) : Option (Slot × Slot) → Prop
    | none => Gap θ (y p)
    | some (k, l) => k < l ∧ diam (y p k) (y p l) < θ
  have hR (p : P) (_ : p ∈ E) : ∃ c, R p c := by
    by_cases h : Gap θ (y p)
    · exact ⟨none, h⟩
    unfold Gap at h
    push Not at h
    obtain ⟨k, l, hkl, hd⟩ := h
    exact ⟨some (k, l), hkl, hd⟩
  have hcard : (Fintype.card (Option (Slot × Slot)) : ℝ) * b ≤ E.card := by
    norm_num [Slot, Fintype.card_option, Fintype.card_prod]
    exact hsize
  obtain ⟨c, A, hAE, hA, hcount, hc⟩ := common_choice hb hcard hR
  refine ⟨A, hAE, hA, hcount, ?_⟩
  rcases c with _ | ⟨k, l⟩
  · exact Or.inl hc
  · obtain ⟨p, hp⟩ := hA
    exact Or.inr ⟨k, l, (hc p hp).1, fun q hq => (hc q hq).2⟩

private lemma slope_cross {T : Table} {p q : P} (hp : p ∈ T.E) (hq : q ∈ T.E)
    {i j : Slot} (hij : i < j) : T.slope p i < T.slope q j := by
  obtain ⟨l, hl, _, el⟩ := T.slope_mem hp i
  obtain ⟨m, hm, _, em⟩ := T.slope_mem hq j
  rw [← el, ← em]
  exact T.ordered i j hij l hl m hm

private lemma slot_separator {T : Table} {E : Finset P} (hE : E.Nonempty) (hET : E ⊆ T.E)
    {h : Frac} (hh : StrictMono h.val) {k l : Slot} (hkl : k < l) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ p ∈ E, cut (h.val (T.slope p k)) ≤ c ∧ c ≤ cut (h.val (T.slope p l)) := by
  obtain ⟨r, hr, hmax⟩ := exists_max_image E (fun p => cut (h.val (T.slope p k))) hE
  exact ⟨_, cut_bound _, fun p hp => ⟨hmax p hp,
    (cut_strict (hh (slope_cross (hET hr) (hET hp) hkl))).le⟩⟩

private lemma val_diff_mul (g : Frac) {x y : ℝ} (hx : g.ok x) (hy : g.ok y) :
    (g.val x - g.val y) * ((g.c * x + g.d) * (g.c * y + g.d)) =
      (g.a * g.d - g.b * g.c) * (x - y) := by
  rw [Frac.val, Frac.val, div_sub_div _ _ hx hy, div_mul_cancel₀ _ (mul_ne_zero hx hy)]
  ring

/-- Comparing two pairs with the same order and matching denominator signs
cancels the orientation of the projective chart. -/
private lemma comparison_product (g : Frac) {x y u v : ℝ}
    (hx : g.ok x) (hy : g.ok y) (hu : g.ok u) (hv : g.ok v)
    (hord : 0 < (x - y) * (u - v))
    (h₁ : 0 < (g.c * x + g.d) * (g.c * u + g.d))
    (h₂ : 0 < (g.c * y + g.d) * (g.c * v + g.d)) :
    0 < (g.val x - g.val y) * (g.val u - g.val v) := by
  have h := mul_pos (mul_self_pos.mpr (sub_ne_zero.mpr g.nz)) hord
  rw [mul_mul_mul_comm, ← val_diff_mul g hx hy, ← val_diff_mul g hu hv,
    mul_mul_mul_comm] at h
  have hden := mul_pos h₁ h₂
  rw [mul_mul_mul_comm] at hden
  exact (mul_pos_iff_of_pos_right hden).mp h

/-- On a common denominator-sign pattern, sorting one event orders the
families even for comparisons between different events. -/
private lemma sort_panel {T : Table} {E : Finset P} (hET : E ⊆ T.E) {b : ℝ}
    (hb : 0 < b) (hsize : 16 * b ≤ E.card) (g : Frac)
    (hok : ∀ p ∈ E, ∀ i, g.ok (T.slope p i)) :
    ∃ (A : Finset P) (e : Slot ≃ Slot), A ⊆ E ∧ A.Nonempty ∧ b ≤ A.card ∧
      ∀ i j, i < j → ∀ p ∈ A, ∀ q ∈ A, g.val (T.slope p (e i)) < g.val (T.slope q (e j)) := by
  let color (p : P) := univ.filter fun i => 0 < g.c * T.slope p i + g.d
  have hcard : (Fintype.card (Finset Slot) : ℝ) * b ≤ E.card := by
    norm_num [Slot, Fintype.card_finset]
    exact hsize
  obtain ⟨s, A, hAE, hA, hcount, heq⟩ := common_choice hb hcard
    (R := fun p c => color p = c) (fun p _ => ⟨_, rfl⟩)
  obtain ⟨r, hr⟩ := hA
  have hpos (p : P) (hp : p ∈ A) (i : Slot) :
      0 < (g.c * T.slope r i + g.d) * (g.c * T.slope p i + g.d) := by
    have he : i ∈ color r ↔ i ∈ color p := by rw [heq r hr, heq p hp]
    simp only [color, mem_filter, mem_univ, true_and] at he
    rcases lt_or_gt_of_ne (hok r (hAE hr) i) with hn | hn
    · exact mul_pos_of_neg_of_neg hn
        (lt_of_le_of_ne (le_of_not_gt (mt he.mpr hn.not_gt)) (hok p (hAE hp) i))
    · exact mul_pos hn (he.mp hn)
  let v (i : Slot) := g.val (T.slope r i)
  let e := Tuple.sort v
  refine ⟨A, e, hAE, ⟨r, hr⟩, hcount, ?_⟩
  intro i j hij p hp q hq
  have hAT := hAE.trans hET
  have hm : 0 < (T.slope r (e j) - T.slope r (e i)) * (T.slope q (e j) - T.slope p (e i)) := by
    rcases lt_or_gt_of_ne (e.injective.ne hij.ne) with hlt | hlt
    · exact mul_pos (sub_pos.mpr (slope_cross (hAT hr) (hAT hr) hlt))
        (sub_pos.mpr (slope_cross (hAT hp) (hAT hq) hlt))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (slope_cross (hAT hr) (hAT hr) hlt))
        (sub_neg.mpr (slope_cross (hAT hq) (hAT hp) hlt))
  have himg := comparison_product g (hok r (hAE hr) _) (hok r (hAE hr) _)
    (hok q (hAE hq) _) (hok p (hAE hp) _) hm (hpos q hq _) (hpos p hp _)
  exact sub_pos.mp (pos_of_mul_pos_right himg (sub_nonneg.mpr (Tuple.monotone_sort v hij.le)))

private def clustered (a : ℝ) (k l i : Slot) (x : ℝ) : Prop :=
  if i = k ∨ i = l then |x + 1/2| < min (1/8) (a/2) else |x - 1/2| < 1/8

private lemma initial_two : ∀ u v : Slot, u ≠ v →
    (∀ i j : Slot, i < j → j = u ∨ j = v → i = u ∨ i = v) →
    ∀ i : Slot, i = u ∨ i = v ↔ i < 2 := by decide

/-- The two slots in the negative cluster must be the initial two in sorted order. -/
private lemma cluster_indices {a : ℝ} {k l : Slot} (hkl : k < l)
    (e : Slot ≃ Slot) (v : Slot → ℝ) (hv : StrictMono v)
    (hc : ∀ i, clustered a k l (e i) (v i)) :
    ∀ i, e i = k ∨ e i = l ↔ i < 2 := by
  have hneg (i : Slot) : e i = k ∨ e i = l ↔ v i < 0 := by
    have hi := hc i
    unfold clustered at hi
    split_ifs at hi with he
    · exact iff_of_true he (by linarith only [(abs_lt.mp (lt_min_iff.mp hi).1).2])
    · exact iff_of_false he (by linarith only [(abs_lt.mp hi).1])
  have hinit (i j : Slot) (hij : i < j) (hj : e j = k ∨ e j = l) : e i = k ∨ e i = l :=
    (hneg i).mpr ((hv hij).trans ((hneg j).mp hj))
  simp only [← e.eq_symm_apply] at hinit ⊢
  exact initial_two _ _ (e.symm.injective.ne hkl.ne) hinit

private lemma mid_thin {a : ℝ} {T : Table}
    (h : ∀ i, ∀ l ∈ T.F i,
      if i < 2 then |l.1 + 1/2| < min (1/8) (a/2) else |l.1 - 1/2| < 1/8) :
    T.Mid (1/2) ∧ T.Thin a := by
  have left (i : Slot) (hi : i < 2) (l : P) (hl : l ∈ T.F i) :
      |l.1 + 1/2| < 1/8 ∧ |l.1 + 1/2| < a/2 := by
    simpa only [if_pos hi, lt_min_iff] using h i l hl
  have right (i : Slot) (hi : ¬i < 2) (l : P) (hl : l ∈ T.F i) : |l.1 - 1/2| < 1/8 := by
    simpa only [if_neg hi] using h i l hl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i l hl
    rw [abs_le]
    by_cases hi : i < 2
    · obtain ⟨h₁, h₂⟩ := abs_lt.mp (left i hi l hl).1
      constructor <;> linarith only [h₁, h₂]
    · obtain ⟨h₁, h₂⟩ := abs_lt.mp (right i hi l hl)
      constructor <;> linarith only [h₁, h₂]
  · intro l hl m hm
    linarith only [(abs_lt.mp (left 1 (by decide) l hl).1).2,
      (abs_lt.mp (right 2 (by decide) m hm)).1]
  · intro l hl m hm
    linarith only [(abs_lt.mp (left 0 (by decide) l hl).2).1,
      (abs_lt.mp (left 1 (by decide) m hm).2).2]

/-- Compose the charts and pass to a common ordering before applying the
panel lemma. The line witnesses transfer the cluster bounds to the whole panel. -/
private lemma close_panel {T : Table} {n : ℕ} (hsize : ∀ i, (T.F i).card ≤ n)
    {E : Finset P} (hET : E ⊆ T.E) {b : ℝ} (hb : 0 < b) (hcount : 16 * b ≤ E.card)
    {a : ℝ} {k l : Slot} (hkl : k < l) (h g : Frac)
    (hok : ∀ p ∈ E, ∀ i, h.ok (T.slope p i))
    (hclose : ∀ p ∈ E, ∀ i, g.den (cut (h.val (T.slope p i))) ≠ 0 ∧
      clustered a k l i (g.rat (cut (h.val (T.slope p i))))) :
    ∃ T' : Table, (∀ i, (T'.F i).card ≤ n) ∧ b ≤ T'.E.card ∧ T'.Mid (1/2) ∧ T'.Thin a := by
  obtain ⟨f, hf⟩ := g.comp h
  have hc (p : P) (hp : p ∈ E) (i : Slot) :
      f.ok (T.slope p i) ∧ clustered a k l i (f.val (T.slope p i)) := by
    obtain ⟨hd, hnear⟩ := hclose p hp i
    obtain ⟨hfok, heq⟩ := hf _ (hok p hp i) (g.ok_cut _ hd)
    rw [Frac.rat_cut] at hnear
    exact ⟨hfok, heq.symm ▸ hnear⟩
  obtain ⟨A, e, hAE, hA, hcard, horder⟩ := sort_panel hET hb hcount f
    (fun p hp i => (hc p hp i).1)
  obtain ⟨r, hr⟩ := hA
  have hlow := cluster_indices hkl e (fun i => f.val (T.slope r (e i)))
    (fun _ _ hij => horder _ _ hij r hr r hr) (fun i => (hc r (hAE hr) (e i)).2)
  obtain ⟨T', hs, hle, src⟩ := panelLemma T n hsize A (hAE.trans hET) f e
    (fun p hp i => (hc p (hAE hp) i).1) horder
  refine ⟨T', hs, hcard.trans (Nat.cast_le.mpr hle), mid_thin ?_⟩
  intro i m hm
  obtain ⟨p, hp, heq⟩ := src i m hm
  rw [heq]
  simpa only [clustered, hlow] using (hc p (hAE hp) (e i)).2

private lemma cut_scale {x τ : ℝ} (hτ : 0 < τ) :
    (|x| < τ → |cut (x / τ)| ≤ 1/2) ∧ (τ < |x| → 1/2 ≤ |cut (x / τ)|) := by
  rw [cut, abs_div, abs_of_pos (by positivity : 0 < 1 + |x / τ|), abs_div, abs_of_pos hτ]
  constructor
  · intro hx
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_one hτ).mpr hx.le]
  · intro hx
    rw [le_div_iff₀ (by positivity)]
    linarith only [(one_le_div hτ).mpr hx.le]

/-- Place the selected origin at zero and the common radius at one before cutting. -/
private lemma anchor_chart {T : Table} {E : Finset P} {o τ : ℝ} {i j : Slot} (hτ : 0 < τ)
    (ho : ∀ p ∈ E, ∀ k, if k < (2 : Slot) then T.slope p k < o else o < T.slope p k)
    (hnear : ∀ p ∈ E, ∀ k,
      if k = i ∨ k = j then |T.slope p k - o| < τ else τ < |T.slope p k - o|) :
    ∃ h : Frac, StrictMono h.val ∧ (∀ x, h.ok x) ∧
      ∀ p ∈ E, Anch i j (fun k => cut (h.val (T.slope p k))) := by
  let h : Frac := ⟨1, -o, 0, τ, by simpa using hτ.ne'⟩
  have hv (x : ℝ) : h.val x = (x - o) / τ := by simp [h, Frac.val, sub_eq_add_neg]
  have hm : StrictMono h.val := by
    intro x y hxy
    rw [hv, hv, div_lt_div_iff_of_pos_right hτ, sub_lt_sub_iff_right]
    exact hxy
  have hok (x : ℝ) : h.ok x := by simpa [h, Frac.ok] using hτ.ne'
  refine ⟨h, hm, hok, ?_⟩
  intro p hp k
  refine ⟨cut_bound _, ?_, ?_⟩
  · have hzero : cut (h.val o) = 0 := by simp [hv, cut]
    have hs := ho p hp k
    split_ifs at hs ⊢
    · exact (cut_strict (hm hs)).le.trans hzero.le
    · exact hzero.ge.trans (cut_strict (hm hs)).le
  · have hs := hnear p hp k
    simp only [hv]
    split_ifs at hs ⊢
    · exact (cut_scale hτ).1 hs
    · exact (cut_scale hτ).2 hs

/-- A positive density of raw events yields a positive density in uniformly
separated bands, since the alternative would force a thin panel. -/
theorem denseBands (hf : FarLemma) (hc : CloseLemma) (hn : NoCollapse) : DenseRaw → DenseBands := by
  rintro ⟨δ, hδ, hraw⟩
  obtain ⟨δ', hδ', N₁, hanchor⟩ := anchor δ hδ
  let ε := δ' / 17
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨a, ha, N₂, hno⟩ := hn (ε / 16) (by positivity)
  obtain ⟨θ, hθ, hclose⟩ := hc a ha
  obtain ⟨K, g, hK, hg, hfar⟩ := hf θ hθ
  refine ⟨ε / K, g, by positivity, hg, ?_⟩
  intro N
  obtain ⟨n, hn, T, hbig⟩ := hraw (max (max N N₁) (max N₂ 1))
  have hn₀ : 0 < n := by omega
  obtain ⟨E, o, τ, i, j, hET, hcard, hτ, hij, ho, hnear⟩ := hanchor n (by omega) T hbig
  obtain ⟨h, hm, hok, hanch⟩ := anchor_chart hτ ho hnear
  let y (p : P) (s : Slot) := cut (h.val (T.slope p s))
  have hsize : 17 * (ε * (n : ℝ)^2) ≤ E.card := by
    apply le_trans (le_of_eq _) hcard
    unfold ε
    ring
  obtain ⟨A, hAE, hA, hcount, halt⟩ := gap_or_pair θ y (by positivity) hsize
  have hAT := hAE.trans hET
  refine ⟨n, by omega, ?_⟩
  rcases halt with hgap | ⟨k, l, hkl, hdiam⟩
  · obtain ⟨T', hs, hle, hband⟩ := hfar T n hbig.1 A hA hAT h (fun _ _ _ => hok _) hgap
    refine ⟨T', ⟨hs, ?_⟩, hband⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hK, mul_comm (T'.E.card : ℝ)]
    exact hcount.trans hle
  · obtain ⟨c, hc, hsep⟩ := slot_separator hA hAT hm hkl
    obtain ⟨f, hf⟩ := hclose i j k l hij hkl c hc
    have hgood (p : P) (hp : p ∈ A) :=
      hf (y p) (hanch p (hAE hp)) (hsep p hp).1 (hsep p hp).2 (hdiam p hp)
    have hsize' : 16 * (ε / 16 * (n : ℝ)^2) ≤ A.card := by
      apply le_trans (le_of_eq _) hcount
      ring
    obtain ⟨T', hs, he, hmid, hthin⟩ := close_panel (a := a) hbig.1 hAT (by positivity)
      hsize' hkl h f (fun _ _ _ => hok _) hgood
    exact (hno n (by omega) T' ⟨hs, he⟩ hmid hthin).elim

end
end Four
