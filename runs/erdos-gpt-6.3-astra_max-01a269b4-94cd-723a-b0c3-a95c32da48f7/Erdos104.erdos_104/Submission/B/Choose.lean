import Submission.B.Base
noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z}

theorem arm_inj (w : View a) (l : V) (x r : ℝ) {j : R} (hj : l.1 ≠ j) :
    Set.InjOn (fun e => v e j) ↑(star w l x r) := by
  intro e he f hf h
  obtain ⟨he,hle,_⟩ := mem_star.mp he
  obtain ⟨hf,hlf,_⟩ := mem_star.mp hf
  apply w.page.marks.unique he hf
  change v e j = v f j at h
  rw [← w.page.marks.hit e he _ _ hj, ← w.page.marks.hit f hf _ _ hj, hle, hlf, h]

-- The starting role already has its bills paid by l. Only the other two
-- roles are injective arms of the star, so charge just those to an edge.
private def armCost (l : Line z) (j i : ℕ) (e : Edge) : ℝ :=
  ∑ q ∈ Finset.univ.erase l.role, |z.expense j i (v e q)|

private lemma arm_sum {x r : ℝ} {S : ℕ → System}
    (hs : ∀ᶠ i in z.U, S i ⊆ star (z.atI i) (l.seq i) x r) (j : ℕ) :
    ∃ B, ∀ᶠ i in z.U, ∑ e ∈ S i, |armCost l j i e| ≤ B * (k i : ℝ) := by
  choose B hB using fun q : R => expense_sum z (fun i => (S i).image (fun e => v e q)) j
  refine ⟨∑ q ∈ Finset.univ.erase l.role, B q, ?_⟩
  filter_upwards [hs,l.fixed,eventually_all.mpr hB] with i hS hr hsum
  have hnn (e : Edge) : 0 ≤ armCost l j i e := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp_rw [fun e => abs_of_nonneg (hnn e), armCost]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  have hj : (l.seq i).1 ≠ q := by rw [hr]; exact (Finset.mem_erase.mp hq).1.symm
  have hinj : Set.InjOn (fun e => v e q) ↑(S i) := (arm_inj _ _ _ _ hj).mono hS
  have h := hsum q
  rw [Finset.sum_image hinj] at h
  exact h

private lemma arm_paid {e : ℕ → Edge}
    (ha : ∀ᶠ i in z.U, v (e i) l.role = l.seq i)
    (hp : ∀ j, Bd z.time (fun i => armCost l j i (e i))) (q : R) (H : ℝ) :
    Bd z.time (fun i => z.expense H i (v (e i) q)) := by
  by_cases hq : q = l.role
  · subst q
    obtain ⟨B,hB⟩ := l.paid H
    refine ⟨B,?_⟩
    filter_upwards [ha,hB] with i hi hb
    rw [hi]
    exact hb
  obtain ⟨j,hj⟩ := exists_nat_gt H
  obtain ⟨B,hB⟩ := hp j
  refine ⟨B,?_⟩
  filter_upwards [z.charge,hB] with i hc hi
  have hcost (M : ℝ) (p : Pair) (h : p ∈ row ((z.atI i).patch M) (v (e i) q)) :
      0 ≤ C (parent i) p := zero_le_one.trans (hc p (View.mem_patch.mp (mem_row.mp h).1).1)
  have h₀ : 0 ≤ z.expense H i (v (e i) q) :=
    div_nonneg (Finset.sum_nonneg (hcost H)) (Nat.cast_nonneg _)
  have h₁ : z.expense H i (v (e i) q) ≤ z.expense j i (v (e i) q) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p h _ => hcost j p h)
    intro p h
    obtain ⟨hm,hl⟩ := mem_row.mp h
    obtain ⟨hm,hx⟩ := View.mem_patch.mp hm
    exact mem_row.mpr ⟨View.mem_patch.mpr ⟨hm,hx.trans hj.le⟩,hl⟩
  have h₂ : |z.expense j i (v (e i) q)| ≤ armCost l j i (e i) :=
    Finset.single_le_sum (f := fun s => |z.expense j i (v (e i) s)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_erase.mpr ⟨hq,Finset.mem_univ _⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg h₀]
  rw [Real.norm_eq_abs] at hi
  exact h₁.trans ((le_abs_self _).trans (h₂.trans ((le_abs_self _).trans hi)))

private lemma star_loc {x r : ℝ} {e : ℕ → Edge}
    (he : ∀ᶠ i in z.U, e i ∈ star (z.atI i) (l.seq i) x r) :
    Bd z.time (fun i => (z.atI i).pt (e i)) := by
  obtain ⟨B,_,hb⟩ := l.b_abs
  refine ⟨giant a * max B (r + |x|),?_⟩
  filter_upwards [z.good,he,hb] with i hw hi hb
  obtain ⟨he,ha,hx⟩ := mem_star.mp hi
  obtain ⟨j,hj⟩ := exists_ne (l.seq i).1
  rw [← H.TwoAux.vertex_pt he hj.symm]
  apply View.x_bnd hw ((z.atI i).page.marks.pair he hj.symm)
  · rw [ha]
    exact hb.trans (le_max_left _ _)
  · unfold View.X
    rw [H.TwoAux.vertex_pt he hj.symm]
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hx.le)).trans (le_max_right _ _)

theorem choose_trio {x r : ℝ} {S : ℕ → System}
    (hs : ∀ᶠ i in z.U, S i ⊆ star (z.atI i) (l.seq i) x r)
    {d : ℝ} (hd : 0 < d) (hb : ∀ᶠ i in z.U, d*(k i:ℝ) ≤ (S i).card) :
    ∃ t : Trio z, Along t l ∧ (∀ᶠ i in z.U, t.e i ∈ S i) ∧ |t.pt.1-x| ≤ r := by
  obtain ⟨e,he,hpaid⟩ := select_paid (t := z.time) S (fun i => (k i : ℝ))
    (fun i => by unfold k; positivity) hd hb (armCost l) (arm_sum hs)
  have hstar := (hs.and he).mono fun _ h => h.1 h.2
  have hm := hstar.mono fun _ hi => (mem_star.mp hi).1
  have ha : ∀ᶠ i in z.U, v (e i) l.role = l.seq i := by
    filter_upwards [l.fixed,hstar] with i hr hi
    rw [← hr]
    exact (mem_star.mp hi).2.1
  have loc := star_loc hstar
  have hl (q : R) : Bd z.time (fun i => (z.atI i).b (v (e i) q)) := by
    obtain ⟨B,hB⟩ := loc
    obtain ⟨s,hs⟩ := exists_ne q
    refine ⟨giant a * B,?_⟩
    filter_upwards [z.good,hm,hB] with i hw hi hb
    rw [Real.norm_eq_abs]
    have h := View.line_bnd hw ((z.atI i).page.marks.pair hi hs.symm)
    rw [H.TwoAux.vertex_pt hi hs.symm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans (giant_le a)))
  let lines (q : R) : Line z := ⟨fun i => v (e i) q,
    hm.mono fun i hi => (z.atI i).page.marks.line _ hi q, hl q, arm_paid ha hpaid q⟩
  refine ⟨⟨e,hm,loc,lines,Eventually.of_forall fun _ _ => rfl⟩,ha,he,?_⟩
  exact le_of_tendsto (loc.tend.fst_nhds.sub_const x).abs
    (hstar.mono fun _ hi => (mem_star.mp hi).2.2.le)

end Erdos104.B
