import Submission.HN.HNDraft.Mesh

namespace HNMesh
open HNWidth HNGrid Set Metric MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

theorem closedBall_real (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^2 * Real.pi := by
  simp [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_ofReal hr]

/-- Uniform control of ball masses for a fixed radius. No regularity of the
set is needed: the two possible caps lie in thin annuli, uniformly in the
center and in the set being intersected with the ball. -/
theorem mass_shift_uniform {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ d > 0, ∀ x y : ℂ, dist x y < d → ∀ S : Set ℂ, mass S x r < mass S y r + e := by
  let d := min r (e*r/4)
  have hd : 0 < d := lt_min hr (by positivity)
  refine ⟨d,hd,?_⟩
  intro x y hxy S
  let B := closedBall y r
  let B' := closedBall y (r+d)
  have hB : B ⊆ B' := closedBall_subset_closedBall (by linarith)
  have hX : closedBall x r ⊆ B' := fun z hz ↦ mem_closedBall.mpr <|
    calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
         _ ≤ r+d := add_le_add (mem_closedBall.mp hz) hxy.le
  have hsub : S ∩ closedBall x r ⊆ (S ∩ B) ∪ (B' \ B) := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr ⟨hX hz.2, h⟩
  have h' : (S ∩ B) ∪ (B' \ B) ⊆ B' := union_subset (inter_subset_right.trans hB) sdiff_subset
  have hmeas := (measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset h' measure_closedBall_lt_top.ne)).trans (measureReal_union_le _ _)
  have hcap : volume.real (B' \ B) = ((r+d)^2 - r^2) * Real.pi := by
    rw [measureReal_sdiff hB isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne,
      closedBall_real y (by linarith : 0 ≤ r+d), closedBall_real y hr.le, sub_mul]
  have hpoly : (r+d)^2 - r^2 < e*r^2 :=
    calc (r+d)^2-r^2 = d*(2*r+d) := by ring
         _ ≤ d*(3*r) := mul_le_mul_of_nonneg_left (by linarith [min_le_left r (e*r/4)]) hd.le
         _ ≤ (e*r/4)*(3*r) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
         _ < e*r^2 := by nlinarith [mul_pos he (sq_pos_of_pos hr)]
  have hpositive : 0 < r^2 * Real.pi := by positivity
  simp only [mass, closedBall_real _ hr.le]
  rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hpositive]
  rw [hcap] at hmeas
  change volume.real (S ∩ closedBall x r) - volume.real (S ∩ B) < _
  nlinarith [mul_lt_mul_of_pos_right hpoly Real.pi_pos]

/-- A conull cover by five hues has some hue occupying at least one fifth
of the area of any positive-radius closed ball. -/
theorem exists_dominant (S : Fin 5 → Set ℂ) (hc : ∀ᵐ z ∂volume, ∃ i, z ∈ S i)
    (x : ℂ) {r : ℝ} (hr : 0<r) : ∃ i, 1/5 ≤ mass (S i) x r := by
  let B := closedBall x r
  have hu : (⋃ i, S i ∩ B) =ᵐ[volume] B := by
    filter_upwards [hc] with z ⟨i,hi⟩
    exact propext ⟨fun h ↦ (mem_iUnion.mp h).elim (fun _ hp ↦ hp.2),
      fun h ↦ mem_iUnion.mpr ⟨i,hi,h⟩⟩
  have H := measureReal_iUnion_fintype_le (μ := volume) (fun i ↦ S i ∩ B)
  rw [measureReal_congr hu] at H
  by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 5)))
    Finset.univ_nonempty (g := fun _ ↦ (1 / 5 : ℝ)) (fun i _ ↦ h i)
  have hb : 0 < volume.real B := ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne'
    measure_closedBall_lt_top.ne
  exact (not_lt_of_ge H) (by simpa [mass, ← Finset.sum_div, div_lt_iff₀ hb, B] using hh)

/-- Local input from disk-profile connectivity. For quantitative estimates
one may replace the local 0.18 by anything strictly below the dominant 0.20.
The weak mass threshold `η` may depend on the allowed angular error but not
on the shrinking ball radius. -/
def HasHeavyPaths (S : Fin 5 → Set ℂ) (η r : ℝ) (G : ℂ → SimpleGraph (Fin 5)) : Prop :=
  ∀ z i j, 9/50 ≤ mass (S i) z r → 9/50 ≤ mass (S j) z r →
    ∃ l, Chain (G z).Adj i l j ∧ ∀ k ∈ i :: l, η ≤ mass (S k) z r

/-- Conversion for applications constructing graph walks rather than lists. -/
theorem support_tail_chain {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    Chain G.Adj a p.support.tail b := by
  induction p with
  | nil => rfl
  | @cons a x b h p ih =>
    change Chain G.Adj a p.support b
    rw [← p.cons_tail_support]
    exact ⟨h,ih⟩

theorem heavyPaths_of_walks {S : Fin 5 → Set ℂ} {η r : ℝ} {G : ℂ → SimpleGraph (Fin 5)}
    (h : ∀ z i j, 9/50 ≤ mass (S i) z r → 9/50 ≤ mass (S j) z r →
      ∃ p : (G z).Walk i j, ∀ k ∈ p.support, η ≤ mass (S k) z r) : HasHeavyPaths S η r G := by
  intro z i j hi hj
  obtain ⟨p,hp⟩ := h z i j hi hj
  exact ⟨_,support_tail_chain p, p.cons_tail_support.symm ▸ hp⟩

/-- For sufficiently small `r` independent of the graphs, any local-graph
assignment admitting uniformly heavy paths between the dominant hues has
a cycle in the union of its graphs at two arbitrarily close bounded points.
In particular one may insist their distance is `o(r)` along a sequence. -/
theorem eventually_close_cycle (S : Fin 5 → Set ℂ) (hm : ∀ i, NullMeasurableSet (S i) volume)
    (hi : ∀ i, UnitIndependent (S i)) (hc : ∀ᵐ z ∂volume, ∃ i, z ∈ S i) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ G : ℂ → SimpleGraph (Fin 5), HasHeavyPaths S η r G →
      ∀ ε > 0, ∃ a ∈ Q, ∃ b ∈ Q, dist a b < ε ∧ ¬(G a ⊔ G b).IsAcyclic := by
  classical
  have allWidth := Filter.eventually_all.mpr (fun i : Fin 5 ↦ eventually_width (hm i) (hi i)
    (show IsCompact Q from isCompact_closedBall _ _) (half_pos hη) (show 1 < (2:ℝ) by norm_num))
  filter_upwards [allWidth, self_mem_nhdsWithin] with r hwidth hr'
  have hr : 0 < r := hr'
  intro G hpaths ε hε
  let C (i : Fin 5) := {z | η/2 ≤ mass (S i) z r}
  let K (x : ℂ) (i : Fin 5) := connectedComponentIn (C i) x
  let F (x : ℂ) (i : Fin 5) := Classical.epsilon (fun s ↦ Disjoint (K x i) (side s))
  have hf (x : ℂ) (i : Fin 5) : Disjoint (K x i) (side (F x i)) := by
    apply Classical.epsilon_spec (p := fun s ↦ Disjoint (K x i) (side s))
    exact exists_disjoint_side (hwidth i (K x i) isPreconnected_connectedComponentIn
      (fun _ h ↦ connectedComponentIn_subset (C i) x h))
  let sel (x : ℂ) := Classical.choose (exists_dominant S hc x hr)
  have hd (x : ℂ) : 1/5 ≤ mass (S (sel x)) x r := Classical.choose_spec (exists_dominant S hc x hr)
  obtain ⟨δ,hδ,hsh⟩ := mass_shift_uniform hr (lt_min (half_pos hη) (show 0 < (1/100:ℝ) by norm_num))
  have existsPath (x y : ℂ) (h : dist x y < δ) : ∃ l, Chain (G x).Adj (sel x) l (sel y) ∧
      ∀ v ∈ sel x :: l, η ≤ mass (S v) x r := by
    have h' := hsh y x ((_root_.dist_comm y x).trans_lt h) (S (sel y))
    apply hpaths x (sel x) (sel y) <;> linarith [hd x, hd y, min_le_right (η/2) (1/100)]
  let D : SiteData (Fin 5) :=
    { sel := sel, code := F, G := G, strong := fun x i ↦ η ≤ mass (S i) x r
      route := fun x y ↦ if h : dist x y < δ then (existsPath x y h).choose else [] }
  have valid : D.Valid δ := by
    constructor
    · intro x y h
      change Chain (G x).Adj _ (if h' : dist x y < δ then (existsPath x y h').choose else []) _
      simpa only [dif_pos h] using (existsPath x y h).choose_spec.1
    · intro x y h
      change ∀ k ∈ sel x :: (if h' : dist x y < δ then (existsPath x y h').choose else []), _
      simpa only [dif_pos h] using (existsPath x y h).choose_spec.2
    · intro x y h i hv
      have sub : closedBall x (dist x y) ⊆ C i := by
        intro z hz
        have hdist : dist x z < δ := (_root_.dist_comm x z).trans_le (mem_closedBall.mp hz) |>.trans_lt h
        have hh := hsh x z hdist (S i)
        change η/2 ≤ mass (S i) z r
        change η ≤ mass (S i) x r at hv
        linarith [min_le_left (η/2) (1/100:ℝ)]
      have heq : K x i = K y i := connectedComponentIn_eq <|
        (isPreconnected_closedBall.subset_connectedComponentIn (mem_closedBall_self dist_nonneg) sub)
        (mem_closedBall.mpr ((_root_.dist_comm y x).le))
      change Classical.epsilon (fun s ↦ Disjoint (K x i) (side s)) =
        Classical.epsilon (fun s ↦ Disjoint (K y i) (side s))
      rw [heq]
    · intro s x hx i hv
      change F x i ≠ s
      rintro rfl
      have hstrong : η ≤ mass (S i) x r := hv
      exact (Set.disjoint_left.mp (hf x i)) (mem_connectedComponentIn
        (show x ∈ C i from (by change η/2 ≤ _; linarith))) hx
  obtain ⟨n,hn⟩ := exists_nat_gt (24 / min ε δ)
  have hmin : 0 < min ε δ := lt_min hε hδ
  have hnum : 0 < (n:ℝ) := (by positivity : 0 < 24 / min ε δ).trans hn
  have hnlt : 2 * spacing n < min ε δ := by
    unfold spacing
    rw [← mul_div_assoc, div_lt_iff₀ hnum]
    nlinarith [((div_lt_iff₀ hmin).mp hn)]
  obtain ⟨a,ha,b,hb,hdist,hbad⟩ := D.pair_of_mesh valid n (by exact_mod_cast hnum)
    (hnlt.trans_le (min_le_right ..))
  exact ⟨a,ha,b,hb,hdist.trans_lt (hnlt.trans_le (min_le_left ..)),hbad⟩

end
end HNMesh
