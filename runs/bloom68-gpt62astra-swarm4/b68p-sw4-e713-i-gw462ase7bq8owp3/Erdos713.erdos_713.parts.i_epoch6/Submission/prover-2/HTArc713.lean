import Submission.HTStrict713
import Submission.HTMoment713

/-! # Initial graph stability and degree trimming

The vertices are averaged uniformly and the arcs are averaged uniformly over both
orientations of each edge. The target law weights each vertex by its degree.
The patch graph `Γ` and the ambient vertex labels stay fixed during trimming.
-/

namespace HT713.Arc

open Finset SimpleGraph Moment
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- The actual finite type of directed edges, with no reindexing. -/
abbrev Carrier (G : SimpleGraph V) := ↥(arcs G)

abbrev target (G : SimpleGraph V) (i : Carrier G) : V := i.val.2
abbrev Z (G : SimpleGraph V) (D : ℝ) (v : V) : ℝ := (G.degree v : ℝ) / D
abbrev U (G Γ : SimpleGraph V) (s : ℕ) (i : Carrier G) : ℝ := (p G Γ i.val.1 i.val.2 : ℝ) / s
abbrev coeff (G : SimpleGraph V) (D : ℝ) : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) * D)

/-- Symmetric capacity on the two orientations of each edge. -/
abbrev Cap (G Γ : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → p G Γ x y + p G Γ y x ≤ 2 * s

theorem card_carrier (G : SimpleGraph V) : Fintype.card (Carrier G) = 2 * G.edgeFinset.card :=
  (Fintype.card_coe _).trans (card_arcs G)

theorem twice_edges_pos (G : SimpleGraph V) [Nonempty (Carrier G)] :
    0 < 2 * (G.edgeFinset.card : ℝ) := by
  have h := Fintype.card_pos (α := Carrier G)
  rw [card_carrier] at h
  exact_mod_cast h

/-- Reindex incoming arcs by their targets. The weight `f` is not required to be symmetric. -/
theorem sum_arcs_eq_sum_incoming {B : Type*} [AddCommMonoid B] (G : SimpleGraph V) (f : V → V → B) :
    ∑ i ∈ arcs G, f i.1 i.2 = ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  rw [← sum_arcs_swap G f, sum_arcs_eq_sum_neighbors G (fun y x => f x y)]

theorem sum_target_eq (G : SimpleGraph V) (f : V → ℝ) :
    ∑ i ∈ arcs G, f i.2 = ∑ v, (G.degree v : ℝ) * f v := by
  rw [sum_arcs_eq_sum_incoming G (fun _ y => f y)]
  simp only [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]

/-- Convert arc averages on the subtype into unnormalized sums on the arc finset. -/
theorem avg_arc_eq (G : SimpleGraph V) (f : V × V → ℝ) :
    avg (fun i : Carrier G => f i.val) = (∑ i ∈ arcs G, f i) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [avg, Fintype.expect_eq_sum_div_card, sum_coe_sort, card_carrier, Nat.cast_mul, Nat.cast_ofNat]

/-- The size bias is an equality for every vertex statistic, not only for degrees. -/
theorem sizeBiased (G : SimpleGraph V) [Nonempty V] [Nonempty (Carrier G)] {D : ℝ} (hD : 0 < D) :
    SizeBiased (Z G D) (target G) (coeff G D) := by
  intro f
  rw [show avg (fun i => f (target G i)) = _ from avg_arc_eq G (fun i => f i.2), sum_target_eq]
  simp only [Z, div_mul_eq_mul_div, avg, Fintype.expect_eq_sum_div_card, ← sum_div, coeff]
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : 0 < (G.edgeFinset.card : ℝ) := by linarith only [twice_edges_pos G]
  field_simp [hn.ne', hD.ne', he.ne']

/-- Mean and range of the normalized patch parameter, under the symmetric capacity. -/
theorem mean_U_le_one (G Γ : SimpleGraph V) (s : ℕ) (hcap : Cap G Γ s) : avg (U G Γ s) ≤ 1 := by
  rw [show avg (U G Γ s) = _ from avg_arc_eq G (fun i => (p G Γ i.1 i.2 : ℝ) / s)]
  simpa only [expect_eq_sum_div_card, card_arcs, Nat.cast_mul, Nat.cast_ofNat] using
    arc_mean_p_div_le_one G Γ s hcap

theorem U_pos (G Γ : SimpleGraph V) {s : ℕ} (hs : 0 < s) (i : Carrier G) : 0 < U G Γ s i := by
  apply div_pos _ (Nat.cast_pos.mpr hs)
  exact Nat.cast_pos.mpr (one_le_p_of_adj G Γ ((mem_arcs G).mp i.property))

theorem U_le_two (G Γ : SimpleGraph V) {s : ℕ} (hs : 0 < s) (hcap : Cap G Γ s) (i : Carrier G) :
    U G Γ s i ≤ 2 := by
  have hc := hcap ((mem_arcs G).mp i.property)
  apply (div_le_iff₀ (Nat.cast_pos.mpr hs : (0 : ℝ) < s)).mpr
  exact_mod_cast (by omega : p G Γ i.val.1 i.val.2 ≤ 2 * s)

/-- The scalar moment times the density coefficient is exactly the strict weighted
arc score divided by `n²`. This accounts for both the degree and patch scales. -/
theorem scaled_ratio_eq_score (G Γ : SimpleGraph V) [Nonempty V] [Nonempty (Carrier G)]
    {s : ℕ} {D : ℝ} (hs : 0 < s) (hD : 0 < D) (hscale : D^2 = (s : ℝ) * (Fintype.card V : ℝ)) :
    coeff G D * avg (fun i => Z G D (target G i) / U G Γ s i) =
      (∑ i ∈ arcs G, (G.degree i.2 : ℝ) / p G Γ i.1 i.2) / (Fintype.card V : ℝ)^2 := by
  let n : ℝ := Fintype.card V
  let m : ℝ := 2 * (G.edgeFinset.card : ℝ)
  let W := ∑ i ∈ arcs G, (G.degree i.2 : ℝ) / p G Γ i.1 i.2
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := twice_edges_pos G
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hratio (i : V × V) : (G.degree i.2 : ℝ) / D / ((p G Γ i.1 i.2 : ℝ) / s) =
      (s / D) * ((G.degree i.2 : ℝ) / p G Γ i.1 i.2) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  have hA : avg (fun i => Z G D (target G i) / U G Γ s i) = (s / D) * W / m := by
    rw [show avg (fun i => Z G D (target G i) / U G Γ s i) = _ from
      avg_arc_eq G (fun i => (G.degree i.2 : ℝ) / D / ((p G Γ i.1 i.2 : ℝ) / s))]
    simp only [hratio, ← mul_sum, W, m]
  rw [hA]
  change m / (n * D) * (_ * W / m) = W / n^2
  calc
    _ = (s : ℝ) / (n * D^2) * W := by field_simp [hm.ne', hn.ne', hD.ne']
    _ = _ := by change D^2 = (s : ℝ) * n at hscale; rw [hscale]; field_simp [hn.ne', hs'.ne']

/-- Finite graph specialization of moment stability. The entire bad-wedge mass,
including its sizes, and the diagonal contribution are charged in `herr`. -/
theorem nearOne (G Γ : SimpleGraph V) [Nonempty V] [Nonempty (Carrier G)]
    {s : ℕ} {D ε : ℝ} (hs : 0 < s) (hD : 0 < D) (hscale : D^2 = (s : ℝ) * (Fintype.card V : ℝ))
    (hcap : Cap G Γ s) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/4)
    (hdense : (1 - ε) * (Fintype.card V : ℝ) * D ≤ 2 * (G.edgeFinset.card : ℝ))
    (herr : (badW G Γ : ℝ) + 2 * G.edgeFinset.card ≤ ε * (Fintype.card V : ℝ)^2) :
    NearOne (Z G D) (target G) (U G Γ s) (coeff G D) ε := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : 0 < coeff G D := div_pos (twice_edges_pos G) (mul_pos hn hD)
  have hlo : 1 - ε ≤ coeff G D := (le_div_iff₀ (mul_pos hn hD)).mpr (by rwa [← mul_assoc])
  have hZ (v : V) : 0 ≤ Z G D v := div_nonneg (Nat.cast_nonneg _) hD.le
  have hR : avg (fun i => Z G D (target G i) / U G Γ s i) ≤ (1 + ε) / coeff G D := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm, scaled_ratio_eq_score G Γ hs hD hscale]
    apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
    linarith only [weighted_arc_score_le G Γ, herr]
  simpa only [max_self] using near_equality (sizeBiased G hD) hZ (U_pos G Γ hs)
    (U_le_two G Γ hs hcap) (mean_U_le_one G Γ s hcap) hε (by rwa [max_self] : max ε ε ≤ 1/4) hlo hR

/-! ## Unnormalized bounds for degree and patch geometry -/

private theorem unscale_sum {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) {c r : ℝ}
    (hc : 0 < c) (h : avg (fun i => |f i / c - 1|) ≤ r) :
    ∑ i, |f i - c| ≤ r * c * (Fintype.card A : ℝ) := by
  have hA : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he (i : A) : |f i / c - 1| = |f i - c| / c := by
    rw [show f i / c - 1 = (f i - c) / c by rw [sub_div, div_self hc.ne'], abs_div, abs_of_pos hc]
  simp only [avg, Fintype.expect_eq_sum_div_card, he, ← sum_div] at h
  simpa only [mul_right_comm r] using (div_le_iff₀ hc).mp ((div_le_iff₀ hA).mp h)

theorem sum_target_le (G Γ : SimpleGraph V) [Nonempty (Carrier G)] {s : ℕ} {D ε : ℝ}
    (hD : 0 < D) (H : NearOne (Z G D) (target G) (U G Γ s) (coeff G D) ε) :
    ∑ i ∈ arcs G, |(G.degree i.2 : ℝ) - D| ≤ 60 * Real.sqrt ε * D * (2 * (G.edgeFinset.card : ℝ)) := by
  simpa only [sum_coe_sort (arcs G) (fun i => |(G.degree i.2 : ℝ) - D|), card_carrier,
    Nat.cast_mul, Nat.cast_ofNat] using unscale_sum (fun i : Carrier G => (G.degree i.val.2 : ℝ)) hD H.target

theorem sum_param_le (G Γ : SimpleGraph V) [Nonempty (Carrier G)] {s : ℕ} {D ε : ℝ}
    (hs : 0 < s) (H : NearOne (Z G D) (target G) (U G Γ s) (coeff G D) ε) :
    ∑ i ∈ arcs G, |(p G Γ i.1 i.2 : ℝ) - s| ≤ 12 * Real.sqrt ε * s * (2 * (G.edgeFinset.card : ℝ)) := by
  simpa only [sum_coe_sort (arcs G) (fun i => |(p G Γ i.1 i.2 : ℝ) - s|), card_carrier,
    Nat.cast_mul, Nat.cast_ofNat] using
    unscale_sum (fun i : Carrier G => (p G Γ i.val.1 i.val.2 : ℝ)) (Nat.cast_pos.mpr hs) H.param

theorem sum_vertex_le (G Γ : SimpleGraph V) [Nonempty V] {s : ℕ} {D ε : ℝ}
    (hD : 0 < D) (H : NearOne (Z G D) (target G) (U G Γ s) (coeff G D) ε) :
    ∑ v, |(G.degree v : ℝ) - D| ≤ 6 * Real.sqrt ε * D * (Fintype.card V : ℝ) :=
  unscale_sum (fun v => (G.degree v : ℝ)) hD H.vertex

/-- At target `y` the relevant statistic is `p x y`, not `p y x`. This version
bounds the sum of the errors in the incoming patch totals, including at isolates. -/
theorem sum_local_param_le (G Γ : SimpleGraph V) [Nonempty (Carrier G)] {s : ℕ} {D ε : ℝ}
    (hs : 0 < s) (H : NearOne (Z G D) (target G) (U G Γ s) (coeff G D) ε) :
    ∑ y, |(∑ x ∈ G.neighborFinset y, (p G Γ x y : ℝ)) - (G.degree y : ℝ) * s| ≤
      12 * Real.sqrt ε * s * (2 * (G.edgeFinset.card : ℝ)) := by
  apply le_trans _ (sum_param_le G Γ hs H)
  rw [sum_arcs_eq_sum_incoming G (fun x y => |(p G Γ x y : ℝ) - s|)]
  apply sum_le_sum; intro y _
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree] using
    abs_sum_le_sum_abs (fun x => (p G Γ x y : ℝ) - s) (G.neighborFinset y)

/-! ## Isolating high-degree vertices, without changing the vertex type -/

/-- Keep exactly the edges whose two **original** degrees pass the cutoff. -/
def trim (G : SimpleGraph V) (D κ : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (G.degree x : ℝ) ≤ (1 + κ) * D ∧ (G.degree y : ℝ) ≤ (1 + κ) * D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

@[simp] theorem trim_adj (G : SimpleGraph V) (D κ : ℝ) (x y : V) :
    (trim G D κ).Adj x y ↔ G.Adj x y ∧ (G.degree x : ℝ) ≤ (1 + κ) * D ∧
      (G.degree y : ℝ) ≤ (1 + κ) * D := Iff.rfl

theorem trim_le (G : SimpleGraph V) (D κ : ℝ) : trim G D κ ≤ G := fun _ _ h => h.1

theorem trim_isolated (G : SimpleGraph V) {D κ : ℝ} {x : V} (hx : (1 + κ) * D < (G.degree x : ℝ)) :
    (trim G D κ).IsIsolated x := fun _ h => hx.not_ge h.2.1

theorem trim_degree_le (G : SimpleGraph V) {D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ) (x : V) :
    ((trim G D κ).degree x : ℝ) ≤ (1 + κ) * D := by
  by_cases hx : (G.degree x : ℝ) ≤ (1 + κ) * D
  · exact le_trans (by exact_mod_cast degree_le_of_le (v := x) (trim_le G D κ)) hx
  · rw [(trim_isolated G (lt_of_not_ge hx)).degree_eq_zero, Nat.cast_zero]
    positivity

theorem trim_maxDegree_le (G : SimpleGraph V) [Nonempty V] {D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ) :
    ((trim G D κ).maxDegree : ℝ) ≤ (1 + κ) * D := by
  obtain ⟨v, hv⟩ := (trim G D κ).exists_maximal_degree_vertex
  rw [hv]
  exact trim_degree_le G hD hκ v

theorem cap_mono {G K : SimpleGraph V} (hKG : K ≤ G) (Γ : SimpleGraph V) {s : ℕ} (hcap : Cap G Γ s) :
    Cap K Γ s := fun {x y} h =>
  (add_le_add (p_mono hKG Γ x y) (p_mono hKG Γ y x)).trans (hcap (hKG h))

theorem trim_cap (G Γ : SimpleGraph V) (D κ : ℝ) {s : ℕ} (hcap : Cap G Γ s) : Cap (trim G D κ) Γ s :=
  cap_mono (trim_le G D κ) Γ hcap

theorem trim_badW_le (G Γ : SimpleGraph V) (D κ : ℝ) : badW (trim G D κ) Γ ≤ badW G Γ :=
  badW_mono (trim_le G D κ) Γ

/-- The same exceptional-plus-diagonal budget applies after trimming. -/
theorem trim_error_le (G Γ : SimpleGraph V) (D κ : ℝ) :
    (badW (trim G D κ) Γ : ℝ) + 2 * (trim G D κ).edgeFinset.card ≤
      (badW G Γ : ℝ) + 2 * G.edgeFinset.card := by
  exact_mod_cast add_le_add (trim_badW_le G Γ D κ)
    (Nat.mul_le_mul_left 2 (card_le_card (edgeFinset_mono (trim_le G D κ))))

/-- Each discarded arc pays at least `κD` in endpoint degree error. Summing over
both endpoints costs a factor two, as the original arc set is symmetric. -/
theorem trim_loss_mul_le (G : SimpleGraph V) (D κ : ℝ) :
    2 * ((G.edgeFinset.card : ℝ) - (trim G D κ).edgeFinset.card) * (κ * D) ≤
      2 * ∑ i ∈ arcs G, |(G.degree i.2 : ℝ) - D| := by
  let K := trim G D κ
  let R := arcs G \ arcs K
  have hsub : arcs K ⊆ arcs G := fun i hi => (mem_arcs G).mpr (trim_le G D κ ((mem_arcs K).mp hi))
  have hcard : (R.card : ℝ) = 2 * ((G.edgeFinset.card : ℝ) - K.edgeFinset.card) := by
    change ((arcs G \ arcs K).card : ℝ) = _
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_arcs, card_arcs]
    push_cast; ring
  let q (x : V) := |(G.degree x : ℝ) - D|
  have hp (i : V × V) (hi : i ∈ R) : κ * D ≤ q i.1 + q i.2 := by
    obtain ⟨hg, hk⟩ := mem_sdiff.mp hi
    by_cases h : (G.degree i.1 : ℝ) ≤ (1 + κ) * D
    · have h' : (1 + κ) * D < (G.degree i.2 : ℝ) := lt_of_not_ge fun h₂ =>
        hk ((mem_arcs K).mpr ⟨(mem_arcs G).mp hg, h, h₂⟩)
      dsimp only [q]
      linarith only [h', le_abs_self ((G.degree i.2 : ℝ) - D), abs_nonneg ((G.degree i.1 : ℝ) - D)]
    · dsimp only [q]
      linarith only [lt_of_not_ge h, le_abs_self ((G.degree i.1 : ℝ) - D), abs_nonneg ((G.degree i.2 : ℝ) - D)]
  calc
    _ = ∑ _i ∈ R, κ * D := by rw [sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ i ∈ R, (q i.1 + q i.2) := sum_le_sum hp
    _ ≤ ∑ i ∈ arcs G, (q i.1 + q i.2) := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by rw [sum_add_distrib, ← sum_arcs_swap G (fun x _ => q x), two_mul]

/-- Explicit relative arc loss from trimming, in terms of the **original** edge count. -/
theorem trim_loss_le (G Γ : SimpleGraph V) [Nonempty (Carrier G)] {s : ℕ} {D κ ε : ℝ}
    (hD : 0 < D) (hκ : 0 < κ) (H : NearOne (Z G D) (target G) (U G Γ s) (coeff G D) ε) :
    2 * ((G.edgeFinset.card : ℝ) - (trim G D κ).edgeFinset.card) ≤
      (2 / κ) * (60 * Real.sqrt ε) * (2 * (G.edgeFinset.card : ℝ)) := by
  calc
    _ ≤ (2 * ∑ i ∈ arcs G, |(G.degree i.2 : ℝ) - D|) / (κ * D) :=
      (le_div_iff₀ (mul_pos hκ hD)).mpr (trim_loss_mul_le G D κ)
    _ ≤ (2 * (60 * Real.sqrt ε * D * (2 * (G.edgeFinset.card : ℝ)))) / (κ * D) := by
      gcongr; exact sum_target_le G Γ hD H
    _ = _ := by field_simp [hκ.ne', hD.ne']

end
end HT713.Arc
