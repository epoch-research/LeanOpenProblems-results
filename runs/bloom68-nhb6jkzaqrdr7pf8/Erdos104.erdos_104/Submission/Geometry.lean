import FormalConjecturesUtil

/-!
# Euclidean Geometry Lemmas for Erdős Problem 104
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104

abbrev Plane := ℝ²

lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> assumption

lemma sq_add_sq_eq_zero_iff {x y : ℝ} : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hx : x ^ 2 ≤ 0 := by linarith [sq_nonneg y]
    have hy : y ^ 2 ≤ 0 := by linarith [sq_nonneg x]
    exact ⟨sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x)),
           sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg y))⟩
  · rintro ⟨rfl, rfl⟩
    ring

lemma norm_sq_eq_coords (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq_coords (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_coords]
  rfl

/-- Pure algebraic helper for the rhombus identity. -/
lemma rhombus_coords_aux
    {ax ay bx by_ q1x q1y q2x q2y : ℝ}
    (h1 : (ax - q1x) ^ 2 + (ay - q1y) ^ 2 = 1)
    (h2 : (ax - q2x) ^ 2 + (ay - q2y) ^ 2 = 1)
    (h3 : (bx - q1x) ^ 2 + (by_ - q1y) ^ 2 = 1)
    (h4 : (bx - q2x) ^ 2 + (by_ - q2y) ^ 2 = 1)
    (hu_ne : (ax - bx) ^ 2 + (ay - by_) ^ 2 ≠ 0)
    (hv_ne : (q1x - q2x) ^ 2 + (q1y - q2y) ^ 2 ≠ 0) :
    ((ax + bx) - (q1x + q2x) = 0 ∧ (ay + by_) - (q1y + q2y) = 0) ∧
      ((ax - bx) ^ 2 + (ay - by_) ^ 2) + ((q1x - q2x) ^ 2 + (q1y - q2y) ^ 2) = 4 := by
  have huw : (ax - bx) * ((ax + bx) - (q1x + q2x)) +
      (ay - by_) * ((ay + by_) - (q1y + q2y)) = 0 := by linarith
  have huv : (ax - bx) * (q1x - q2x) + (ay - by_) * (q1y - q2y) = 0 := by linarith
  have hvw : (q1x - q2x) * ((ax + bx) - (q1x + q2x)) +
      (q1y - q2y) * ((ay + by_) - (q1y + q2y)) = 0 := by linarith
  have hsum4 : ((ax - bx) ^ 2 + (ay - by_) ^ 2) + ((q1x - q2x) ^ 2 + (q1y - q2y) ^ 2) +
      (((ax + bx) - (q1x + q2x)) ^ 2 + ((ay + by_) - (q1y + q2y)) ^ 2) = 4 := by linarith
  generalize ax - bx = ux at hu_ne huw huv hsum4 ⊢
  generalize ay - by_ = uy at hu_ne huw huv hsum4 ⊢
  generalize q1x - q2x = vx at hv_ne huv hvw hsum4 ⊢
  generalize q1y - q2y = vy at hv_ne huv hvw hsum4 ⊢
  generalize (ax + bx) - (q1x + q2x) = wx at huw hvw hsum4 ⊢
  generalize (ay + by_) - (q1y + q2y) = wy at huw hvw hsum4 ⊢
  have hlag1 : (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) = (ux * vy - uy * vx) ^ 2 := by
    calc (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2)
        = (ux * vx + uy * vy) ^ 2 + (ux * vy - uy * vx) ^ 2 := by ring
      _ = (ux * vy - uy * vx) ^ 2 := by rw [huv]; ring
  have hlag2 : (ux * vy - uy * vx) * wx = 0 := by
    calc (ux * vy - uy * vx) * wx
        = vy * (ux * wx + uy * wy) - uy * (vx * wx + vy * wy) := by ring
      _ = 0 := by rw [huw, hvw]; ring
  have hlag3 : (ux * vy - uy * vx) * wy = 0 := by
    calc (ux * vy - uy * vx) * wy
        = -vx * (ux * wx + uy * wy) + ux * (vx * wx + vy * wy) := by ring
      _ = 0 := by rw [huw, hvw]; ring
  have hprod : (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) * (wx ^ 2 + wy ^ 2) = 0 := by
    calc (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) * (wx ^ 2 + wy ^ 2)
        = ((ux * vy - uy * vx) * wx) ^ 2 + ((ux * vy - uy * vx) * wy) ^ 2 := by
            rw [hlag1]; ring
      _ = 0 := by rw [hlag2, hlag3]; ring
  have hw0 : wx ^ 2 + wy ^ 2 = 0 := by
    rcases mul_eq_zero.mp hprod with h_uv | hw
    · rcases mul_eq_zero.mp h_uv with hu | hv
      · exact absurd hu hu_ne
      · exact absurd hv hv_ne
    · exact hw
  exact ⟨sq_add_sq_eq_zero_iff.mp hw0, by linarith⟩

/-- **Rhombus Diagonal-Sum Identity**: If `a ≠ b` and `q₁ ≠ q₂` in `ℝ²` satisfy
`dist a q₁ = dist a q₂ = dist b q₁ = dist b q₂ = 1`, then `a + b = q₁ + q₂`
and `dist a b ^ 2 + dist q₁ q₂ ^ 2 = 4`. -/
theorem rhombus_diagonal_sum
    {a b q₁ q₂ : Plane}
    (ha1 : dist a q₁ = 1) (ha2 : dist a q₂ = 1)
    (hb1 : dist b q₁ = 1) (hb2 : dist b q₂ = 1)
    (hab : a ≠ b) (hq : q₁ ≠ q₂) :
    a + b = q₁ + q₂ ∧ dist a b ^ 2 + dist q₁ q₂ ^ 2 = 4 := by
  have h1 : (a 0 - q₁ 0) ^ 2 + (a 1 - q₁ 1) ^ 2 = 1 := by
    rw [← dist_sq_eq_coords, ha1, one_pow]
  have h2 : (a 0 - q₂ 0) ^ 2 + (a 1 - q₂ 1) ^ 2 = 1 := by
    rw [← dist_sq_eq_coords, ha2, one_pow]
  have h3 : (b 0 - q₁ 0) ^ 2 + (b 1 - q₁ 1) ^ 2 = 1 := by
    rw [← dist_sq_eq_coords, hb1, one_pow]
  have h4 : (b 0 - q₂ 0) ^ 2 + (b 1 - q₂ 1) ^ 2 = 1 := by
    rw [← dist_sq_eq_coords, hb2, one_pow]
  have hu_ne : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 ≠ 0 := by
    intro h0
    rcases sq_add_sq_eq_zero_iff.mp h0 with ⟨hx, hy⟩
    exact hab (plane_ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
  have hv_ne : (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 ≠ 0 := by
    intro h0
    rcases sq_add_sq_eq_zero_iff.mp h0 with ⟨hx, hy⟩
    exact hq (plane_ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
  obtain ⟨⟨hwx, hwy⟩, hsum⟩ := rhombus_coords_aux h1 h2 h3 h4 hu_ne hv_ne
  refine ⟨plane_ext ?_ ?_, ?_⟩
  · exact sub_eq_zero.mp hwx
  · exact sub_eq_zero.mp hwy
  · rw [dist_sq_eq_coords a b, dist_sq_eq_coords q₁ q₂]
    exact hsum

/-- Any two unit circles sharing two points `a, b` and centers `q₁, q₂` with
`dist a b ^ 2 + dist q₁ q₂ ^ 2 < 4` must have `a = b` or `q₁ = q₂`. -/
theorem eq_or_eq_of_unit_rhombus_lt_four
    {a b q₁ q₂ : Plane}
    (ha1 : dist a q₁ = 1) (ha2 : dist a q₂ = 1)
    (hb1 : dist b q₁ = 1) (hb2 : dist b q₂ = 1)
    (hlt : dist a b ^ 2 + dist q₁ q₂ ^ 2 < 4) :
    a = b ∨ q₁ = q₂ := by
  by_contra h
  rw [not_or] at h
  have hsum := (rhombus_diagonal_sum ha1 ha2 hb1 hb2 h.1 h.2).2
  linarith

/-- **Three-Point Unit Circle Uniqueness**: Any two unit spheres in `ℝ²` sharing three
distinct points are equal. -/
theorem eq_of_three_mem_unit_sphere
    {s₁ s₂ : Sphere Plane}
    (hr1 : s₁.radius = 1) (hr2 : s₂.radius = 1)
    {a b c : Plane} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha1 : a ∈ s₁) (hb1 : b ∈ s₁) (hc1 : c ∈ s₁)
    (ha2 : a ∈ s₂) (hb2 : b ∈ s₂) (hc2 : c ∈ s₂) :
    s₁ = s₂ := by
  rw [mem_sphere] at ha1 hb1 hc1 ha2 hb2 hc2
  rw [hr1] at ha1 hb1 hc1
  rw [hr2] at ha2 hb2 hc2
  have hcenter : s₁.center = s₂.center := by
    by_contra hq
    have h_ab := (rhombus_diagonal_sum ha1 ha2 hb1 hb2 hab hq).1
    have h_ac := (rhombus_diagonal_sum ha1 ha2 hc1 hc2 hac hq).1
    exact hbc (add_left_cancel (h_ab.trans h_ac.symm))
  ext1
  · exact hcenter
  · rw [hr1, hr2]

/-- **Exact Radial-Angular Disjointness Inequality**:
For any `a₁, a₂, q₀, q ∈ ℝ²`, if `dist a₁ a₂ * dist q q₀ * 2 < dist a₁ q₀ ^ 2 - dist a₂ q₀ ^ 2`,
then `dist a₂ q ^ 2 < dist a₁ q ^ 2`. -/
theorem dist_sq_sub_dist_sq_gt_of_center_shift
    {a₁ a₂ q₀ q : Plane}
    (h : dist a₁ a₂ * dist q q₀ * 2 < dist a₁ q₀ ^ 2 - dist a₂ q₀ ^ 2) :
    dist a₂ q ^ 2 < dist a₁ q ^ 2 := by
  have hdiff : (dist a₁ q₀ ^ 2 - dist a₂ q₀ ^ 2) - (dist a₁ q ^ 2 - dist a₂ q ^ 2) =
      2 * ((a₁ 0 - a₂ 0) * (q 0 - q₀ 0) + (a₁ 1 - a₂ 1) * (q 1 - q₀ 1)) := by
    rw [dist_sq_eq_coords a₁ q, dist_sq_eq_coords a₂ q,
        dist_sq_eq_coords a₁ q₀, dist_sq_eq_coords a₂ q₀]
    ring
  have hcs : ((a₁ 0 - a₂ 0) * (q 0 - q₀ 0) + (a₁ 1 - a₂ 1) * (q 1 - q₀ 1)) ^ 2 ≤
      (dist a₁ a₂ * dist q q₀) ^ 2 := by
    rw [mul_pow, dist_sq_eq_coords a₁ a₂, dist_sq_eq_coords q q₀]
    have hlag : ((a₁ 0 - a₂ 0) ^ 2 + (a₁ 1 - a₂ 1) ^ 2) * ((q 0 - q₀ 0) ^ 2 + (q 1 - q₀ 1) ^ 2) -
        ((a₁ 0 - a₂ 0) * (q 0 - q₀ 0) + (a₁ 1 - a₂ 1) * (q 1 - q₀ 1)) ^ 2 =
        ((a₁ 0 - a₂ 0) * (q 1 - q₀ 1) - (a₁ 1 - a₂ 1) * (q 0 - q₀ 0)) ^ 2 := by ring
    linarith [sq_nonneg ((a₁ 0 - a₂ 0) * (q 1 - q₀ 1) - (a₁ 1 - a₂ 1) * (q 0 - q₀ 0))]
  have hnonneg : 0 ≤ dist a₁ a₂ * dist q q₀ := by positivity
  have hinner : (a₁ 0 - a₂ 0) * (q 0 - q₀ 0) + (a₁ 1 - a₂ 1) * (q 1 - q₀ 1) ≤
      dist a₁ a₂ * dist q q₀ := by
    by_contra hgt
    push Not at hgt
    have : (dist a₁ a₂ * dist q q₀) ^ 2 <
        ((a₁ 0 - a₂ 0) * (q 0 - q₀ 0) + (a₁ 1 - a₂ 1) * (q 1 - q₀ 1)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_lt_mul_self hnonneg hgt
    linarith
  linarith

/-- If two unit spheres contain the same `3`-element subset `t : Finset Plane`, they are equal. -/
theorem eq_of_powersetCard_three_sub_unit_sphere
    {s₁ s₂ : Sphere Plane}
    (hr1 : s₁.radius = 1) (hr2 : s₂.radius = 1)
    {t : Finset Plane} (ht : t.card = 3)
    (ht1 : ∀ p ∈ t, p ∈ s₁) (ht2 : ∀ p ∈ t, p ∈ s₂) :
    s₁ = s₂ := by
  rw [Finset.card_eq_three] at ht
  rcases ht with ⟨a, b, c, hab, hac, hbc, rfl⟩
  apply eq_of_three_mem_unit_sphere hr1 hr2 hab hac hbc
  · exact ht1 a (by simp)
  · exact ht1 b (by simp)
  · exact ht1 c (by simp)
  · exact ht2 a (by simp)
  · exact ht2 b (by simp)
  · exact ht2 c (by simp)

/-- Extraction of a `Finset` of unit circle centers from the set of qualifying unit spheres. -/
theorem exists_finset_centers_of_unitCircles (P : Finset Plane) :
    ∃ Q : Finset Plane,
      Q.card = Set.ncard {s : Sphere Plane | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set Plane) | p ∈ s}.ncard} ∧
      Q.card ≤ P.card.choose 3 ∧
      ∀ q ∈ Q, 3 ≤ (P.filter (fun p => dist p q = 1)).card := by
  classical
  let S : Set (Sphere Plane) :=
    {s : Sphere Plane | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set Plane) | p ∈ s}.ncard}
  have hmem_iff : ∀ s : Sphere Plane,
      {p ∈ (P : Set Plane) | p ∈ s} = ↑(P.filter (fun p => p ∈ s)) := by
    intro s
    ext p
    simp
  have h_exists_t : ∀ s ∈ S, ∃ t ∈ P.powersetCard 3, ∀ p ∈ t, p ∈ s := by
    intro s hs
    have hcard : 3 ≤ (P.filter (fun p => p ∈ s)).card := by
      have h1 := hs.2
      rw [hmem_iff s, Set.ncard_coe_finset] at h1
      exact h1
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨t, Finset.mem_powersetCard.mpr ⟨?_, ht_card⟩, ?_⟩
    · intro p hp
      exact (Finset.mem_filter.mp (ht_sub hp)).1
    · intro p hp
      exact (Finset.mem_filter.mp (ht_sub hp)).2
  let f : S → P.powersetCard 3 := fun s =>
    ⟨Classical.choose (h_exists_t s.1 s.2), (Classical.choose_spec (h_exists_t s.1 s.2)).1⟩
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hfeq
    have ht1 := (Classical.choose_spec (h_exists_t s₁.1 s₁.2))
    have ht2 := (Classical.choose_spec (h_exists_t s₂.1 s₂.2))
    have hval : Classical.choose (h_exists_t s₁.1 s₁.2) =
        Classical.choose (h_exists_t s₂.1 s₂.2) := Subtype.ext_iff.mp hfeq
    have hcard3 : (Classical.choose (h_exists_t s₁.1 s₁.2)).card = 3 :=
      (Finset.mem_powersetCard.mp ht1.1).2
    ext1
    apply eq_of_powersetCard_three_sub_unit_sphere s₁.2.1 s₂.2.1 hcard3 ht1.2
    rw [hval]
    exact ht2.2
  let _ : Fintype S := Fintype.ofInjective f hf_inj
  let S_fin : Finset (Sphere Plane) := S.toFinset
  let Q : Finset Plane := S_fin.image Sphere.center
  have hcenter_inj : Set.InjOn Sphere.center (S_fin : Set (Sphere Plane)) := by
    intro s₁ hs₁ s₂ hs₂ hq
    have hs₁' : s₁ ∈ S := S.mem_toFinset.mp hs₁
    have hs₂' : s₂ ∈ S := S.mem_toFinset.mp hs₂
    ext1
    · exact hq
    · rw [hs₁'.1, hs₂'.1]
  have hQ_card : Q.card = Set.ncard S := by
    rw [Finset.card_image_of_injOn hcenter_inj]
    conv_rhs => rw [← Set.coe_toFinset S, Set.ncard_coe_finset]
  have hS_le : S_fin.card ≤ (P.powersetCard 3).card := by
    have hcard_f := Fintype.card_le_of_injective f hf_inj
    simpa [S_fin, Set.toFinset_card] using hcard_f
  refine ⟨Q, hQ_card, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hcenter_inj, ← Finset.card_powersetCard]
    exact hS_le
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    have hs' : s ∈ S := S.mem_toFinset.mp hs
    have h1 := hs'.2
    rw [hmem_iff s, Set.ncard_coe_finset] at h1
    have hfilt : P.filter (fun p => p ∈ s) = P.filter (fun p => dist p s.center = 1) := by
      ext p
      simp [mem_sphere, hs'.1]
    rwa [← hfilt]

/-- For every `n : ℕ`, there exists a `Finset Plane` of cardinality `n`. -/
lemma exists_finset_plane_card (n : ℕ) : ∃ P : Finset Plane, P.card = n := by
  let emb : ℕ ↪ Plane :=
    ⟨fun i => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(i : ℝ), 0], by
      intro i j hij
      have h0 := congr_arg (fun x : Plane => x 0) hij
      exact Nat.cast_injective h0⟩
  exact ⟨(Finset.range n).map emb, by simp⟩

/-- Bridge from the `Finset` incidence bound to the asymptotic `=o[atTop]` statement. -/
theorem isLittleO_of_centers_bound
    {unitCircleCount : Finset Plane → ℕ}
    (hdef : ∀ P, unitCircleCount P =
      Set.ncard {s : Sphere Plane | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set Plane) | p ∈ s}.ncard})
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ P Q : Finset Plane, N₀ ≤ P.card →
      (∀ q ∈ Q, 3 ≤ (P.filter (fun p => dist p q = 1)).card) →
      (Q.card : ℝ) ≤ ε * (P.card : ℝ) ^ 2) :
    (fun n : ℕ => ((sSup {k | ∃ P : Finset Plane, P.card = n ∧ unitCircleCount P = k} : ℕ) : ℝ))
      =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hbound ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have h_nonempty : {k | ∃ P : Finset Plane, P.card = n ∧ unitCircleCount P = k}.Nonempty := by
    obtain ⟨P, hP⟩ := exists_finset_plane_card n
    exact ⟨unitCircleCount P, P, hP, rfl⟩
  have h_bdd : BddAbove {k | ∃ P : Finset Plane, P.card = n ∧ unitCircleCount P = k} := by
    refine ⟨n.choose 3, ?_⟩
    rintro k ⟨P, rfl, rfl⟩
    obtain ⟨Q, hQ_eq, hQ_le, _⟩ := exists_finset_centers_of_unitCircles P
    rw [hdef, ← hQ_eq]
    exact hQ_le
  have h_le : ∀ k ∈ {k | ∃ P : Finset Plane, P.card = n ∧ unitCircleCount P = k},
      (k : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    rintro k ⟨P, rfl, rfl⟩
    obtain ⟨Q, hQ_eq, _, hQ_inc⟩ := exists_finset_centers_of_unitCircles P
    rw [hdef, ← hQ_eq]
    exact hN₀ P Q hn hQ_inc
  have h_sup_mem : sSup {k | ∃ P : Finset Plane, P.card = n ∧ unitCircleCount P = k} ∈
      {k | ∃ P : Finset Plane, P.card = n ∧ unitCircleCount P = k} :=
    Nat.sSup_mem h_nonempty h_bdd
  have h_sup_le : ((sSup {k | ∃ P : Finset Plane, P.card = n ∧ unitCircleCount P = k} : ℕ) : ℝ) ≤
      ε * (n : ℝ) ^ 2 := h_le _ h_sup_mem
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact h_sup_le

/-- Any two distinct points `a ≠ b` in the plane lie at distance `1` from at most `2` centers in `Q`. -/
theorem card_common_centers_le_two (Q : Finset Plane) {a b : Plane} (hab : a ≠ b) :
    (Q.filter (fun q => dist a q = 1 ∧ dist b q = 1)).card ≤ 2 := by
  by_contra! h
  rw [Finset.two_lt_card_iff] at h
  rcases h with ⟨q₁, q₂, q₃, hq1, hq2, hq3, h12, h13, h23⟩
  simp only [Finset.mem_filter] at hq1 hq2 hq3
  have hsum12 := (rhombus_diagonal_sum hq1.2.1 hq2.2.1 hq1.2.2 hq2.2.2 hab h12).1
  have hsum13 := (rhombus_diagonal_sum hq1.2.1 hq3.2.1 hq1.2.2 hq3.2.2 hab h13).1
  exact h23 (add_left_cancel (hsum12.symm.trans hsum13))

/-- Any two distinct unit circles centered at `q₁ ≠ q₂` share at most `2` points in `P`. -/
theorem card_common_points_le_two (P : Finset Plane) {q₁ q₂ : Plane} (hq : q₁ ≠ q₂) :
    (P.filter (fun p => dist p q₁ = 1 ∧ dist p q₂ = 1)).card ≤ 2 := by
  by_contra! h
  rw [Finset.two_lt_card_iff] at h
  rcases h with ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  simp only [Finset.mem_filter] at ha hb hc
  have hsum_ab := (rhombus_diagonal_sum ha.2.1 ha.2.2 hb.2.1 hb.2.2 hab hq).1
  have hsum_ac := (rhombus_diagonal_sum ha.2.1 ha.2.2 hc.2.1 hc.2.2 hac hq).1
  exact hbc (add_left_cancel (hsum_ab.trans hsum_ac.symm))

/-- Double-counting pairs of distinct points on unit circles centered in `Q`. -/
theorem sum_offDiag_filter_dist_eq_one_le (P Q : Finset Plane) :
    ∑ q ∈ Q, (P.filter (fun p => dist p q = 1)).offDiag.card ≤ 2 * P.offDiag.card := by
  let r : (Plane × Plane) → Plane → Prop := fun x q => dist x.1 q = 1 ∧ dist x.2 q = 1
  have h_eq : ∀ q ∈ Q, (P.filter (fun p => dist p q = 1)).offDiag =
      Finset.bipartiteBelow r P.offDiag q := by
    intro q _
    ext ⟨a, b⟩
    simp [Finset.mem_offDiag, Finset.mem_bipartiteBelow, r, and_assoc]
    tauto
  have h_sum : ∑ q ∈ Q, (P.filter (fun p => dist p q = 1)).offDiag.card =
      ∑ x ∈ P.offDiag, (Finset.bipartiteAbove r Q x).card := by
    rw [Finset.sum_congr rfl (fun q hq => congr_arg Finset.card (h_eq q hq))]
    exact (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
  rw [h_sum]
  calc ∑ x ∈ P.offDiag, (Finset.bipartiteAbove r Q x).card
    _ ≤ ∑ _x ∈ P.offDiag, 2 := by
      refine Finset.sum_le_sum (fun x hx => ?_)
      rcases Finset.mem_offDiag.mp hx with ⟨_, _, hab⟩
      have h_above : Finset.bipartiteAbove r Q x = Q.filter (fun q => dist x.1 q = 1 ∧ dist x.2 q = 1) := by
        ext q
        simp [Finset.mem_bipartiteAbove, r]
      rw [h_above]
      exact card_common_centers_le_two Q hab
    _ = 2 * P.offDiag.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The number of unit circles in `Q` containing at least `K` points of `P` is at most
`2 * P.card * (P.card - 1) / (K * (K - 1))`. -/
theorem mul_card_centers_ge_le (P Q : Finset Plane) (K : ℕ)
    (hQ : ∀ q ∈ Q, K ≤ (P.filter (fun p => dist p q = 1)).card) :
    (K * (K - 1)) * Q.card ≤ 2 * P.offDiag.card := by
  calc (K * (K - 1)) * Q.card
    _ = ∑ _q ∈ Q, K * (K - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ Q, (P.filter (fun p => dist p q = 1)).offDiag.card := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      rw [Finset.offDiag_card, ← Nat.mul_sub_one]
      have hK := hQ q hq
      exact Nat.mul_le_mul hK (Nat.sub_le_sub_right hK 1)
    _ ≤ 2 * P.offDiag.card := sum_offDiag_filter_dist_eq_one_le P Q

/-- Elementary quadratic upper bound: `3 * Q.card ≤ P.offDiag.card` for `3`-rich unit circles. -/
theorem three_mul_card_centers_le (P Q : Finset Plane)
    (hQ : ∀ q ∈ Q, 3 ≤ (P.filter (fun p => dist p q = 1)).card) :
    3 * Q.card ≤ P.offDiag.card := by
  have h := mul_card_centers_ge_le P Q 3 hQ
  omega

/-- Any point `p₀` in the plane lies on at most `(P.erase p₀).card` unit circles from `Q` when
every circle in `Q` contains at least `3` points of `P`. -/
theorem card_centers_through_point_le (P Q : Finset Plane) (p₀ : Plane)
    (hQ : ∀ q ∈ Q, 3 ≤ (P.filter (fun p => dist p q = 1)).card) :
    (Q.filter (fun q => dist p₀ q = 1)).card ≤ (P.erase p₀).card := by
  let Q₀ := Q.filter (fun q => dist p₀ q = 1)
  let P₀ := P.erase p₀
  let r : Plane → Plane → Prop := fun p q => dist p q = 1
  have h_below : ∀ q ∈ Q₀, 2 ≤ (Finset.bipartiteBelow r P₀ q).card := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqQ, _⟩
    have h_eq : Finset.bipartiteBelow r P₀ q = (P.filter (fun p => dist p q = 1)).erase p₀ := by
      ext p
      simp [Finset.mem_bipartiteBelow, P₀, r, and_assoc]
    rw [h_eq]
    have h3 := hQ q hqQ
    have h_erase := Finset.card_erase_le (s := P.filter (fun p => dist p q = 1)) (a := p₀)
    have h_le : (P.filter (fun p => dist p q = 1)).card - 1 ≤
        ((P.filter (fun p => dist p q = 1)).erase p₀).card := Finset.pred_card_le_card_erase
    omega
  have h_above : ∀ p ∈ P₀, (Finset.bipartiteAbove r Q₀ p).card ≤ 2 := by
    intro p hp
    have hp_ne : p₀ ≠ p := (Finset.ne_of_mem_erase hp).symm
    have h_eq : Finset.bipartiteAbove r Q₀ p = Q.filter (fun q => dist p₀ q = 1 ∧ dist p q = 1) := by
      ext q
      simp [Finset.mem_bipartiteAbove, Q₀, r, and_assoc]
    rw [h_eq]
    exact card_common_centers_le_two Q hp_ne
  have h1 : 2 * Q₀.card ≤ ∑ q ∈ Q₀, (Finset.bipartiteBelow r P₀ q).card := by
    calc 2 * Q₀.card
      _ = ∑ _q ∈ Q₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Q₀, (Finset.bipartiteBelow r P₀ q).card := Finset.sum_le_sum h_below
  have h2 : ∑ p ∈ P₀, (Finset.bipartiteAbove r Q₀ p).card ≤ 2 * P₀.card := by
    calc ∑ p ∈ P₀, (Finset.bipartiteAbove r Q₀ p).card
      _ ≤ ∑ _p ∈ P₀, 2 := Finset.sum_le_sum h_above
      _ = 2 * P₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r] at h2
  dsimp [Q₀, P₀] at h1 h2
  omega

/-- For any cell partition `cell : Plane → κ`, the number of unit circles in `Q` containing at
least `2` points of `P` in the same cell is at most `∑ c : κ, (P.filter (fun p => cell p = c)).offDiag.card`. -/
theorem card_centers_two_in_same_cell_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P Q : Finset Plane) (cell : Plane → κ) :
    (Q.filter (fun q => ∃ c : κ, 2 ≤ (P.filter (fun p => cell p = c ∧ dist p q = 1)).card)).card ≤
      ∑ c : κ, (P.filter (fun p => cell p = c)).offDiag.card := by
  have h_sub : Q.filter (fun q => ∃ c : κ, 2 ≤ (P.filter (fun p => cell p = c ∧ dist p q = 1)).card) ⊆
      Finset.univ.biUnion (fun c : κ =>
        Q.filter (fun q => 2 ≤ ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).card)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqQ, c, hc⟩
    rw [Finset.mem_biUnion]
    refine ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨hqQ, ?_⟩⟩
    rwa [Finset.filter_filter]
  calc (Q.filter (fun q => ∃ c : κ, 2 ≤ (P.filter (fun p => cell p = c ∧ dist p q = 1)).card)).card
    _ ≤ (Finset.univ.biUnion (fun c : κ =>
          Q.filter (fun q => 2 ≤ ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).card))).card :=
        Finset.card_le_card h_sub
    _ ≤ ∑ c : κ, (Q.filter (fun q =>
          2 ≤ ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).card)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ c : κ, (P.filter (fun p => cell p = c)).offDiag.card := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        have h := mul_card_centers_ge_le (P.filter (fun p => cell p = c))
          (Q.filter (fun q => 2 ≤ ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).card)) 2
          (fun q hq => (Finset.mem_filter.mp hq).2)
        omega

/-- For any finite set `s`, `s.card ≤ (if s.Nonempty then 1 else 0) + s.offDiag.card`. -/
lemma card_le_one_add_offDiag_card {α : Type*} [DecidableEq α] (s : Finset α) :
    s.card ≤ (if s.Nonempty then 1 else 0) + s.offDiag.card := by
  split_ifs with h
  · rw [Finset.offDiag_card]
    rcases s.card with _ | _ | n <;> simp [Nat.mul_succ]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

/-- **Cell-Partition Incidence Bound**: Partitioning `P` into cells via `cell : Plane → κ` bounds
the total number of unit-circle incidences by the number of cell-circle crossings plus twice the
sum of within-cell point pairs. -/
theorem sum_incidences_le_cell_partition {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P Q : Finset Plane) (cell : Plane → κ) :
    ∑ q ∈ Q, (P.filter (fun p => dist p q = 1)).card ≤
      ∑ q ∈ Q, (Finset.univ.filter (fun c =>
        (P.filter (fun p => cell p = c ∧ dist p q = 1)).Nonempty)).card +
      2 * ∑ c : κ, (P.filter (fun p => cell p = c)).offDiag.card := by
  have h_part : ∀ q ∈ Q, (P.filter (fun p => dist p q = 1)).card =
      ∑ c : κ, ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).card := by
    intro q _
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp [and_comm]
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr (fun p hp₁ hp₂ => hne ?_)
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hp₁.1.2.symm.trans hp₂.1.2
  rw [Finset.sum_congr rfl h_part, Finset.sum_comm]
  have h_step : ∀ c : κ,
      ∑ q ∈ Q, ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).card ≤
      ∑ q ∈ Q, (if (P.filter (fun p => cell p = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
      2 * (P.filter (fun p => cell p = c)).offDiag.card := by
    intro c
    calc ∑ q ∈ Q, ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).card
      _ ≤ ∑ q ∈ Q, ((if ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).Nonempty
            then 1 else 0) +
          ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).offDiag.card) := by
        refine Finset.sum_le_sum (fun q _ => card_le_one_add_offDiag_card _)
      _ = ∑ q ∈ Q, (if (P.filter (fun p => cell p = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
          ∑ q ∈ Q, ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).offDiag.card := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.filter_filter]
      _ ≤ ∑ q ∈ Q, (if (P.filter (fun p => cell p = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
          2 * (P.filter (fun p => cell p = c)).offDiag.card := by
        gcongr
        exact sum_offDiag_filter_dist_eq_one_le (P.filter (fun p => cell p = c)) Q
  calc ∑ c : κ, ∑ q ∈ Q, ((P.filter (fun p => cell p = c)).filter (fun p => dist p q = 1)).card
    _ ≤ ∑ c : κ, (∑ q ∈ Q, (if (P.filter (fun p => cell p = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
        2 * (P.filter (fun p => cell p = c)).offDiag.card) := Finset.sum_le_sum (fun c _ => h_step c)
    _ = ∑ q ∈ Q, ∑ c : κ, (if (P.filter (fun p => cell p = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
        2 * ∑ c : κ, (P.filter (fun p => cell p = c)).offDiag.card := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
    _ = ∑ q ∈ Q, (Finset.univ.filter (fun c =>
        (P.filter (fun p => cell p = c ∧ dist p q = 1)).Nonempty)).card +
        2 * ∑ c : κ, (P.filter (fun p => cell p = c)).offDiag.card := by
      congr 1
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.card_filter]

/-- **Johnson's Theorem** (vector form): If three unit circles centered at `q₁, q₂, q₃` share a
common point `p₀`, then their pairwise reflections `q₁ + q₂ - p₀`, `q₁ + q₃ - p₀`, `q₂ + q₃ - p₀`
all lie on the unit circle centered at `q₁ + q₂ + q₃ - 2 • p₀`. -/
theorem johnson_unit_circles {p₀ q₁ q₂ q₃ : Plane}
    (h1 : dist p₀ q₁ = 1) (h2 : dist p₀ q₂ = 1) (h3 : dist p₀ q₃ = 1) :
    dist (q₁ + q₂ - p₀) (q₁ + q₂ + q₃ - 2 • p₀) = 1 ∧
    dist (q₁ + q₃ - p₀) (q₁ + q₂ + q₃ - 2 • p₀) = 1 ∧
    dist (q₂ + q₃ - p₀) (q₁ + q₂ + q₃ - 2 • p₀) = 1 := by
  have eq1 : (q₁ + q₂ - p₀) - (q₁ + q₂ + q₃ - 2 • p₀) = p₀ - q₃ := by abel
  have eq2 : (q₁ + q₃ - p₀) - (q₁ + q₂ + q₃ - 2 • p₀) = p₀ - q₂ := by abel
  have eq3 : (q₂ + q₃ - p₀) - (q₁ + q₂ + q₃ - 2 • p₀) = p₀ - q₁ := by abel
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm, eq1, ← dist_eq_norm, h3]
  · rw [dist_eq_norm, eq2, ← dist_eq_norm, h2]
  · rw [dist_eq_norm, eq3, ← dist_eq_norm, h1]

/-- Given a finite set `Q` of centers mapped to triples `f : Plane → Plane × Plane × Plane` such
that any pair of coordinates in a triple determines at most `2` centers in `Q`, there exists a
subset `Q' ⊆ Q` with `Q.card ≤ 4 * Q'.card` whose image `Q'.image f` is `ExplicitDisjoint` and
has cardinality `Q'.card`. -/
lemma exists_explicitDisjoint_subset
    (f : Plane → Plane × Plane × Plane) (Q : Finset Plane)
    (h0 : ∀ q ∈ Q, (Q.filter (fun q' => (f q').2.1 = (f q).2.1 ∧ (f q').2.2 = (f q).2.2)).card ≤ 2)
    (h1 : ∀ q ∈ Q, (Q.filter (fun q' => (f q').1 = (f q).1 ∧ (f q').2.2 = (f q).2.2)).card ≤ 2)
    (h2 : ∀ q ∈ Q, (Q.filter (fun q' => (f q').1 = (f q).1 ∧ (f q').2.1 = (f q).2.1)).card ≤ 2) :
    ∃ Q' ⊆ Q, Q.card ≤ 4 * Q'.card ∧ (Q'.image f).card = Q'.card ∧
      SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint (Q'.image f) := by
  induction' Q using Finset.strongInduction with Q ih
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · refine ⟨∅, Finset.Subset.refl _, by simp, by simp, ⟨?_, ?_, ?_⟩⟩ <;> simp
  · let S₀ := Q.filter (fun q' => (f q').2.1 = (f q).2.1 ∧ (f q').2.2 = (f q).2.2)
    let S₁ := Q.filter (fun q' => (f q').1 = (f q).1 ∧ (f q').2.2 = (f q).2.2)
    let S₂ := Q.filter (fun q' => (f q').1 = (f q).1 ∧ (f q').2.1 = (f q).2.1)
    let S := S₀ ∪ S₁ ∪ S₂
    have hq0 : q ∈ S₀ := Finset.mem_filter.mpr ⟨hq, rfl, rfl⟩
    have hq1 : q ∈ S₁ := Finset.mem_filter.mpr ⟨hq, rfl, rfl⟩
    have hq2 : q ∈ S₂ := Finset.mem_filter.mpr ⟨hq, rfl, rfl⟩
    have hqS : q ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq0)))
    have hS_sub : S ⊆ insert q ((S₀.erase q) ∪ (S₁.erase q) ∪ (S₂.erase q)) := by
      intro x hx
      by_cases hxq : x = q
      · rw [hxq]; exact Finset.mem_insert_self q _
      · apply Finset.mem_insert_of_mem
        rcases Finset.mem_union.mp hx with hx01 | hx2
        · rcases Finset.mem_union.mp hx01 with hx0 | hx1
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hxq, hx0⟩))))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxq, hx1⟩))))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxq, hx2⟩))
    have h_card0 : (S₀.erase q).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hq0]
      have h0q : S₀.card ≤ 2 := h0 q hq
      omega
    have h_card1 : (S₁.erase q).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hq1]
      have h1q : S₁.card ≤ 2 := h1 q hq
      omega
    have h_card2 : (S₂.erase q).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hq2]
      have h2q : S₂.card ≤ 2 := h2 q hq
      omega
    have hS_card : S.card ≤ 4 := by
      calc S.card
        _ ≤ (insert q ((S₀.erase q) ∪ (S₁.erase q) ∪ (S₂.erase q))).card := Finset.card_le_card hS_sub
        _ ≤ 1 + ((S₀.erase q) ∪ (S₁.erase q) ∪ (S₂.erase q)).card := by
          rw [add_comm]; exact Finset.card_insert_le _ _
        _ ≤ 1 + (((S₀.erase q) ∪ (S₁.erase q)).card + (S₂.erase q).card) := by
          gcongr; exact Finset.card_union_le _ _
        _ ≤ 1 + ((S₀.erase q).card + (S₁.erase q).card + (S₂.erase q).card) := by
          gcongr; exact Finset.card_union_le _ _
        _ ≤ 1 + (1 + 1 + 1) := by gcongr
        _ = 4 := rfl
    let Q_rem := Q \ S
    have hQ_rem_sub : Q_rem ⊆ Q := Finset.sdiff_subset
    have hQ_rem_ssub : Q_rem ⊂ Q :=
      ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hq)).2 hqS⟩
    have h0_rem : ∀ x ∈ Q_rem, (Q_rem.filter (fun q' => (f q').2.1 = (f x).2.1 ∧ (f q').2.2 = (f x).2.2)).card ≤ 2 :=
      fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ hQ_rem_sub)).trans (h0 x (hQ_rem_sub hx))
    have h1_rem : ∀ x ∈ Q_rem, (Q_rem.filter (fun q' => (f q').1 = (f x).1 ∧ (f q').2.2 = (f x).2.2)).card ≤ 2 :=
      fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ hQ_rem_sub)).trans (h1 x (hQ_rem_sub hx))
    have h2_rem : ∀ x ∈ Q_rem, (Q_rem.filter (fun q' => (f q').1 = (f x).1 ∧ (f q').2.1 = (f x).2.1)).card ≤ 2 :=
      fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ hQ_rem_sub)).trans (h2 x (hQ_rem_sub hx))
    obtain ⟨Q'', hQ''_sub, hQ''_card, hQ''_img, hQ''_disj⟩ :=
      ih Q_rem hQ_rem_ssub h0_rem h1_rem h2_rem
    have hq_not_mem : q ∉ Q'' := fun h => (Finset.mem_sdiff.mp (hQ''_sub h)).2 hqS
    refine ⟨insert q Q'', Finset.insert_subset_iff.mpr ⟨hq, hQ''_sub.trans hQ_rem_sub⟩, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hq_not_mem]
      have h_sdiff : Q.card ≤ Q_rem.card + S.card := by
        have h_eq : Q_rem.card + (Q ∩ S).card = Q.card := Finset.card_sdiff_add_card_inter Q S
        have h_inter : (Q ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        omega
      omega
    · have hfq_not_mem : f q ∉ Q''.image f := by
        rintro hx
        rcases Finset.mem_image.mp hx with ⟨q', hq', hfq'⟩
        have hq'_Q : q' ∈ Q := hQ_rem_sub (hQ''_sub hq')
        have hq'_S0 : q' ∈ S₀ := Finset.mem_filter.mpr ⟨hq'_Q, by rw [hfq'], by rw [hfq']⟩
        have hq'_S : q' ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq'_S0)))
        exact (Finset.mem_sdiff.mp (hQ''_sub hq')).2 hq'_S
      rw [Finset.image_insert, Finset.card_insert_of_notMem hfq_not_mem,
        Finset.card_insert_of_notMem hq_not_mem, hQ''_img]
    · constructor
      · intro a b c a' h h'
        rw [Finset.image_insert, Finset.mem_insert] at h h'
        rcases h with h | h <;> rcases h' with h' | h'
        · rw [Prod.ext_iff] at h h'; exact h.1.trans h'.1.symm
        · exfalso
          rcases Finset.mem_image.mp h' with ⟨q', hq', hfq'⟩
          have hq'_S0 : q' ∈ S₀ := Finset.mem_filter.mpr ⟨hQ_rem_sub (hQ''_sub hq'), by
            rw [← h, hfq']; exact ⟨rfl, rfl⟩⟩
          exact (Finset.mem_sdiff.mp (hQ''_sub hq')).2
            (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq'_S0))))
        · exfalso
          rcases Finset.mem_image.mp h with ⟨q', hq', hfq'⟩
          have hq'_S0 : q' ∈ S₀ := Finset.mem_filter.mpr ⟨hQ_rem_sub (hQ''_sub hq'), by
            rw [← h', hfq']; exact ⟨rfl, rfl⟩⟩
          exact (Finset.mem_sdiff.mp (hQ''_sub hq')).2
            (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq'_S0))))
        · exact hQ''_disj.inj₀ h h'
      · intro a b c b' h h'
        rw [Finset.image_insert, Finset.mem_insert] at h h'
        rcases h with h | h <;> rcases h' with h' | h'
        · rw [Prod.ext_iff, Prod.ext_iff] at h h'; exact h.2.1.trans h'.2.1.symm
        · exfalso
          rcases Finset.mem_image.mp h' with ⟨q', hq', hfq'⟩
          have hq'_S1 : q' ∈ S₁ := Finset.mem_filter.mpr ⟨hQ_rem_sub (hQ''_sub hq'), by
            rw [← h, hfq']; exact ⟨rfl, rfl⟩⟩
          exact (Finset.mem_sdiff.mp (hQ''_sub hq')).2
            (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq'_S1))))
        · exfalso
          rcases Finset.mem_image.mp h with ⟨q', hq', hfq'⟩
          have hq'_S1 : q' ∈ S₁ := Finset.mem_filter.mpr ⟨hQ_rem_sub (hQ''_sub hq'), by
            rw [← h', hfq']; exact ⟨rfl, rfl⟩⟩
          exact (Finset.mem_sdiff.mp (hQ''_sub hq')).2
            (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq'_S1))))
        · exact hQ''_disj.inj₁ h h'
      · intro a b c c' h h'
        rw [Finset.image_insert, Finset.mem_insert] at h h'
        rcases h with h | h <;> rcases h' with h' | h'
        · rw [Prod.ext_iff, Prod.ext_iff] at h h'; exact h.2.2.trans h'.2.2.symm
        · exfalso
          rcases Finset.mem_image.mp h' with ⟨q', hq', hfq'⟩
          have hq'_S2 : q' ∈ S₂ := Finset.mem_filter.mpr ⟨hQ_rem_sub (hQ''_sub hq'), by
            rw [← h, hfq']; exact ⟨rfl, rfl⟩⟩
          exact (Finset.mem_sdiff.mp (hQ''_sub hq')).2
            (Finset.mem_union.mpr (Or.inr hq'_S2))
        · exfalso
          rcases Finset.mem_image.mp h with ⟨q', hq', hfq'⟩
          have hq'_S2 : q' ∈ S₂ := Finset.mem_filter.mpr ⟨hQ_rem_sub (hQ''_sub hq'), by
            rw [← h', hfq']; exact ⟨rfl, rfl⟩⟩
          exact (Finset.mem_sdiff.mp (hQ''_sub hq')).2
            (Finset.mem_union.mpr (Or.inr hq'_S2))
        · exact hQ''_disj.inj₂ h h'

set_option linter.style.existsImplication false in
/-- From any finite set `Q` of `3`-rich unit circle centers for `P`, we can extract a subset
`Q' ⊆ Q` with `Q.card ≤ 4 * Q'.card` and an `ExplicitDisjoint` family of triples `Q'.image f` of
distinct points of `P`. -/
theorem exists_explicitDisjoint_unitCircle_triples (P Q : Finset Plane)
    (hQ : ∀ q ∈ Q, 3 ≤ (P.filter (fun p => dist p q = 1)).card) :
    ∃ (f : Plane → Plane × Plane × Plane) (Q' : Finset Plane),
      Q' ⊆ Q ∧ Q.card ≤ 4 * Q'.card ∧ (Q'.image f).card = Q'.card ∧
      SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint (Q'.image f) ∧
      ∀ q ∈ Q', (f q).1 ∈ P ∧ (f q).2.1 ∈ P ∧ (f q).2.2 ∈ P ∧
        (f q).1 ≠ (f q).2.1 ∧ (f q).1 ≠ (f q).2.2 ∧ (f q).2.1 ≠ (f q).2.2 ∧
        dist (f q).1 q = 1 ∧ dist (f q).2.1 q = 1 ∧ dist (f q).2.2 q = 1 := by
  classical
  have hex : ∀ q, ∃ x : Plane × Plane × Plane,
      q ∈ Q → x.1 ∈ P ∧ x.2.1 ∈ P ∧ x.2.2 ∈ P ∧
        x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧
        dist x.1 q = 1 ∧ dist x.2.1 q = 1 ∧ dist x.2.2 q = 1 := by
    intro q
    by_cases hq : q ∈ Q
    · have h3 : 2 < (P.filter (fun p => dist p q = 1)).card := hQ q hq
      rw [Finset.two_lt_card_iff] at h3
      rcases h3 with ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
      simp only [Finset.mem_filter] at ha hb hc
      exact ⟨(a, b, c), fun _ => ⟨ha.1, hb.1, hc.1, hab, hac, hbc, ha.2, hb.2, hc.2⟩⟩
    · exact ⟨(0, 0, 0), fun h => (hq h).elim⟩
  choose f hf using hex
  have h0 : ∀ q ∈ Q, (Q.filter (fun q' => (f q').2.1 = (f q).2.1 ∧ (f q').2.2 = (f q).2.2)).card ≤ 2 := by
    intro q hq
    have hfq := hf q hq
    refine (Finset.card_le_card ?_).trans (card_common_centers_le_two Q hfq.2.2.2.2.2.1)
    intro q' hq'
    rcases Finset.mem_filter.mp hq' with ⟨hq'Q, h1, h2⟩
    have hfq' := hf q' hq'Q
    exact Finset.mem_filter.mpr ⟨hq'Q, h1 ▸ hfq'.2.2.2.2.2.2.2.1, h2 ▸ hfq'.2.2.2.2.2.2.2.2⟩
  have h1 : ∀ q ∈ Q, (Q.filter (fun q' => (f q').1 = (f q).1 ∧ (f q').2.2 = (f q).2.2)).card ≤ 2 := by
    intro q hq
    have hfq := hf q hq
    refine (Finset.card_le_card ?_).trans (card_common_centers_le_two Q hfq.2.2.2.2.1)
    intro q' hq'
    rcases Finset.mem_filter.mp hq' with ⟨hq'Q, h1, h2⟩
    have hfq' := hf q' hq'Q
    exact Finset.mem_filter.mpr ⟨hq'Q, h1 ▸ hfq'.2.2.2.2.2.2.1, h2 ▸ hfq'.2.2.2.2.2.2.2.2⟩
  have h2 : ∀ q ∈ Q, (Q.filter (fun q' => (f q').1 = (f q).1 ∧ (f q').2.1 = (f q).2.1)).card ≤ 2 := by
    intro q hq
    have hfq := hf q hq
    refine (Finset.card_le_card ?_).trans (card_common_centers_le_two Q hfq.2.2.2.1)
    intro q' hq'
    rcases Finset.mem_filter.mp hq' with ⟨hq'Q, h1, h2⟩
    have hfq' := hf q' hq'Q
    exact Finset.mem_filter.mpr ⟨hq'Q, h1 ▸ hfq'.2.2.2.2.2.2.1, h2 ▸ hfq'.2.2.2.2.2.2.2.1⟩
  obtain ⟨Q', hQ'_sub, hQ'_card, hQ'_img, hQ'_disj⟩ := exists_explicitDisjoint_subset f Q h0 h1 h2
  exact ⟨f, Q', hQ'_sub, hQ'_card, hQ'_img, hQ'_disj, fun q hq => hf q (hQ'_sub hq)⟩

/-- Ruzsa-Szemerédi $(6,3)$ bound for tripartite hypergraphs on a `Finset`: if `t` is both
`ExplicitDisjoint` and `NoAccidental`, then `t.card ≤ ε * n ^ 2` for large `n`. -/
theorem card_le_of_explicitDisjoint_noAccidental {α : Type*} [DecidableEq α] [Fintype α]
    (t : Finset (α × α × α))
    [SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint t]
    [SimpleGraph.TripartiteFromTriangles.NoAccidental t]
    {ε : ℝ} (hε : 0 < ε)
    (hn : ⌊(SimpleGraph.triangleRemovalBound (ε / 9) * 27)⁻¹⌋₊ + 1 ≤ Fintype.card α) :
    (t.card : ℝ) < ε * (Fintype.card α : ℝ) ^ 2 := by
  by_contra! ht
  have hcard_pos : 0 < Fintype.card α := by omega
  rw [Nat.add_one_le_iff, Nat.floor_lt' (by positivity),
    inv_lt_iff_one_lt_mul₀' (by positivity)] at hn
  have hfar : (SimpleGraph.TripartiteFromTriangles.graph t).FarFromTriangleFree (ε / 9) := by
    refine SimpleGraph.TripartiteFromTriangles.farFromTriangleFree t ?_
    push_cast
    linarith
  have h1 := hfar.le_card_cliqueFinset
  rw [SimpleGraph.TripartiteFromTriangles.card_triangles] at h1
  have h2 : (t.card : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 := by
    have h_card : t.card ≤ ((Finset.univ : Finset α) ×ˢ (Finset.univ : Finset α)).card := by
      rw [← Finset.card_image_of_injOn (f := fun x : α × α × α => (x.1, x.2.1))]
      · exact Finset.card_le_card (Finset.subset_univ _)
      · intro x hx y hy hxy
        rcases x with ⟨a, b, c⟩
        rcases y with ⟨a', b', c'⟩
        simp only [Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        rw [SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint.inj₂ hx hy]
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr h_card
  have hcard_sum : (Fintype.card (α ⊕ α ⊕ α) : ℝ) = 3 * (Fintype.card α : ℝ) := by
    simp [Fintype.card_sum]; ring
  rw [hcard_sum] at h1
  have h3 : SimpleGraph.triangleRemovalBound (ε / 9) * 27 * (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ 2 ≤
      1 * (Fintype.card α : ℝ) ^ 2 := by
    calc SimpleGraph.triangleRemovalBound (ε / 9) * 27 * (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ 2
      _ = SimpleGraph.triangleRemovalBound (ε / 9) * (3 * (Fintype.card α : ℝ)) ^ 3 := by ring
      _ ≤ (t.card : ℝ) := h1
      _ ≤ 1 * (Fintype.card α : ℝ) ^ 2 := by linarith
  have h4 := le_of_mul_le_mul_right h3 (by positivity : (0 : ℝ) < (Fintype.card α : ℝ) ^ 2)
  linarith

/-- Every `3`-clique in `TripartiteFromTriangles.graph t` comes from a triple `(a, b, c)` whose
three pairs of coordinates each extend to an element of `t`. -/
lemma card_cliqueFinset_le_card_triples {α : Type*} [DecidableEq α] [Fintype α]
    (t : Finset (α × α × α)) :
    ((SimpleGraph.TripartiteFromTriangles.graph t).cliqueFinset 3).card ≤
      (Finset.univ.filter (fun x : α × α × α =>
        (∃ c', (x.1, x.2.1, c') ∈ t) ∧
        (∃ b', (x.1, b', x.2.2) ∈ t) ∧
        (∃ a', (a', x.2.1, x.2.2) ∈ t))).card := by
  rw [← Finset.card_map SimpleGraph.TripartiteFromTriangles.toTriangle]
  refine Finset.card_le_card (fun s hs => ?_)
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs
  obtain ⟨a, b, c, habc, hab, hac, hbc⟩ :=
    SimpleGraph.TripartiteFromTriangles.graph_triple hxy hxz hyz
  rw [Finset.mem_map]
  refine ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, habc⟩
  · exact SimpleGraph.TripartiteFromTriangles.Graph.in₀₁_iff.mp hab
  · exact SimpleGraph.TripartiteFromTriangles.Graph.in₀₂_iff.mp hac
  · exact SimpleGraph.TripartiteFromTriangles.Graph.in₁₂_iff.mp hbc

/-- The number of `3`-cliques in `TripartiteFromTriangles.graph t` is bounded by the sum over
`c : α` of the cardinalities of the slices `t.filter (fun y => (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))`. -/
theorem card_cliqueFinset_le_sum_slice {α : Type*} [DecidableEq α] [Fintype α]
    (t : Finset (α × α × α)) :
    ((SimpleGraph.TripartiteFromTriangles.graph t).cliqueFinset 3).card ≤
      ∑ c : α, (t.filter (fun y =>
        (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))).card := by
  refine (card_cliqueFinset_le_card_triples t).trans ?_
  have h_sub : Finset.univ.filter (fun x : α × α × α =>
      (∃ c', (x.1, x.2.1, c') ∈ t) ∧
      (∃ b', (x.1, b', x.2.2) ∈ t) ∧
      (∃ a', (a', x.2.1, x.2.2) ∈ t)) ⊆
      Finset.univ.biUnion (fun c : α =>
        (t.filter (fun y => (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))).image
          (fun y => (y.1, y.2.1, c))) := by
    rintro ⟨a, b, c⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨_, ⟨c', hc'⟩, hb', ha'⟩
    rw [Finset.mem_biUnion]
    refine ⟨c, Finset.mem_univ c, Finset.mem_image.mpr ⟨(a, b, c'), ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨hc', hb', ha'⟩
  calc (Finset.univ.filter (fun x : α × α × α =>
        (∃ c', (x.1, x.2.1, c') ∈ t) ∧
        (∃ b', (x.1, b', x.2.2) ∈ t) ∧
        (∃ a', (a', x.2.1, x.2.2) ∈ t))).card
    _ ≤ (Finset.univ.biUnion (fun c : α =>
          (t.filter (fun y => (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))).image
            (fun y => (y.1, y.2.1, c)))).card := Finset.card_le_card h_sub
    _ ≤ ∑ c : α, ((t.filter (fun y => (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))).image
          (fun y => (y.1, y.2.1, c))).card := Finset.card_biUnion_le
    _ ≤ ∑ c : α, (t.filter (fun y => (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)

/-- Quantitative Triangle Removal bound for `ExplicitDisjoint` tripartite hypergraphs without
requiring `NoAccidental`: if the total number of triangles in `graph t` is strictly less than
`triangleRemovalBound (ε / 9) * 27 * n ^ 3`, then `t.card < ε * n ^ 2`. -/
theorem card_le_of_explicitDisjoint_triangles_lt {α : Type*} [DecidableEq α] [Fintype α]
    (t : Finset (α × α × α))
    [SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint t]
    {ε : ℝ}
    (htri : (((SimpleGraph.TripartiteFromTriangles.graph t).cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound (ε / 9) * 27 * (Fintype.card α : ℝ) ^ 3) :
    (t.card : ℝ) < ε * (Fintype.card α : ℝ) ^ 2 := by
  by_contra! ht
  have hfar : (SimpleGraph.TripartiteFromTriangles.graph t).FarFromTriangleFree (ε / 9) := by
    refine SimpleGraph.TripartiteFromTriangles.farFromTriangleFree t ?_
    push_cast
    linarith
  have h1 := hfar.le_card_cliqueFinset
  have hcard_sum : (Fintype.card (α ⊕ α ⊕ α) : ℝ) = 3 * (Fintype.card α : ℝ) := by
    simp [Fintype.card_sum]; ring
  rw [hcard_sum] at h1
  linarith

/-- Quantitative Triangle Removal bound via slices: if every slice `c : α` has size strictly less
than `triangleRemovalBound (ε / 9) * 27 * n ^ 2`, then `t.card < ε * n ^ 2`. -/
theorem card_le_of_explicitDisjoint_slice_lt {α : Type*} [DecidableEq α] [Fintype α]
    (t : Finset (α × α × α))
    [SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint t]
    {ε : ℝ} (hpos : 0 < Fintype.card α)
    (hslice : ∀ c : α, ((t.filter (fun y =>
        (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))).card : ℝ) <
      SimpleGraph.triangleRemovalBound (ε / 9) * 27 * (Fintype.card α : ℝ) ^ 2) :
    (t.card : ℝ) < ε * (Fintype.card α : ℝ) ^ 2 := by
  refine card_le_of_explicitDisjoint_triangles_lt t ?_
  have h1 : (((SimpleGraph.TripartiteFromTriangles.graph t).cliqueFinset 3).card : ℝ) ≤
      ∑ c : α, ((t.filter (fun y =>
        (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))).card : ℝ) := by
    exact_mod_cast card_cliqueFinset_le_sum_slice t
  have h2 : ∑ c : α, ((t.filter (fun y =>
        (∃ b', (y.1, b', c) ∈ t) ∧ (∃ a', (a', y.2.1, c) ∈ t))).card : ℝ) <
      ∑ _c : α, SimpleGraph.triangleRemovalBound (ε / 9) * 27 * (Fintype.card α : ℝ) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos)) ?_
    intro c _
    exact hslice c
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith [h1, h2,
    (by ring : (Fintype.card α : ℝ) * (SimpleGraph.triangleRemovalBound (ε / 9) * 27 * (Fintype.card α : ℝ) ^ 2) =
      SimpleGraph.triangleRemovalBound (ε / 9) * 27 * (Fintype.card α : ℝ) ^ 3)]

/-- **Bounded-Ball Slice Localization**: If `(a, b, c') = f q₁`, `(a, b', c) = f q₂`, and
`(a', b, c) = f q₃` come from unit circles centered at `q₁, q₂, q₃`, then `a, b, c', q₁` all lie
within distance `2, 2, 4, 3` of `c`. -/
theorem dist_le_of_unitCircle_slice {a b c c' q₁ q₂ q₃ : Plane}
    (ha1 : dist a q₁ = 1) (hc'1 : dist c' q₁ = 1)
    (ha2 : dist a q₂ = 1) (hc2 : dist c q₂ = 1)
    (hb3 : dist b q₃ = 1) (hc3 : dist c q₃ = 1) :
    dist a c ≤ 2 ∧ dist b c ≤ 2 ∧ dist q₁ c ≤ 3 ∧ dist c' c ≤ 4 := by
  have hac : dist a c ≤ 2 := by
    calc dist a c ≤ dist a q₂ + dist q₂ c := dist_triangle a q₂ c
      _ = dist a q₂ + dist c q₂ := by rw [dist_comm q₂ c]
      _ = 2 := by linarith
  have hbc : dist b c ≤ 2 := by
    calc dist b c ≤ dist b q₃ + dist q₃ c := dist_triangle b q₃ c
      _ = dist b q₃ + dist c q₃ := by rw [dist_comm q₃ c]
      _ = 2 := by linarith
  have hq1c : dist q₁ c ≤ 3 := by
    calc dist q₁ c ≤ dist q₁ a + dist a c := dist_triangle q₁ a c
      _ = dist a q₁ + dist a c := by rw [dist_comm q₁ a]
      _ ≤ 3 := by linarith
  have hc'c : dist c' c ≤ 4 := by
    calc dist c' c ≤ dist c' q₁ + dist q₁ c := dist_triangle c' q₁ c
      _ ≤ 4 := by linarith
  exact ⟨hac, hbc, hq1c, hc'c⟩

/-- **Solymosi's Monotonic Block Bound**: Any subset `S ⊆ Fin N × Fin N` of block pairs containing
no distinct pair `(x, y)` with `x.1 ≤ y.1` and `y.2 ≤ x.2` has cardinality at most `2 * N`. -/
theorem card_monotonic_blocks_le {N : ℕ} (S : Finset (Fin N × Fin N))
    (hmono : ∀ x ∈ S, ∀ y ∈ S, x.1.val ≤ y.1.val → y.2.val ≤ x.2.val → x = y) :
    S.card ≤ 2 * N := by
  rw [← Finset.card_image_of_injOn (f := fun x : Fin N × Fin N => x.1.val + x.2.val)]
  · refine (Finset.card_le_card (s := S.image (fun x => x.1.val + x.2.val))
      (t := Finset.range (2 * N)) ?_).trans (by simp)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨i, j⟩, _, rfl⟩
    rw [Finset.mem_range]
    omega
  · intro x hx y hy hsum
    dsimp only at hsum
    rcases le_total x.1.val y.1.val with hle | hle
    · exact hmono x hx y hy hle (by omega)
    · exact (hmono y hy x hx hle (by omega)).symm

/-- For any `a₁, a₂` on the unit circle centered at `q` and any reference point `q₀`,
`dist a₁ q₀ ^ 2 - dist a₂ q₀ ^ 2 ≤ dist a₁ a₂ * dist q q₀ * 2`. -/
theorem dist_sq_sub_dist_sq_le_of_unit_circle
    {a₁ a₂ q₀ q : Plane}
    (h1 : dist a₁ q = 1) (h2 : dist a₂ q = 1) :
    dist a₁ q₀ ^ 2 - dist a₂ q₀ ^ 2 ≤ dist a₁ a₂ * dist q q₀ * 2 := by
  by_contra! hlt
  have h := dist_sq_sub_dist_sq_gt_of_center_shift hlt
  rw [h1, h2] at h
  exact lt_irrefl _ h

/-- If `p` lies on the unit circle centered at `q`, then `|dist p q₀ - 1| ≤ dist q q₀` for any
reference center `q₀`. -/
theorem abs_dist_sub_one_le_dist_center
    {p q q₀ : Plane} (hp : dist p q = 1) :
    |dist p q₀ - 1| ≤ dist q q₀ := by
  rw [abs_sub_le_iff]
  have h1 : dist p q₀ ≤ dist p q + dist q q₀ := dist_triangle p q q₀
  have h2 : dist p q ≤ dist p q₀ + dist q₀ q := dist_triangle p q₀ q
  rw [hp] at h1 h2
  rw [dist_comm q₀ q] at h2
  constructor <;> linarith

/-- For any two points `a₁, a₂` on the unit circle centered at `q` and any reference point `q₀`,
`dist a₁ q₀ ^ 2 - dist a₂ q₀ ^ 2 ≤ 4 * dist q q₀`. -/
theorem dist_sq_sub_dist_sq_le_four_mul_dist
    {a₁ a₂ q₀ q : Plane}
    (h1 : dist a₁ q = 1) (h2 : dist a₂ q = 1) :
    dist a₁ q₀ ^ 2 - dist a₂ q₀ ^ 2 ≤ 4 * dist q q₀ := by
  have hle := dist_sq_sub_dist_sq_le_of_unit_circle (q₀ := q₀) h1 h2
  have hab : dist a₁ a₂ ≤ 2 := by
    calc dist a₁ a₂ ≤ dist a₁ q + dist q a₂ := dist_triangle a₁ q a₂
      _ = dist a₁ q + dist a₂ q := by rw [dist_comm q a₂]
      _ = 2 := by linarith
  have hq : 0 ≤ dist q q₀ := dist_nonneg
  nlinarith

/-- Coordinate bound from Euclidean distance: if `dist p q ≤ R`, then `|p 0 - q 0| ≤ R` and
`|p 1 - q 1| ≤ R`. -/
theorem abs_sub_coords_le_of_dist_le {p q : Plane} {R : ℝ} (hR : 0 ≤ R) (h : dist p q ≤ R) :
    |p 0 - q 0| ≤ R ∧ |p 1 - q 1| ≤ R := by
  have hsq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ R ^ 2 := by
    rw [← dist_sq_eq_coords]
    exact pow_le_pow_left₀ dist_nonneg h 2
  have h0 : |p 0 - q 0| ≤ R := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p 1 - q 1)]
  have h1 : |p 1 - q 1| ≤ R := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p 0 - q 0)]
  exact ⟨h0, h1⟩

/-- Dual of `sum_offDiag_filter_dist_eq_one_le`: double-counting pairs of distinct centers in `Q`
containing points of `P`. -/
theorem sum_offDiag_centers_filter_dist_eq_one_le (P Q : Finset Plane) :
    ∑ p ∈ P, (Q.filter (fun q => dist p q = 1)).offDiag.card ≤ 2 * Q.offDiag.card := by
  let r : (Plane × Plane) → Plane → Prop := fun x p => dist p x.1 = 1 ∧ dist p x.2 = 1
  have h_eq : ∀ p ∈ P, (Q.filter (fun q => dist p q = 1)).offDiag =
      Finset.bipartiteBelow r Q.offDiag p := by
    intro p _
    ext ⟨q₁, q₂⟩
    simp [Finset.mem_offDiag, Finset.mem_bipartiteBelow, r, and_assoc]
    tauto
  have h_sum : ∑ p ∈ P, (Q.filter (fun q => dist p q = 1)).offDiag.card =
      ∑ x ∈ Q.offDiag, (Finset.bipartiteAbove r P x).card := by
    rw [Finset.sum_congr rfl (fun p hp => congr_arg Finset.card (h_eq p hp))]
    exact (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
  rw [h_sum]
  calc ∑ x ∈ Q.offDiag, (Finset.bipartiteAbove r P x).card
    _ ≤ ∑ _x ∈ Q.offDiag, 2 := by
      refine Finset.sum_le_sum (fun x hx => ?_)
      rcases Finset.mem_offDiag.mp hx with ⟨_, _, hq⟩
      have h_above : Finset.bipartiteAbove r P x = P.filter (fun p => dist p x.1 = 1 ∧ dist p x.2 = 1) := by
        ext p
        simp [Finset.mem_bipartiteAbove, r]
      rw [h_above]
      exact card_common_points_le_two P hq
    _ = 2 * Q.offDiag.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Dual Cell-Partition Incidence Bound**: Partitioning `Q` into cells via `qcell : Plane → κ`
bounds the total number of unit-circle incidences by the number of point-cell crossings plus twice
the sum of within-cell center pairs. -/
theorem sum_incidences_le_center_cell_partition {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P Q : Finset Plane) (qcell : Plane → κ) :
    ∑ p ∈ P, (Q.filter (fun q => dist p q = 1)).card ≤
      ∑ p ∈ P, (Finset.univ.filter (fun c =>
        (Q.filter (fun q => qcell q = c ∧ dist p q = 1)).Nonempty)).card +
      2 * ∑ c : κ, (Q.filter (fun q => qcell q = c)).offDiag.card := by
  have h_part : ∀ p ∈ P, (Q.filter (fun q => dist p q = 1)).card =
      ∑ c : κ, ((Q.filter (fun q => qcell q = c)).filter (fun q => dist p q = 1)).card := by
    intro p _
    rw [← Finset.card_biUnion]
    · congr 1
      ext q
      simp [and_comm]
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr (fun q hq₁ hq₂ => hne ?_)
      simp only [Finset.mem_filter] at hq₁ hq₂
      exact hq₁.1.2.symm.trans hq₂.1.2
  rw [Finset.sum_congr rfl h_part, Finset.sum_comm]
  have h_step : ∀ c : κ,
      ∑ p ∈ P, ((Q.filter (fun q => qcell q = c)).filter (fun q => dist p q = 1)).card ≤
      ∑ p ∈ P, (if (Q.filter (fun q => qcell q = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
      2 * (Q.filter (fun q => qcell q = c)).offDiag.card := by
    intro c
    calc ∑ p ∈ P, ((Q.filter (fun q => qcell q = c)).filter (fun q => dist p q = 1)).card
      _ ≤ ∑ p ∈ P, ((if ((Q.filter (fun q => qcell q = c)).filter (fun q => dist p q = 1)).Nonempty
            then 1 else 0) +
          ((Q.filter (fun q => qcell q = c)).filter (fun q => dist p q = 1)).offDiag.card) := by
        refine Finset.sum_le_sum (fun p _ => card_le_one_add_offDiag_card _)
      _ = ∑ p ∈ P, (if (Q.filter (fun q => qcell q = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
          ∑ p ∈ P, ((Q.filter (fun q => qcell q = c)).filter (fun q => dist p q = 1)).offDiag.card := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.filter_filter]
      _ ≤ ∑ p ∈ P, (if (Q.filter (fun q => qcell q = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
          2 * (Q.filter (fun q => qcell q = c)).offDiag.card := by
        gcongr
        exact sum_offDiag_centers_filter_dist_eq_one_le P (Q.filter (fun q => qcell q = c))
  calc ∑ c : κ, ∑ p ∈ P, ((Q.filter (fun q => qcell q = c)).filter (fun q => dist p q = 1)).card
    _ ≤ ∑ c : κ, (∑ p ∈ P, (if (Q.filter (fun q => qcell q = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
        2 * (Q.filter (fun q => qcell q = c)).offDiag.card) := Finset.sum_le_sum (fun c _ => h_step c)
    _ = ∑ p ∈ P, ∑ c : κ, (if (Q.filter (fun q => qcell q = c ∧ dist p q = 1)).Nonempty then 1 else 0) +
        2 * ∑ c : κ, (Q.filter (fun q => qcell q = c)).offDiag.card := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
    _ = ∑ p ∈ P, (Finset.univ.filter (fun c =>
        (Q.filter (fun q => qcell q = c ∧ dist p q = 1)).Nonempty)).card +
        2 * ∑ c : κ, (Q.filter (fun q => qcell q = c)).offDiag.card := by
      congr 1
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.card_filter]

/-- **Radical-Axis Bilinear Identity**: If `a, b` lie on the unit circle centered at `q`, then for
any reference point `q₀`, `dist a q₀ ^ 2 - dist b q₀ ^ 2 = 2 * ((a 0 - b 0) * (q 0 - q₀ 0) + (a 1 - b 1) * (q 1 - q₀ 1))`. -/
theorem radical_axis_identity {a b q q₀ : Plane}
    (ha : dist a q = 1) (hb : dist b q = 1) :
    dist a q₀ ^ 2 - dist b q₀ ^ 2 =
      2 * ((a 0 - b 0) * (q 0 - q₀ 0) + (a 1 - b 1) * (q 1 - q₀ 1)) := by
  have ha_sq : (a 0 - q 0) ^ 2 + (a 1 - q 1) ^ 2 = 1 := by
    rw [← dist_sq_eq_coords, ha, one_pow]
  have hb_sq : (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 = 1 := by
    rw [← dist_sq_eq_coords, hb, one_pow]
  rw [dist_sq_eq_coords a q₀, dist_sq_eq_coords b q₀]
  linarith

/-- **Six-Cycle Radical Orthogonality**: In any unit-distance `6`-cycle `a - q₁ - b - q₃ - c - q₂ - a`,
`((a 0 - b 0) * (q₁ 0 - q₂ 0) + (a 1 - b 1) * (q₁ 1 - q₂ 1)) + ((b 0 - c 0) * (q₃ 0 - q₂ 0) + (b 1 - c 1) * (q₃ 1 - q₂ 1)) = 0`. -/
theorem six_cycle_radical_sum {a b c q₁ q₂ q₃ : Plane}
    (ha1 : dist a q₁ = 1) (hb1 : dist b q₁ = 1)
    (ha2 : dist a q₂ = 1) (hc2 : dist c q₂ = 1)
    (hb3 : dist b q₃ = 1) (hc3 : dist c q₃ = 1) :
    ((a 0 - b 0) * (q₁ 0 - q₂ 0) + (a 1 - b 1) * (q₁ 1 - q₂ 1)) +
      ((b 0 - c 0) * (q₃ 0 - q₂ 0) + (b 1 - c 1) * (q₃ 1 - q₂ 1)) = 0 := by
  have h1 := radical_axis_identity (q₀ := q₂) ha1 hb1
  have h2 := radical_axis_identity (q₀ := q₂) hc2 ha2
  have h3 := radical_axis_identity (q₀ := q₂) hb3 hc3
  linarith

/-- For `a, b` on the unit circle centered at `q₁` and `a` on the unit circle centered at `q₂`,
`dist b q₂ ^ 2 - 1 = 2 * ((b 0 - a 0) * (q₁ 0 - q₂ 0) + (b 1 - a 1) * (q₁ 1 - q₂ 1))`. -/
theorem dist_sq_sub_one_eq_of_unit_circle {a b q₁ q₂ : Plane}
    (ha1 : dist a q₁ = 1) (hb1 : dist b q₁ = 1) (ha2 : dist a q₂ = 1) :
    dist b q₂ ^ 2 - 1 =
      2 * ((b 0 - a 0) * (q₁ 0 - q₂ 0) + (b 1 - a 1) * (q₁ 1 - q₂ 1)) := by
  have h := radical_axis_identity (q₀ := q₂) hb1 ha1
  rw [ha2, one_pow] at h
  exact h

/-- **Shared-Point Radial-Difference Identity**: If `q₁` contains `a, b` and `q₂` contains `a', b`,
then for any reference center `q₀`, `dist a q₀ ^ 2 - dist a' q₀ ^ 2` decomposes into a sector-width
shift `(a - a') · (q₁ - q₀)` plus the crossing term `(a' - b) · (q₁ - q₂)`. -/
theorem shared_point_radial_diff {a a' b q₁ q₂ q₀ : Plane}
    (ha1 : dist a q₁ = 1) (hb1 : dist b q₁ = 1)
    (ha'2 : dist a' q₂ = 1) (hb2 : dist b q₂ = 1) :
    dist a q₀ ^ 2 - dist a' q₀ ^ 2 =
      2 * ((a 0 - a' 0) * (q₁ 0 - q₀ 0) + (a 1 - a' 1) * (q₁ 1 - q₀ 1)) +
      2 * ((a' 0 - b 0) * (q₁ 0 - q₂ 0) + (a' 1 - b 1) * (q₁ 1 - q₂ 1)) := by
  have h1 := radical_axis_identity (q₀ := q₀) ha1 hb1
  have h2 := radical_axis_identity (q₀ := q₀) ha'2 hb2
  linarith

/-- The difference between `dist a q₀ ^ 2 - dist a' q₀ ^ 2` and the crossing term
`2 * ((a' 0 - b 0) * (q₁ 0 - q₂ 0) + (a' 1 - b 1) * (q₁ 1 - q₂ 1))` is bounded by
`2 * (dist a a' * dist q₁ q₀)`. -/
theorem shared_point_radial_diff_sub_crossing_le {a a' b q₁ q₂ q₀ : Plane}
    (ha1 : dist a q₁ = 1) (hb1 : dist b q₁ = 1)
    (ha'2 : dist a' q₂ = 1) (hb2 : dist b q₂ = 1) :
    (dist a q₀ ^ 2 - dist a' q₀ ^ 2) -
      2 * ((a' 0 - b 0) * (q₁ 0 - q₂ 0) + (a' 1 - b 1) * (q₁ 1 - q₂ 1)) ≤
      2 * (dist a a' * dist q₁ q₀) := by
  rw [shared_point_radial_diff ha1 hb1 ha'2 hb2, add_sub_cancel_right]
  have hcs : ((a 0 - a' 0) * (q₁ 0 - q₀ 0) + (a 1 - a' 1) * (q₁ 1 - q₀ 1)) ^ 2 ≤
      (dist a a' * dist q₁ q₀) ^ 2 := by
    rw [mul_pow, dist_sq_eq_coords a a', dist_sq_eq_coords q₁ q₀]
    linarith [sq_nonneg ((a 0 - a' 0) * (q₁ 1 - q₀ 1) - (a 1 - a' 1) * (q₁ 0 - q₀ 0))]
  have hnonneg : 0 ≤ dist a a' * dist q₁ q₀ := by positivity
  have hinner : (a 0 - a' 0) * (q₁ 0 - q₀ 0) + (a 1 - a' 1) * (q₁ 1 - q₀ 1) ≤
      dist a a' * dist q₁ q₀ := by
    by_contra! hgt
    have : (dist a a' * dist q₁ q₀) ^ 2 <
        ((a 0 - a' 0) * (q₁ 0 - q₀ 0) + (a 1 - a' 1) * (q₁ 1 - q₀ 1)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_lt_mul_self hnonneg hgt
    linarith
  linarith

/-- Lower-bound companion to `shared_point_radial_diff_sub_crossing_le`: the crossing term
`2 * ((a' 0 - b 0) * (q₁ 0 - q₂ 0) + (a' 1 - b 1) * (q₁ 1 - q₂ 1))` exceeds
`dist a q₀ ^ 2 - dist a' q₀ ^ 2` by at most `2 * (dist a a' * dist q₁ q₀)`. -/
theorem crossing_sub_shared_point_radial_diff_le {a a' b q₁ q₂ q₀ : Plane}
    (ha1 : dist a q₁ = 1) (hb1 : dist b q₁ = 1)
    (ha'2 : dist a' q₂ = 1) (hb2 : dist b q₂ = 1) :
    2 * ((a' 0 - b 0) * (q₁ 0 - q₂ 0) + (a' 1 - b 1) * (q₁ 1 - q₂ 1)) -
      (dist a q₀ ^ 2 - dist a' q₀ ^ 2) ≤
      2 * (dist a a' * dist q₁ q₀) := by
  have h := shared_point_radial_diff_sub_crossing_le (q₀ := q₀) ha'2 hb2 ha1 hb1
  have h1 := radical_axis_identity (q₀ := q₀) ha1 hb1
  have h2 := radical_axis_identity (q₀ := q₀) ha'2 hb2
  have hcs : ((a' 0 - a 0) * (q₁ 0 - q₀ 0) + (a' 1 - a 1) * (q₁ 1 - q₀ 1)) ^ 2 ≤
      (dist a a' * dist q₁ q₀) ^ 2 := by
    rw [mul_pow, dist_sq_eq_coords a a', dist_sq_eq_coords q₁ q₀]
    linarith [sq_nonneg ((a' 0 - a 0) * (q₁ 1 - q₀ 1) - (a' 1 - a 1) * (q₁ 0 - q₀ 0))]
  have hnonneg : 0 ≤ dist a a' * dist q₁ q₀ := by positivity
  have hinner : (a' 0 - a 0) * (q₁ 0 - q₀ 0) + (a' 1 - a 1) * (q₁ 1 - q₀ 1) ≤
      dist a a' * dist q₁ q₀ := by
    by_contra! hgt
    have : (dist a a' * dist q₁ q₀) ^ 2 <
        ((a' 0 - a 0) * (q₁ 0 - q₀ 0) + (a' 1 - a 1) * (q₁ 1 - q₀ 1)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_lt_mul_self hnonneg hgt
    linarith
  linarith

end Erdos104
