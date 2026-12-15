import FormalConjecturesUtil

/-!
# Planar Geometry Bridge for Erdős Problem 107

Connects `NonTrilinear`, `ConvexIndep`, and `HasConvexNGon` in `ℝ²` to
strictly `x`-monotone cap/cup chains (`HasWeakNGon`).
-/

open EuclideanGeometry

namespace Erdos107

noncomputable def mkPt (x y : ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

lemma ext_pt {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext i
  fin_cases i
  · exact h0
  · exact h1

def turn (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

noncomputable def slope (a b : ℝ²) : ℝ :=
  (b 1 - a 1) / (b 0 - a 0)

lemma turn_lt_zero_iff_slope_gt {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    turn a b c < 0 ↔ slope b c < slope a b := by
  have h1 : 0 < b 0 - a 0 := by linarith
  have h2 : 0 < c 0 - b 0 := by linarith
  rw [slope, slope, div_lt_div_iff₀ h2 h1]
  dsimp [turn]
  constructor <;> intro h <;> nlinarith

lemma turn_pos_iff_slope_lt {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    0 < turn a b c ↔ slope a b < slope b c := by
  have h1 : 0 < b 0 - a 0 := by linarith
  have h2 : 0 < c 0 - b 0 := by linarith
  rw [slope, slope, div_lt_div_iff₀ h1 h2]
  dsimp [turn]
  constructor <;> intro h <;> nlinarith

lemma slope_mul_sub {a b : ℝ²} (hab : a 0 ≠ b 0) :
    slope a b * (b 0 - a 0) = b 1 - a 1 := by
  have h : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  dsimp [slope]
  field_simp [h]

noncomputable def shearEquiv (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt (p 0 + t * p 1) (p 1)
  map_add' p q := by
    apply ext_pt
    · simp; ring
    · simp
  map_smul' r p := by
    apply ext_pt
    · simp; ring
    · simp
  invFun p := mkPt (p 0 - t * p 1) (p 1)
  left_inv p := by
    apply ext_pt <;> simp
  right_inv p := by
    apply ext_pt <;> simp

@[simp] lemma shearEquiv_zero_coord (t : ℝ) (p : ℝ²) : shearEquiv t p 0 = p 0 + t * p 1 := rfl
@[simp] lemma shearEquiv_one_coord (t : ℝ) (p : ℝ²) : shearEquiv t p 1 = p 1 := rfl

lemma turn_shearEquiv (t : ℝ) (a b c : ℝ²) :
    turn (shearEquiv t a) (shearEquiv t b) (shearEquiv t c) = turn a b c := by
  simp only [turn, shearEquiv_zero_coord, shearEquiv_one_coord]
  ring

lemma collinear_triple_iff_turn_eq_zero (a b c : ℝ²) :
    Collinear ℝ ({a, b, c} : Set ℝ²) ↔ turn a b c = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, h⟩
    obtain ⟨ra, ha⟩ := h a (by simp)
    obtain ⟨rb, hb⟩ := h b (by simp)
    obtain ⟨rc, hc⟩ := h c (by simp)
    have ha0 : a 0 = ra * v 0 + p₀ 0 := by rw [ha]; simp [vadd_eq_add]
    have ha1 : a 1 = ra * v 1 + p₀ 1 := by rw [ha]; simp [vadd_eq_add]
    have hb0 : b 0 = rb * v 0 + p₀ 0 := by rw [hb]; simp [vadd_eq_add]
    have hb1 : b 1 = rb * v 1 + p₀ 1 := by rw [hb]; simp [vadd_eq_add]
    have hc0 : c 0 = rc * v 0 + p₀ 0 := by rw [hc]; simp [vadd_eq_add]
    have hc1 : c 1 = rc * v 1 + p₀ 1 := by rw [hc]; simp [vadd_eq_add]
    simp only [turn, ha0, ha1, hb0, hb1, hc0, hc1]
    ring
  · intro ht
    by_cases hab : a = b
    · refine ⟨a, c - a, ?_⟩
      intro p hp
      rcases hp with rfl | hp
      · exact ⟨0, by apply ext_pt <;> simp [vadd_eq_add]⟩
      rcases hp with rfl | hp
      · exact ⟨0, by subst hab; apply ext_pt <;> simp [vadd_eq_add]⟩
      · simp only [Set.mem_singleton_iff] at hp
        rw [hp]
        exact ⟨1, by apply ext_pt <;> simp [vadd_eq_add]⟩
    · refine ⟨a, b - a, ?_⟩
      intro p hp
      rcases hp with rfl | hp
      · exact ⟨0, by apply ext_pt <;> simp [vadd_eq_add]⟩
      rcases hp with rfl | hp
      · exact ⟨1, by apply ext_pt <;> simp [vadd_eq_add]⟩
      simp only [Set.mem_singleton_iff] at hp
      rw [hp]
      by_cases hx : b 0 = a 0
      · have hy : b 1 ≠ a 1 := fun hy => hab (ext_pt hx.symm hy.symm)
        have hc0 : c 0 = a 0 := by
          have h1 : (b 1 - a 1) * (c 0 - a 0) = 0 := by
            simp only [turn, hx, sub_self, zero_mul, zero_sub, neg_eq_zero] at ht
            exact ht
          rcases mul_eq_zero.mp h1 with h2 | h2
          · exact absurd (sub_eq_zero.mp h2) hy
          · exact sub_eq_zero.mp h2
        refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
        have hy' : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hy
        apply ext_pt
        · simp [vadd_eq_add, hx, hc0]
        · simp [vadd_eq_add]
          field_simp [hy']
          ring
      · have hx' : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hx
        refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
        apply ext_pt
        · simp [vadd_eq_add]
          field_simp [hx']
          ring
        · simp [vadd_eq_add]
          have hmul : (c 1 - a 1) * (b 0 - a 0) = (c 0 - a 0) * (b 1 - a 1) := by
            dsimp [turn] at ht
            linarith
          field_simp [hx']
          linarith

lemma not_mem_convexHull_of_linear_lt {T : Set ℝ²} {a : ℝ²} (α β : ℝ)
    (h : ∀ q ∈ T, α * q 0 + β * q 1 < α * a 0 + β * a 1) :
    a ∉ convexHull ℝ T := by
  let U : Set ℝ² := { p | α * p 0 + β * p 1 < α * a 0 + β * a 1 }
  have hConv : Convex ℝ U := by
    intro x hx y hy u v hu hv huv
    change α * (u • x + v • y) 0 + β * (u • x + v • y) 1 < α * a 0 + β * a 1
    change α * x 0 + β * x 1 < α * a 0 + β * a 1 at hx
    change α * y 0 + β * y 1 < α * a 0 + β * a 1 at hy
    have h0 : (u • x + v • y) 0 = u * x 0 + v * y 0 := by simp
    have h1 : (u • x + v • y) 1 = u * x 1 + v * y 1 := by simp
    rw [h0, h1]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith
    · have h1' : u * (α * x 0 + β * x 1) < u * (α * a 0 + β * a 1) :=
        mul_lt_mul_of_pos_left hx hu'
      have h2' : v * (α * y 0 + β * y 1) ≤ v * (α * a 0 + β * a 1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hy) hv
      have h3 : (u + v) * (α * a 0 + β * a 1) = 1 * (α * a 0 + β * a 1) := by rw [huv]
      linarith
  have hSub : T ⊆ U := fun q hq => h q hq
  intro ha
  have haU : a ∈ U := convexHull_min hSub hConv ha
  change α * a 0 + β * a 1 < α * a 0 + β * a 1 at haU
  linarith

lemma exists_vertical_interp {U : Set ℝ²} {a c : ℝ²} (ha : a ∈ U) (hc : c ∈ U)
    (b : ℝ²) (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    ∃ m ∈ convexHull ℝ U, m 0 = b 0 ∧ (c 0 - a 0) * (m 1 - b 1) = turn a b c := by
  have hca : c 0 - a 0 ≠ 0 := by linarith
  let t : ℝ := (b 0 - a 0) / (c 0 - a 0)
  have ht0 : 0 ≤ t := by apply div_nonneg <;> linarith
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  let m : ℝ² := (1 - t) • a + t • c
  refine ⟨m, ?_, ?_, ?_⟩
  · exact (convex_convexHull ℝ U) (subset_convexHull ℝ U ha) (subset_convexHull ℝ U hc)
      ht1 ht0 (by ring)
  · change (1 - t) * a 0 + t * c 0 = b 0
    simp only [t]
    field_simp [hca]
    ring
  · change (c 0 - a 0) * (((1 - t) * a 1 + t * c 1) - b 1) = turn a b c
    simp only [t, turn]
    field_simp [hca]
    ring

lemma mem_convexHull_of_vertical_sandwich {U : Set ℝ²} {b m₁ m₂ : ℝ²}
    (hm₁ : m₁ ∈ convexHull ℝ U) (hm₂ : m₂ ∈ convexHull ℝ U)
    (hx₁ : m₁ 0 = b 0) (hx₂ : m₂ 0 = b 0)
    (hy₁ : m₁ 1 ≤ b 1) (hy₂ : b 1 ≤ m₂ 1) :
    b ∈ convexHull ℝ U := by
  by_cases h : m₂ 1 = m₁ 1
  · have hb : b = m₁ := ext_pt hx₁.symm (by linarith)
    rwa [hb]
  · have hpos : 0 < m₂ 1 - m₁ 1 := by
      have hle : m₁ 1 ≤ m₂ 1 := le_trans hy₁ hy₂
      exact lt_of_le_of_ne (sub_nonneg.mpr hle) (sub_ne_zero.mpr h).symm
    let s : ℝ := (b 1 - m₁ 1) / (m₂ 1 - m₁ 1)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hpos)
    have hs1 : 0 ≤ 1 - s := by
      have : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
      linarith
    have hb : (1 - s) • m₁ + s • m₂ = b := by
      apply ext_pt
      · change (1 - s) * m₁ 0 + s * m₂ 0 = b 0
        rw [hx₁, hx₂]; ring
      · change (1 - s) * m₁ 1 + s * m₂ 1 = b 1
        simp only [s]
        field_simp [ne_of_gt hpos]
        ring
    rw [← hb]
    exact (convex_convexHull ℝ U) hm₁ hm₂ hs1 hs0 (by ring)

lemma exists_shear_x_injective (pts : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q → shearEquiv t p 0 ≠ shearEquiv t q 0 := by
  classical
  let bad : Finset ℝ := (pts ×ˢ pts).biUnion fun pq =>
    if pq.1 1 = pq.2 1 then ∅ else {-(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)}
  let t : ℝ := if h : bad.Nonempty then bad.max' h + 1 else 0
  refine ⟨t, ?_⟩
  intro p hp q hq hpq heq
  simp only [shearEquiv_zero_coord] at heq
  by_cases hy : p 1 = q 1
  · have hx : p 0 = q 0 := by rw [hy] at heq; linarith
    exact hpq (ext_pt hx hy)
  · have hmem : t ∈ bad := by
      simp only [bad, Finset.mem_biUnion, Finset.mem_product]
      refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
      simp only [hy, ↓reduceIte, Finset.mem_singleton]
      have hy' : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      apply eq_div_of_mul_eq hy'
      linarith
    have hne : bad.Nonempty := ⟨t, hmem⟩
    have hle : t ≤ bad.max' hne := Finset.le_max' bad t hmem
    have ht_eq : t = bad.max' hne + 1 := dif_pos hne
    linarith

lemma nonTrilinear_image_equiv (e : ℝ² ≃ₗ[ℝ] ℝ²) {S : Set ℝ²} (h : NonTrilinear S) :
    NonTrilinear (e '' S) := by
  intro x hx y hy z hz hxy hyz hxz hcol
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  rcases hz with ⟨z', hz', rfl⟩
  have hxy' : x' ≠ y' := fun heq => hxy (congrArg e heq)
  have hyz' : y' ≠ z' := fun heq => hyz (congrArg e heq)
  have hxz' : x' ≠ z' := fun heq => hxz (congrArg e heq)
  apply h hx' hy' hz' hxy' hyz' hxz'
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  rcases hcol with ⟨p₀, v, hp⟩
  refine ⟨e.symm p₀, e.symm v, ?_⟩
  intro q hq
  have heq : e q ∈ ({e x', e y', e z'} : Set ℝ²) := by
    rcases hq with rfl | rfl | hq
    · simp
    · simp
    · simp only [Set.mem_singleton_iff] at hq; subst hq; simp
  obtain ⟨r, hr⟩ := hp (e q) heq
  refine ⟨r, ?_⟩
  have := congrArg e.symm hr
  simpa [vadd_eq_add] using this

lemma convexIndep_image_equiv (e : ℝ² ≃ₗ[ℝ] ℝ²) {S : Set ℝ²} (h : ConvexIndep S) :
    ConvexIndep (e '' S) := by
  intro a ha hmem
  rcases ha with ⟨a', ha', rfl⟩
  apply h a' ha'
  have hsub : (e '' S) \ {e a'} = e '' (S \ {a'}) := by
    ext y; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, ⟨hx, fun h1 => hne (by rw [Set.mem_singleton_iff] at h1 ⊢; rw [h1])⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h1 => hne (e.injective (by simpa using h1))⟩
  rw [hsub] at hmem
  let f : ℝ² →ᵃ[ℝ] ℝ² := e.symm.toLinearMap.toAffineMap
  have hf : f (e a') ∈ f '' convexHull ℝ (e '' (S \ {a'})) := ⟨e a', hmem, rfl⟩
  rw [AffineMap.image_convexHull] at hf
  have himg : f '' (e '' (S \ {a'})) = S \ {a'} := by
    ext x; simp [f]
  rw [himg] at hf
  simpa [f] using hf

/-- Cap chain on an `x`-sorted array `P : Fin N → ℝ²`: strictly monotone indices with `turn < 0`. -/
def IsCapChain {N : ℕ} (P : Fin N → ℝ²) {p : ℕ} (f : Fin (p + 1) → Fin N) : Prop :=
  StrictMono f ∧ ∀ i : ℕ, (hi : i + 2 ≤ p) →
    turn (P (f ⟨i, by omega⟩)) (P (f ⟨i + 1, by omega⟩)) (P (f ⟨i + 2, by omega⟩)) < 0

/-- Cup chain on an `x`-sorted array `P : Fin N → ℝ²`: strictly monotone indices with `turn > 0`. -/
def IsCupChain {N : ℕ} (P : Fin N → ℝ²) {q : ℕ} (g : Fin (q + 1) → Fin N) : Prop :=
  StrictMono g ∧ ∀ i : ℕ, (hi : i + 2 ≤ q) →
    0 < turn (P (g ⟨i, by omega⟩)) (P (g ⟨i + 1, by omega⟩)) (P (g ⟨i + 2, by omega⟩))

/-- Weak `n`-gon on `P : Fin N → ℝ²`: a `(p+1)`-cap and `(q+1)`-cup sharing endpoints with `p + q = n`. -/
def HasWeakNGon {N : ℕ} (n : ℕ) (P : Fin N → ℝ²) : Prop :=
  ∃ (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (_ : p + q = n)
    (f : Fin (p + 1) → Fin N) (g : Fin (q + 1) → Fin N),
    f 0 = g 0 ∧ f ⟨p, by omega⟩ = g ⟨q, by omega⟩ ∧ IsCapChain P f ∧ IsCupChain P g

lemma capChain_slope_anti {N : ℕ} {P : Fin N → ℝ²} (hP : StrictMono fun i => P i 0)
    {p : ℕ} {f : Fin (p + 1) → Fin N} (hf : IsCapChain P f)
    {i j : ℕ} (hij : i < j) (hjp : j + 1 ≤ p) :
    slope (P (f ⟨j, by omega⟩)) (P (f ⟨j + 1, by omega⟩)) <
      slope (P (f ⟨i, by omega⟩)) (P (f ⟨i + 1, by omega⟩)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction k with
  | zero =>
    have hstep := hf.2 i (by omega)
    have hx1 : P (f ⟨i, by omega⟩) 0 < P (f ⟨i + 1, by omega⟩) 0 :=
      hP (hf.1 (Fin.mk_lt_mk.mpr (by omega)))
    have hx2 : P (f ⟨i + 1, by omega⟩) 0 < P (f ⟨i + 2, by omega⟩) 0 :=
      hP (hf.1 (Fin.mk_lt_mk.mpr (by omega)))
    exact (turn_lt_zero_iff_slope_gt hx1 hx2).mp hstep
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have hstep := hf.2 (i + k + 1) (by omega)
    have hx1 : P (f ⟨i + k + 1, by omega⟩) 0 < P (f ⟨i + k + 2, by omega⟩) 0 :=
      hP (hf.1 (Fin.mk_lt_mk.mpr (by omega)))
    have hx2 : P (f ⟨i + k + 2, by omega⟩) 0 < P (f ⟨i + k + 3, by omega⟩) 0 :=
      hP (hf.1 (Fin.mk_lt_mk.mpr (by omega)))
    have h2 := (turn_lt_zero_iff_slope_gt hx1 hx2).mp hstep
    have e2 : (⟨i + k + 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨i + k + 2, by omega⟩ := rfl
    have e3 : (⟨i + (k + 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨i + k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have e4 : (⟨i + (k + 1) + 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨i + k + 3, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [e2] at h1
    rw [e3, e4]
    exact lt_trans h2 h1

lemma cupChain_slope_mono {N : ℕ} {P : Fin N → ℝ²} (hP : StrictMono fun i => P i 0)
    {q : ℕ} {g : Fin (q + 1) → Fin N} (hg : IsCupChain P g)
    {i j : ℕ} (hij : i < j) (hjq : j + 1 ≤ q) :
    slope (P (g ⟨i, by omega⟩)) (P (g ⟨i + 1, by omega⟩)) <
      slope (P (g ⟨j, by omega⟩)) (P (g ⟨j + 1, by omega⟩)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction k with
  | zero =>
    have hstep := hg.2 i (by omega)
    have hx1 : P (g ⟨i, by omega⟩) 0 < P (g ⟨i + 1, by omega⟩) 0 :=
      hP (hg.1 (Fin.mk_lt_mk.mpr (by omega)))
    have hx2 : P (g ⟨i + 1, by omega⟩) 0 < P (g ⟨i + 2, by omega⟩) 0 :=
      hP (hg.1 (Fin.mk_lt_mk.mpr (by omega)))
    exact (turn_pos_iff_slope_lt hx1 hx2).mp hstep
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have hstep := hg.2 (i + k + 1) (by omega)
    have hx1 : P (g ⟨i + k + 1, by omega⟩) 0 < P (g ⟨i + k + 2, by omega⟩) 0 :=
      hP (hg.1 (Fin.mk_lt_mk.mpr (by omega)))
    have hx2 : P (g ⟨i + k + 2, by omega⟩) 0 < P (g ⟨i + k + 3, by omega⟩) 0 :=
      hP (hg.1 (Fin.mk_lt_mk.mpr (by omega)))
    have h2 := (turn_pos_iff_slope_lt hx1 hx2).mp hstep
    have e2 : (⟨i + k + 1 + 1, by omega⟩ : Fin (q + 1)) = ⟨i + k + 2, by omega⟩ := rfl
    have e3 : (⟨i + (k + 1) + 1, by omega⟩ : Fin (q + 1)) = ⟨i + k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have e4 : (⟨i + (k + 1) + 1 + 1, by omega⟩ : Fin (q + 1)) = ⟨i + k + 3, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [e2] at h1
    rw [e3, e4]
    exact lt_trans h1 h2

lemma capChain_linear_sep {N : ℕ} {P : Fin N → ℝ²} (hP : StrictMono fun i => P i 0)
    {p : ℕ} {f : Fin (p + 1) → Fin N} (hf : IsCapChain P f)
    {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    ∃ s : ℝ, ∀ j : Fin (p + 1), j.1 ≠ k →
      -s * P (f j) 0 + P (f j) 1 < -s * P (f ⟨k, by omega⟩) 0 + P (f ⟨k, by omega⟩) 1 := by
  let sL := slope (P (f ⟨k - 1, by omega⟩)) (P (f ⟨k, by omega⟩))
  let sR := slope (P (f ⟨k, by omega⟩)) (P (f ⟨k + 1, by omega⟩))
  have hsLR : sR < sL := by
    have h := capChain_slope_anti hP hf (by omega : k - 1 < k) (by omega)
    have ek : (⟨k - 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [ek] at h
    exact h
  let s := (sL + sR) / 2
  have hs_lt_L : s < sL := by dsimp [s]; linarith
  have hR_lt_s : sR < s := by dsimp [s]; linarith
  refine ⟨s, ?_⟩
  intro j hjk
  rcases lt_trichotomy j.1 k with hlt | heq | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have htele : ∀ d' : ℕ, (hd_lt : j.1 + d' < k) →
        -s * P (f j) 0 + P (f j) 1 ≤
          -s * P (f ⟨j.1 + d', by omega⟩) 0 + P (f ⟨j.1 + d', by omega⟩) 1 := by
      intro d' hd_lt
      induction d' with
      | zero =>
        have ej : (⟨j.1 + 0, by omega⟩ : Fin (p + 1)) = j := Fin.ext rfl
        rw [ej]
      | succ d' ih =>
        have hprev := ih (by omega)
        have hsl : sL ≤ slope (P (f ⟨j.1 + d', by omega⟩)) (P (f ⟨j.1 + d' + 1, by omega⟩)) := by
          by_cases he : j.1 + d' = k - 1
          · have h1 : (⟨j.1 + d', by omega⟩ : Fin (p + 1)) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨j.1 + d' + 1, by omega⟩ : Fin (p + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2]
          · have h := capChain_slope_anti hP hf (by omega : j.1 + d' < k - 1) (by omega)
            have ek : (⟨k - 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ek] at h
            exact le_of_lt h
        have hx : P (f ⟨j.1 + d', by omega⟩) 0 < P (f ⟨j.1 + d' + 1, by omega⟩) 0 :=
          hP (hf.1 (Fin.mk_lt_mk.mpr (by omega)))
        have hdy := slope_mul_sub (ne_of_lt hx)
        have hstep : s * (P (f ⟨j.1 + d' + 1, by omega⟩) 0 - P (f ⟨j.1 + d', by omega⟩) 0) <
            P (f ⟨j.1 + d' + 1, by omega⟩) 1 - P (f ⟨j.1 + d', by omega⟩) 1 := by
          nlinarith
        have efin : (⟨j.1 + (d' + 1), by omega⟩ : Fin (p + 1)) = ⟨j.1 + d' + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [efin]
        linarith
    have hpre := htele d (by omega)
    have hsl : (⟨j.1 + d, by omega⟩ : Fin (p + 1)) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hsl] at hpre
    have hx : P (f ⟨k - 1, by omega⟩) 0 < P (f ⟨k, by omega⟩) 0 :=
      hP (hf.1 (Fin.mk_lt_mk.mpr (by omega)))
    have hdy : sL * (P (f ⟨k, by omega⟩) 0 - P (f ⟨k - 1, by omega⟩) 0) =
        P (f ⟨k, by omega⟩) 1 - P (f ⟨k - 1, by omega⟩) 1 := slope_mul_sub (ne_of_lt hx)
    have hlast : s * (P (f ⟨k, by omega⟩) 0 - P (f ⟨k - 1, by omega⟩) 0) <
        P (f ⟨k, by omega⟩) 1 - P (f ⟨k - 1, by omega⟩) 1 := by nlinarith
    linarith
  · exact absurd heq hjk
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
    have htele : ∀ d' : ℕ, (hd_le : k + 1 + d' ≤ p) →
        -s * P (f ⟨k + 1 + d', by omega⟩) 0 + P (f ⟨k + 1 + d', by omega⟩) 1 <
          -s * P (f ⟨k, by omega⟩) 0 + P (f ⟨k, by omega⟩) 1 := by
      intro d' hd_le
      induction d' with
      | zero =>
        have e1 : (⟨k + 1 + 0, by omega⟩ : Fin (p + 1)) = ⟨k + 1, by omega⟩ := Fin.ext rfl
        rw [e1]
        have hx : P (f ⟨k, by omega⟩) 0 < P (f ⟨k + 1, by omega⟩) 0 :=
          hP (hf.1 (Fin.mk_lt_mk.mpr (by omega)))
        have hdy : sR * (P (f ⟨k + 1, by omega⟩) 0 - P (f ⟨k, by omega⟩) 0) =
            P (f ⟨k + 1, by omega⟩) 1 - P (f ⟨k, by omega⟩) 1 := slope_mul_sub (ne_of_lt hx)
        have hstep : P (f ⟨k + 1, by omega⟩) 1 - P (f ⟨k, by omega⟩) 1 <
            s * (P (f ⟨k + 1, by omega⟩) 0 - P (f ⟨k, by omega⟩) 0) := by nlinarith
        linarith
      | succ d' ih =>
        have hprev := ih (by omega)
        have hsl : slope (P (f ⟨k + 1 + d', by omega⟩)) (P (f ⟨k + 1 + d' + 1, by omega⟩)) < sR :=
          capChain_slope_anti hP hf (by omega : k < k + 1 + d') (by omega)
        have hx : P (f ⟨k + 1 + d', by omega⟩) 0 < P (f ⟨k + 1 + d' + 1, by omega⟩) 0 :=
          hP (hf.1 (Fin.mk_lt_mk.mpr (by omega)))
        have hdy := slope_mul_sub (ne_of_lt hx)
        have hstep : P (f ⟨k + 1 + d' + 1, by omega⟩) 1 - P (f ⟨k + 1 + d', by omega⟩) 1 <
            s * (P (f ⟨k + 1 + d' + 1, by omega⟩) 0 - P (f ⟨k + 1 + d', by omega⟩) 0) := by
          nlinarith
        have hfin : (⟨k + 1 + (d' + 1), by omega⟩ : Fin (p + 1)) = ⟨k + 1 + d' + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
        linarith
    have hfin : j = ⟨k + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin]
    exact htele d (by omega)

lemma cupChain_linear_sep {N : ℕ} {P : Fin N → ℝ²} (hP : StrictMono fun i => P i 0)
    {q : ℕ} {g : Fin (q + 1) → Fin N} (hg : IsCupChain P g)
    {k : ℕ} (hk0 : 0 < k) (hkq : k < q) :
    ∃ s : ℝ, ∀ j : Fin (q + 1), j.1 ≠ k →
      s * P (g j) 0 - P (g j) 1 < s * P (g ⟨k, by omega⟩) 0 - P (g ⟨k, by omega⟩) 1 := by
  let P' : Fin N → ℝ² := fun i => mkPt (P i 0) (-P i 1)
  have hP' : StrictMono fun i => P' i 0 := hP
  have hg' : IsCapChain P' g := by
    refine ⟨hg.1, fun i hi => ?_⟩
    have h := hg.2 i hi
    simp only [P', turn, mkPt_zero, mkPt_one] at h ⊢
    linarith
  obtain ⟨s, hs⟩ := capChain_linear_sep hP' hg' hk0 hkq
  refine ⟨-s, fun j hj => ?_⟩
  have h := hs j hj
  simp only [P', mkPt_zero, mkPt_one] at h
  linarith

lemma capChain_above_chord {N : ℕ} {P : Fin N → ℝ²} (hP : StrictMono fun i => P i 0)
    {p : ℕ} {f : Fin (p + 1) → Fin N} (hf : IsCapChain P f)
    {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    turn (P (f 0)) (P (f ⟨k, by omega⟩)) (P (f ⟨p, by omega⟩)) < 0 := by
  obtain ⟨s, hs⟩ := capChain_linear_sep hP hf hk0 hkp
  have h0 := hs 0 (by simp; omega)
  have hp := hs ⟨p, by omega⟩ (by simp; omega)
  let u := P (f 0)
  let b := P (f ⟨k, by omega⟩)
  let v := P (f ⟨p, by omega⟩)
  have hub : u 0 < b 0 := hP (hf.1 (Fin.mk_lt_mk.mpr hk0))
  have hbv : b 0 < v 0 := hP (hf.1 (Fin.mk_lt_mk.mpr hkp))
  let t : ℝ := (b 0 - u 0) / (v 0 - u 0)
  have hv_pos : 0 < v 0 - u 0 := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hv_pos
  have ht1 : 0 < 1 - t := by
    have : t < 1 := (div_lt_one hv_pos).mpr (by linarith)
    linarith
  have hturn : (v 0 - u 0) * (((1 - t) * u 1 + t * v 1) - b 1) = turn u b v := by
    simp only [t, turn]
    field_simp [ne_of_gt hv_pos]
    ring
  have hx_id : (1 - t) * u 0 + t * v 0 = b 0 := by
    simp only [t]
    field_simp [ne_of_gt hv_pos]
    ring
  have h1 : (1 - t) * (-s * u 0 + u 1) < (1 - t) * (-s * b 0 + b 1) :=
    mul_lt_mul_of_pos_left h0 ht1
  have h2 : t * (-s * v 0 + v 1) < t * (-s * b 0 + b 1) :=
    mul_lt_mul_of_pos_left hp ht0
  have hsum : -s * ((1 - t) * u 0 + t * v 0) + ((1 - t) * u 1 + t * v 1) < -s * b 0 + b 1 := by
    linarith
  rw [hx_id] at hsum
  have hm_lt : (1 - t) * u 1 + t * v 1 - b 1 < 0 := by linarith
  nlinarith

lemma cupChain_below_chord {N : ℕ} {P : Fin N → ℝ²} (hP : StrictMono fun i => P i 0)
    {q : ℕ} {g : Fin (q + 1) → Fin N} (hg : IsCupChain P g)
    {k : ℕ} (hk0 : 0 < k) (hkq : k < q) :
    0 < turn (P (g 0)) (P (g ⟨k, by omega⟩)) (P (g ⟨q, by omega⟩)) := by
  let P' : Fin N → ℝ² := fun i => mkPt (P i 0) (-P i 1)
  have hg' : IsCapChain P' g := by
    refine ⟨hg.1, fun i hi => ?_⟩
    have h := hg.2 i hi
    simp only [P', turn, mkPt_zero, mkPt_one] at h ⊢
    linarith
  have h := capChain_above_chord (P := P') hP hg' hk0 hkq
  simp only [P', turn, mkPt_zero, mkPt_one] at h ⊢
  linarith

/-- Any weak `n`-gon in an `x`-monotone point array yields `HasConvexNGon n`. -/
theorem hasConvexNGon_of_hasWeakNGon {N n : ℕ} {P : Fin N → ℝ²} {pts : Finset ℝ²}
    (hP : StrictMono fun i => P i 0) (hSub : ∀ i, P i ∈ pts)
    (hw : HasWeakNGon n P) : HasConvexNGon n pts := by
  classical
  rcases hw with ⟨p, q, hp, hq, hpq, f, g, hfg0, hfg1, hf, hg⟩
  let S_cap : Finset (Fin N) := Finset.univ.image f
  let S_cup : Finset (Fin N) := (Finset.univ.filter fun j : Fin (q + 1) => 0 < j.1 ∧ j.1 < q).image g
  have hdisj : Disjoint S_cap S_cup := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    simp only [S_cap, Finset.mem_image, Finset.mem_univ, true_and] at h1
    simp only [S_cup, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases h1 with ⟨i, rfl⟩
    rcases h2 with ⟨⟨j, hj_lt⟩, ⟨hj0, hjq⟩, heq⟩
    have hcup_t := cupChain_below_chord hP hg hj0 hjq
    have ej : (⟨(⟨j, hj_lt⟩ : Fin (q + 1)).1, by omega⟩ : Fin (q + 1)) = ⟨j, hj_lt⟩ := rfl
    rw [ej, ← hfg0, ← hfg1, heq] at hcup_t
    by_cases hi0 : i.1 = 0
    · have : i = 0 := Fin.ext hi0
      rw [this] at hcup_t; simp [turn] at hcup_t
    · by_cases hip : i.1 = p
      · have : i = ⟨p, by omega⟩ := Fin.ext hip
        rw [this] at hcup_t; dsimp [turn] at hcup_t; nlinarith
      · have hcap_t := capChain_above_chord hP hf (by omega : 0 < i.1) (by omega : i.1 < p)
        have : (⟨i.1, by omega⟩ : Fin (p + 1)) = i := Fin.ext rfl
        rw [this] at hcap_t
        linarith
  have hcard_cap : S_cap.card = p + 1 := by
    rw [Finset.card_image_of_injective _ hf.1.injective, Finset.card_fin]
  have hcard_cup : S_cup.card = q - 1 := by
    rw [Finset.card_image_of_injective _ hg.1.injective]
    have hfilt : (Finset.univ.filter fun j : Fin (q + 1) => 0 < j.1 ∧ j.1 < q) =
        (Finset.Ioo (0 : Fin (q + 1)) ⟨q, by omega⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
      rfl
    rw [hfilt, Fin.card_Ioo]
    simp
  let I : Finset (Fin N) := S_cap ∪ S_cup
  have hcard_I : I.card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_cap, hcard_cup]
    omega
  have hinjP : Function.Injective P := fun i j hij =>
    hP.injective (congrArg (fun x : ℝ² => x 0) hij)
  let S : Finset ℝ² := I.image P
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinjP, hcard_I]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hSub i
  · intro a ha
    have haF : a ∈ S := ha
    rcases Finset.mem_image.mp haF with ⟨idx, hidx, rfl⟩
    let u := P (f 0)
    let v := P (f ⟨p, by omega⟩)
    by_cases h_left : idx = f 0
    · subst h_left
      apply not_mem_convexHull_of_linear_lt (-1) 0
      intro w hw
      rcases hw with ⟨hwS, hwne⟩
      rcases Finset.mem_image.mp hwS with ⟨m, hmI, rfl⟩
      have hm_ne : m ≠ f 0 := fun h => hwne (by simp [h])
      have hmin : f 0 < m := by
        rcases Finset.mem_union.mp hmI with hm1 | hm2
        · rcases Finset.mem_image.mp hm1 with ⟨i, _, rfl⟩
          exact hf.1 (lt_of_le_of_ne (Fin.zero_le i) (fun h => hm_ne (by rw [h])))
        · rcases Finset.mem_image.mp hm2 with ⟨j, hj, rfl⟩
          rw [hfg0]
          have hj0 : (0 : Fin (q + 1)) < j := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hj.1
          exact hg.1 hj0
      have hx := hP hmin
      linarith
    by_cases h_right : idx = f ⟨p, by omega⟩
    · subst h_right
      apply not_mem_convexHull_of_linear_lt 1 0
      intro w hw
      rcases hw with ⟨hwS, hwne⟩
      rcases Finset.mem_image.mp hwS with ⟨m, hmI, rfl⟩
      have hm_ne : m ≠ f ⟨p, by omega⟩ := fun h => hwne (by simp [h])
      have hmax : m < f ⟨p, by omega⟩ := by
        rcases Finset.mem_union.mp hmI with hm1 | hm2
        · rcases Finset.mem_image.mp hm1 with ⟨i, _, rfl⟩
          exact hf.1 (lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ i.2))
            (fun h => hm_ne (by rw [h])))
        · rcases Finset.mem_image.mp hm2 with ⟨j, hj, rfl⟩
          rw [hfg1]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hg.1 (Fin.mk_lt_mk.mpr hj.2)
      have hx := hP hmax
      linarith
    rcases Finset.mem_union.mp hidx with hcap_mem | hcup_mem
    · rcases Finset.mem_image.mp hcap_mem with ⟨i, _, hi_eq⟩
      subst hi_eq
      have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h => h_left (by congr; ext; exact h)
      have hip : i.1 < p := lt_of_le_of_ne (by omega) fun h => h_right (by congr; ext; exact h)
      obtain ⟨s, hs⟩ := capChain_linear_sep hP hf hi0 hip
      have hi_fin : (⟨i.1, by omega⟩ : Fin (p + 1)) = i := Fin.ext rfl
      rw [hi_fin] at hs
      apply not_mem_convexHull_of_linear_lt (-s) 1
      intro w hw
      rcases hw with ⟨hwS, hwne⟩
      rcases Finset.mem_image.mp hwS with ⟨m, hmI, rfl⟩
      have hm_ne : m ≠ f i := fun h => hwne (by simp [h])
      rcases Finset.mem_union.mp hmI with hm1 | hm2
      · rcases Finset.mem_image.mp hm1 with ⟨j, _, rfl⟩
        have hji : j.1 ≠ i.1 := fun h => hm_ne (by congr; ext; exact h)
        simpa using hs j hji
      · rcases Finset.mem_image.mp hm2 with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hturn_cup := cupChain_below_chord hP hg hj.1 hj.2
        have hjeq : (⟨j.1, by omega⟩ : Fin (q + 1)) = j := Fin.ext rfl
        rw [hjeq, ← hfg0, ← hfg1] at hturn_cup
        have hu_lt : -s * u 0 + u 1 < -s * P (f i) 0 + P (f i) 1 := by
          simpa [u] using hs 0 (by simp; omega)
        have hv_lt : -s * v 0 + v 1 < -s * P (f i) 0 + P (f i) 1 := by
          simpa [v] using hs ⟨p, by omega⟩ (by simp; omega)
        have hx1 : u 0 < P (g j) 0 := by
          dsimp [u]; rw [hfg0]; exact hP (hg.1 hj.1)
        have hx2 : P (g j) 0 < v 0 := by
          dsimp [v]; rw [hfg1]; exact hP (hg.1 (Fin.mk_lt_mk.mpr hj.2))
        have hv_pos : 0 < v 0 - u 0 := by linarith
        let t : ℝ := (P (g j) 0 - u 0) / (v 0 - u 0)
        have ht0 : 0 < t := div_pos (by linarith) hv_pos
        have ht1 : 0 < 1 - t := by
          have : t < 1 := (div_lt_one hv_pos).mpr (by linarith)
          linarith
        have hturn_eq : (v 0 - u 0) * (((1 - t) * u 1 + t * v 1) - P (g j) 1) =
            turn u (P (g j)) v := by
          simp only [t, turn]; field_simp [ne_of_gt hv_pos]; ring
        have hx_id : (1 - t) * u 0 + t * v 0 = P (g j) 0 := by
          simp only [t]; field_simp [ne_of_gt hv_pos]; ring
        have hy_gt : P (g j) 1 < (1 - t) * u 1 + t * v 1 := by nlinarith
        have hc1 := mul_lt_mul_of_pos_left hu_lt ht1
        have hc2 := mul_lt_mul_of_pos_left hv_lt ht0
        have hcomb : -s * ((1 - t) * u 0 + t * v 0) + ((1 - t) * u 1 + t * v 1) <
            -s * P (f i) 0 + P (f i) 1 := by linarith
        rw [hx_id] at hcomb
        linarith
    · rcases Finset.mem_image.mp hcup_mem with ⟨i, hi, hi_eq⟩
      subst hi_eq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨s, hs⟩ := cupChain_linear_sep hP hg hi.1 hi.2
      have hi_fin : (⟨i.1, by omega⟩ : Fin (q + 1)) = i := Fin.ext rfl
      rw [hi_fin] at hs
      apply not_mem_convexHull_of_linear_lt s (-1)
      intro w hw
      rcases hw with ⟨hwS, hwne⟩
      rcases Finset.mem_image.mp hwS with ⟨m, hmI, rfl⟩
      have hm_ne : m ≠ g i := fun h => hwne (by simp [h])
      rcases Finset.mem_union.mp hmI with hm1 | hm2
      · rcases Finset.mem_image.mp hm1 with ⟨j, _, rfl⟩
        by_cases hj0 : j.1 = 0
        · have hj_eq : j = 0 := Fin.ext hj0
          rw [hj_eq, hfg0]
          have h0 := hs 0 (by simp; omega)
          linarith
        · by_cases hjp : j.1 = p
          · have hj_eq : j = ⟨p, by omega⟩ := Fin.ext hjp
            rw [hj_eq, hfg1]
            have hq' := hs ⟨q, by omega⟩ (by simp; omega)
            linarith
          · have hturn_cap := capChain_above_chord hP hf (by omega : 0 < j.1) (by omega : j.1 < p)
            have hjeq : (⟨j.1, by omega⟩ : Fin (p + 1)) = j := Fin.ext rfl
            rw [hjeq] at hturn_cap
            have hu_lt : s * u 0 - u 1 < s * P (g i) 0 - P (g i) 1 := by
              simpa [u, hfg0] using hs 0 (by simp; omega)
            have hv_lt : s * v 0 - v 1 < s * P (g i) 0 - P (g i) 1 := by
              simpa [v, hfg1] using hs ⟨q, by omega⟩ (by simp; omega)
            have hx1 : u 0 < P (f j) 0 :=
              hP (hf.1 (Fin.mk_lt_mk.mpr (by omega : 0 < j.1)))
            have hx2 : P (f j) 0 < v 0 :=
              hP (hf.1 (Fin.mk_lt_mk.mpr (by omega : j.1 < p)))
            have hv_pos : 0 < v 0 - u 0 := by linarith
            let t : ℝ := (P (f j) 0 - u 0) / (v 0 - u 0)
            have ht0 : 0 < t := div_pos (by linarith) hv_pos
            have ht1 : 0 < 1 - t := by
              have : t < 1 := (div_lt_one hv_pos).mpr (by linarith)
              linarith
            have hturn_eq : (v 0 - u 0) * (((1 - t) * u 1 + t * v 1) - P (f j) 1) =
                turn u (P (f j)) v := by
              simp only [t, turn]; field_simp [ne_of_gt hv_pos]; ring
            have hx_id : (1 - t) * u 0 + t * v 0 = P (f j) 0 := by
              simp only [t]; field_simp [ne_of_gt hv_pos]; ring
            have hy_lt : (1 - t) * u 1 + t * v 1 < P (f j) 1 := by nlinarith
            have hc1 := mul_lt_mul_of_pos_left hu_lt ht1
            have hc2 := mul_lt_mul_of_pos_left hv_lt ht0
            have hcomb : s * ((1 - t) * u 0 + t * v 0) - ((1 - t) * u 1 + t * v 1) <
                s * P (g i) 0 - P (g i) 1 := by linarith
            rw [hx_id] at hcomb
            linarith
      · rcases Finset.mem_image.mp hm2 with ⟨j, _, rfl⟩
        have hji : j.1 ≠ i.1 := fun h => hm_ne (by congr; ext; exact h)
        have h := hs j hji
        linarith

end Erdos107
