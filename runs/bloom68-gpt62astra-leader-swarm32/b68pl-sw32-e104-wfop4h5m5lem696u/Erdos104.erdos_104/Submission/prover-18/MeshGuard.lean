import FormalConjecturesUtil

/-!
# Mesh guards for a finite set of marked points

A translate of a finite arithmetic progression avoids a prescribed finite set
of intercepts. Using the same progression for the projections `y` and `y - x`
gives guards of slopes `0` and `1`, respectively.
-/

namespace Erdos104.MeshGuard

open Finset

/-- Choose equally spaced levels avoiding `S`. Every marked value in `[-R,R]`
is strictly between two levels whose gap is `h`. -/
theorem exists_guard_levels (h R : ℝ) (hh : 0 < h) (S : Finset ℝ) :
    ∃ T : Finset ℝ, T.card ≤ ⌈2 * R / h⌉₊ + 2 ∧ Disjoint T S ∧
      ∀ x ∈ S, |x| ≤ R → ∃ a ∈ T, ∃ b ∈ T, a < x ∧ x < b ∧ b - a = h := by
  classical
  let N := ⌈2 * R / h⌉₊ + 1
  let I := range (N + 1)
  -- A level `a + k*h` hits `s` exactly when `a = s - k*h`.
  let bad := (S ×ˢ I).image fun p => p.1 - (p.2 : ℝ) * h
  obtain ⟨a, ⟨ha₀, ha₁⟩, ha⟩ :=
    (Set.Ioo_infinite (show -R - h < -R by linarith)).exists_notMem_finset bad
  let level (k : ℕ) := a + (k : ℝ) * h
  let T := I.image level
  have hd : Disjoint T S := by
    refine disjoint_left.mpr ?_
    intro x hx hs
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    apply ha
    exact mem_image.mpr ⟨(level k, k), mem_product.mpr ⟨hs, hk⟩, by simp [level]⟩
  have hcard : T.card ≤ I.card := card_image_le
  refine ⟨T, by simpa [I, N, Nat.add_assoc] using hcard, hd, ?_⟩
  intro x hx hxR
  obtain ⟨hx₀, hx₁⟩ := abs_le.mp hxR
  have hlast : R < a + (N : ℝ) * h := by
    have hc := (div_le_iff₀ hh).mp (Nat.le_ceil (2 * R / h))
    dsimp only [N]
    push_cast
    linarith
  let j := ⌊(x - a) / h⌋₊
  have hz : 0 ≤ (x - a) / h := div_nonneg (by linarith) hh.le
  have hj : j < N := (Nat.floor_lt hz).mpr ((div_lt_iff₀ hh).mpr (by linarith))
  have hmem {k : ℕ} (hk : k ≤ N) : level k ∈ T :=
    mem_image_of_mem level (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hlow : (j : ℝ) * h ≤ x - a := (le_div_iff₀ hh).mp (Nat.floor_le hz)
  have hupp : x - a < ((j + 1 : ℕ) : ℝ) * h :=
    (div_lt_iff₀ hh).mp (Nat.lt_succ_floor ((x - a) / h))
  refine ⟨level j, hmem hj.le, level (j + 1), hmem hj, ?_, ?_, ?_⟩
  · apply lt_of_le_of_ne
    · dsimp only [level]; linarith only [hlow]
    · exact fun e => disjoint_left.mp hd (e ▸ hmem hj.le) hx
  · dsimp only [level]; linarith only [hupp]
  · simp only [level, Nat.cast_add, Nat.cast_one]; ring

/-- Properties of a guard mesh, with each line represented by its slope and intercept.
The strict above-line tests determine the side because no mark lies on a guard. -/
structure IsGuardMesh (η : ℝ) (Q G : Finset (ℝ × ℝ)) : Prop where
  slopes : ∀ ℓ ∈ G, ℓ.1 = 0 ∨ ℓ.1 = 1
  avoids : ∀ ℓ ∈ G, ∀ q ∈ Q, q.2 ≠ ℓ.1 * q.1 + ℓ.2
  between : ∀ q ∈ Q, ∀ m : ℝ, m = 0 ∨ m = 1 →
    ∃ a b : ℝ, (m, a) ∈ G ∧ (m, b) ∈ G ∧ m * q.1 + a < q.2 ∧ q.2 < m * q.1 + b
  diameter : ∀ q ∈ Q, ∀ r ∈ Q,
    (∀ ℓ ∈ G, (ℓ.1 * q.1 + ℓ.2 < q.2 ↔ ℓ.1 * r.1 + ℓ.2 < r.2)) →
    |q.1 - r.1| + |q.2 - r.2| ≤ η

/-- A cardinality bound independent of both the number and positions of the marks. -/
noncomputable def guardBound (η L : ℝ) : ℕ := 2 * (⌈12 * |L| / η⌉₊ + 2)

/-- Construct a mesh with the explicit bound `guardBound η L`. -/
theorem exists_mesh_guards_with_bound (η L : ℝ) (hη : 0 < η) (Q : Finset (ℝ × ℝ))
    (hQ : ∀ q ∈ Q, |q.1| ≤ L ∧ |q.2| ≤ L) :
    ∃ G : Finset (ℝ × ℝ), G.card ≤ guardBound η L ∧ IsGuardMesh η Q G := by
  classical
  let slopes : Finset ℝ := {0, 1}
  let v (m : ℝ) (q : ℝ × ℝ) := q.2 - m * q.1
  let S := (slopes ×ˢ Q).image fun p => v p.1 p.2
  have mem_slopes (m : ℝ) : m ∈ slopes ↔ m = 0 ∨ m = 1 := by simp [slopes]
  have hv {q : ℝ × ℝ} (hq : q ∈ Q) {m : ℝ} (hm : m ∈ slopes) : v m q ∈ S :=
    mem_image.mpr ⟨(m, q), mem_product.mpr ⟨hm, hq⟩, rfl⟩
  have hvR {q : ℝ × ℝ} (hq : q ∈ Q) {m : ℝ} (hm : m ∈ slopes) : |v m q| ≤ 2 * |L| := by
    obtain ⟨hx, hy⟩ := hQ q hq
    rcases (mem_slopes m).mp hm with rfl | rfl
    · simp only [v, zero_mul, sub_zero]
      linarith [le_abs_self L, abs_nonneg L]
    · simp only [v, one_mul]
      exact (abs_sub _ _).trans (by linarith [le_abs_self L])
  obtain ⟨T, hcard, hd, hbox⟩ := exists_guard_levels (η / 3) (2 * |L|) (by positivity) S
  have hscale : 2 * (2 * |L|) / (η / 3) = 12 * |L| / η := by rw [div_div_eq_mul_div]; ring
  rw [hscale] at hcard
  refine ⟨slopes ×ˢ T, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [card_product, show slopes.card = 2 from card_pair zero_ne_one]
    exact Nat.mul_le_mul_left 2 hcard
  · intro ℓ hℓ
    exact (mem_slopes _).mp (mem_product.mp hℓ).1
  · intro ℓ hℓ q hq he
    obtain ⟨hm, ht⟩ := mem_product.mp hℓ
    have he' : v ℓ.1 q = ℓ.2 := by dsimp only [v]; linarith only [he]
    exact disjoint_left.mp hd ht (he' ▸ hv hq hm)
  · intro q hq m hm'
    have hm := (mem_slopes m).mpr hm'
    obtain ⟨a, ha, b, hb, hqa, hqb, _⟩ := hbox _ (hv hq hm) (hvR hq hm)
    exact ⟨a, b, mem_product.mpr ⟨hm, ha⟩, mem_product.mpr ⟨hm, hb⟩,
      lt_sub_iff_add_lt'.mp hqa, sub_lt_iff_lt_add'.mp hqb⟩
  · intro q hq r _ hside
    -- Each of the two projected coordinates stays in the same mesh interval.
    have hclose (m : ℝ) (hm : m ∈ slopes) : |v m q - v m r| ≤ η / 3 := by
      obtain ⟨a, ha, b, hb, hqa, hqb, hw⟩ := hbox _ (hv hq hm) (hvR hq hm)
      have above (c : ℝ) (hc : c ∈ T) : c < v m q ↔ c < v m r := by
        simpa only [v, lt_sub_iff_add_lt'] using hside (m, c) (mem_product.mpr ⟨hm, hc⟩)
      have hra := (above a ha).mp hqa
      have hrb : v m r ≤ b := le_of_not_gt fun h => lt_asymm hqb ((above b hb).mpr h)
      exact abs_le.mpr ⟨by linarith only [hqa, hrb, hw], by linarith only [hqb, hra, hw]⟩
    have hy := hclose 0 (by simp [slopes])
    have hz := hclose 1 (by simp [slopes])
    simp only [v, zero_mul, sub_zero] at hy
    simp only [v, one_mul] at hz
    have hx : |q.1 - r.1| ≤ |q.2 - r.2| + |(q.2 - q.1) - (r.2 - r.1)| := by
      calc
        |q.1 - r.1| = |(q.2 - r.2) - ((q.2 - q.1) - (r.2 - r.1))| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith only [hx, hy, hz]

/-- Uniform version for use before the marked set `Q` is specified. -/
theorem exists_mesh_guards (η L : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ Q : Finset (ℝ × ℝ), (∀ q ∈ Q, |q.1| ≤ L ∧ |q.2| ≤ L) →
      ∃ G : Finset (ℝ × ℝ), G.card ≤ B ∧
        (∀ ℓ ∈ G, ℓ.1 = 0 ∨ ℓ.1 = 1) ∧
        (∀ ℓ ∈ G, ∀ q ∈ Q, q.2 ≠ ℓ.1 * q.1 + ℓ.2) ∧
        (∀ q ∈ Q, ∀ m : ℝ, m = 0 ∨ m = 1 →
          ∃ a b : ℝ, (m, a) ∈ G ∧ (m, b) ∈ G ∧ m * q.1 + a < q.2 ∧ q.2 < m * q.1 + b) ∧
        (∀ q ∈ Q, ∀ r ∈ Q,
          (∀ ℓ ∈ G, (ℓ.1 * q.1 + ℓ.2 < q.2 ↔ ℓ.1 * r.1 + ℓ.2 < r.2)) →
          |q.1 - r.1| + |q.2 - r.2| ≤ η) := by
  refine ⟨guardBound η L, fun Q hQ => ?_⟩
  obtain ⟨G, hc, hG⟩ := exists_mesh_guards_with_bound η L hη Q hQ
  exact ⟨G, hc, hG.slopes, hG.avoids, hG.between, hG.diameter⟩

end Erdos104.MeshGuard
