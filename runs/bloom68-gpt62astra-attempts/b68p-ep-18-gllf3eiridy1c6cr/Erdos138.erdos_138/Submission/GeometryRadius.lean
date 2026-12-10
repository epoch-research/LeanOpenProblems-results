import Submission.Interfaces

/-! # A quadratic radius on all fibers of a word with proportional digit displacements -/

namespace VDW.DigitGeometry

open Finset

/-- Natural sum-of-squares radius. -/
def energy {d : ℕ} (x : Fin d → ℕ) : ℕ := ∑ i, (x i)^2

/-- Uniform coefficient budget, including translation back to absolute time. -/
def height (d b k : ℕ) : ℕ := d * (2*k*b)^2

private lemma sum_bound {d M : ℕ} {f : Fin d → ℕ} (h : ∀ i, f i ≤ M) : ∑ i, f i ≤ d*M := calc
  _ ≤ ∑ _i : Fin d, M := sum_le_sum fun i _ ↦ h i
  _ = _ := by simp

private lemma twice_le_span {k b : ℕ} (hk : 0 < k) : 2*b ≤ 2*k*b :=
  Nat.mul_le_mul_right b (by omega)

lemma energy_le {d b k : ℕ} {x : Fin d → ℕ} (hk : 0 < k) (hx : ∀ i, x i ≤ b) :
    energy x ≤ height d b k := by
  apply sum_bound
  intro i
  exact Nat.pow_le_pow_left ((hx i).trans ((show b ≤ 2*b by omega).trans (twice_le_span hk))) 2

private lemma time_sq_le {d b k : ℕ} (hd : 0 < d) (hb : 0 < b) : k^2 ≤ height d b k := by
  have hk : k ≤ 2*k*b := calc
    k ≤ 2*k := by omega
    _ = 2*k*1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hb
  calc
    k^2 ≤ (2*k*b)^2 := Nat.pow_le_pow_left hk _
    _ = 1*(2*k*b)^2 := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hd

private lemma intercept_le {g r a k b : ℕ} {u : ℤ} (hg : g ≤ k) (hr : r ≤ k) (ha : a ≤ b)
    (hu : u.natAbs ≤ b) : ((g : ℤ)*a - (r : ℤ)*u).natAbs ≤ 2*k*b := calc
  _ ≤ _ := Int.natAbs_sub_le ..
  _ ≤ k*b + k*b := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul hg ha) (Nat.mul_le_mul hr hu)
  _ = _ := by ring

private lemma linear_le {d k b : ℕ} {u e : Fin d → ℤ} (hk : 0 < k)
    (hu : ∀ i, (u i).natAbs ≤ b) (he : ∀ i, (e i).natAbs ≤ 2*k*b) :
    (∑ i, 2 * u i * e i).natAbs ≤ height d b k := by
  apply (Int.natAbs_sum_le ..).trans
  apply sum_bound
  intro i
  simp only [Int.natAbs_mul, sq]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left 2 (hu i)).trans (twice_le_span hk)) (he i)

private lemma constant_le {d k b : ℕ} {e : Fin d → ℤ} (he : ∀ i, (e i).natAbs ≤ 2*k*b) :
    (∑ i, (e i)^2).natAbs ≤ height d b k := by
  apply (Int.natAbs_sum_le ..).trans
  apply sum_bound
  intro i
  rw [Int.natAbs_pow]
  exact Nat.pow_le_pow_left (he i) 2

/-- Write the translated digit numerators as `t*u + e`, and expand their squares. -/
private lemma radius_formula {d : ℕ} (u e : Fin d → ℤ) (x : Fin d → ℕ) (g t : ℤ)
    (hx : ∀ i, g * (x i : ℤ) = t * u i + e i) :
    g^2 * (energy x : ℤ) = (energy (fun i ↦ (u i).natAbs) : ℤ) * t^2 +
      (∑ i, 2 * u i * e i) * t + ∑ i, (e i)^2 := by
  simp only [energy, Nat.cast_sum, Nat.cast_pow, Int.natAbs_pow_two]
  calc
    _ = ∑ i, (g * (x i : ℤ))^2 := by simp only [mul_pow, mul_sum]
    _ = ∑ i, ((u i)^2 * t^2 + (2 * u i * e i)*t + (e i)^2) := by
      apply sum_congr rfl
      intro i _
      rw [hx i]
      ring
    _ = _ := by simp only [sum_add_distrib, ← sum_mul]

/-- Distinct digit vectors give a positive common leading coefficient whenever
there is a collision. Singletons and empty fibers require no interpolation. -/
lemma finite_shape {V Z : Type} {k d b bound : ℕ} (hk : 0 < k) (hd : 0 < d) (hb : 0 < b)
    (hB : height d b k ≤ bound) (w : V → Fin k → Z) (x : V → Fin k → Fin d → ℕ)
    (hx : ∀ v j i, x v j i ≤ b) (hinj : ∀ v, Function.Injective (x v))
    (hlock : ∀ v {s t r j : Fin k}, s < t → r < j → w v t = w v s → w v j = w v r →
      ∀ i, ((t.val : ℤ) - s.val) * ((x v j i : ℤ) - x v r i) =
        ((j.val : ℤ) - r.val) * ((x v t i : ℤ) - x v s i)) :
    Shape bound w (fun v j ↦ energy (x v j)) := by
  classical
  intro v
  by_cases hcoll : ∃ s t : Fin k, s < t ∧ w v t = w v s
  · obtain ⟨s, t, hst, hw⟩ := hcoll
    let g := t.val - s.val
    have hg0 : 0 < g := Nat.sub_pos_of_lt hst
    have hg : g ≤ k := (Nat.sub_le ..).trans t.isLt.le
    have hgcast : (g : ℤ) = (t.val : ℤ) - s.val := Int.natCast_sub hst.le
    let u (i : Fin d) : ℤ := (x v t i : ℤ) - x v s i
    have hu (i : Fin d) : (u i).natAbs ≤ b := Int.natAbs_coe_sub_coe_le_of_le (hx ..) (hx ..)
    let A := energy (fun i ↦ (u i).natAbs)
    have hA : 0 < A := by
      have hne : ∃ i, u i ≠ 0 := by
        by_contra! h
        apply hst.ne
        apply hinj v
        funext i
        have hi := h i
        dsimp only [u] at hi
        omega
      obtain ⟨i, hi⟩ := hne
      have hp := Int.natAbs_pos.mpr hi
      exact (pow_pos hp 2).trans_le (single_le_sum (f := fun l ↦ (u l).natAbs^2)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
    refine ⟨g, A, hg0, hg, hA, (energy_le hk hu).trans hB, ?_⟩
    intro z
    by_cases hz : ∃ r, w v r = z
    · obtain ⟨r, hr⟩ := hz
      let e (i : Fin d) : ℤ := (g : ℤ) * x v r i - (r.val : ℤ) * u i
      have he (i : Fin d) : (e i).natAbs ≤ 2*k*b := intercept_le hg r.isLt.le (hx ..) (hu i)
      refine ⟨∑ i, 2*u i*e i, ∑ i, (e i)^2, (linear_le hk hu he).trans hB,
        (constant_le he).trans hB, ?_⟩
      intro j hj
      have hc (i : Fin d) : (g : ℤ) * ((x v j i : ℤ) - x v r i) =
          ((j.val : ℤ) - r.val) * u i := by
        rw [hgcast]
        rcases lt_trichotomy r j with h | rfl | h
        · exact hlock v hst h hw (hj.trans hr.symm) i
        · simp
        · have H := hlock v hst h hw (hr.trans hj.symm) i
          dsimp only [u]
          linear_combination -H
      apply radius_formula
      intro i
      dsimp only [e]
      linear_combination hc i
    · exact ⟨0, 0, by simp, by simp, fun j hj ↦ (hz ⟨j, hj⟩).elim⟩
  · have hw : Function.Injective (w v) := by
      intro j r h
      rcases lt_trichotomy j r with hj | hj | hj
      · exact (hcoll ⟨j, r, hj, h.symm⟩).elim
      · exact hj
      · exact (hcoll ⟨r, j, hj, h⟩).elim
    have hpos : 0 < height d b k := by unfold height; positivity
    refine ⟨1, 1, by decide, hk, by decide, hpos.trans_le hB, ?_⟩
    intro z
    by_cases hz : ∃ r, w v r = z
    · obtain ⟨r, hr⟩ := hz
      let c : ℤ := (energy (x v r) : ℤ) - ↑(r.val^2)
      refine ⟨0, c, by simp, ?_, ?_⟩
      · exact Int.natAbs_coe_sub_coe_le_of_le ((energy_le hk (hx v r)).trans hB)
          ((Nat.pow_le_pow_left r.isLt.le 2).trans ((time_sq_le hd hb).trans hB))
      · intro j hj
        obtain rfl := hw (hj.trans hr.symm)
        simp [c]
    · exact ⟨0, 0, by simp, by simp, fun j hj ↦ (hz ⟨j, hj⟩).elim⟩

end VDW.DigitGeometry
