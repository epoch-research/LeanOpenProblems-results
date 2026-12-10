import Submission.TreeDefs

/-!
# Detector fibers and their endpoints

A detector profile and the number of selected nodes determine a configuration.
The recursively specified minima and maxima are attained in every profile fiber.
On each fiber the auxiliary sum and the spine sum are affine in the node count.
-/

namespace TreeDSS

/-- The detector profile, together with cardinality, determines the configuration. -/
theorem profile_count_injective {k : ℕ} {x y : Config k}
    (hp : profile k x = profile k y) (hc : count k x = count k y) : x = y := by
  induction k with
  | zero =>
      cases x <;> cases y <;> simp_all [count] <;> rfl
  | succ k ih =>
      rcases x with ⟨xl, xb, xr⟩
      rcases y with ⟨yl, yb, yr⟩
      simp only [profile, Profile, Prod.mk.injEq] at hp
      rcases hp with ⟨hd, hl, hr⟩
      change count k xl + bit xb + count k xr =
        count k yl + bit yb + count k yr at hc
      have hb : xb = yb := by
        cases xb <;> cases yb <;> simp_all only [bit_false, bit_true] <;> omega
      subst yb
      have hcl : count k xl = count k yl := by omega
      have hcr : count k xr = count k yr := by omega
      have hxl : xl = yl := ih hl hcl
      have hxr : xr = yr := ih hr hcr
      subst yl
      subst yr
      rfl

/-- A recursively minimal configuration has least count in its profile fiber. -/
theorem min_count_le {k : ℕ} {x y : Config k}
    (hx : IsMin k x) (hp : profile k x = profile k y) : count k x ≤ count k y := by
  induction k with
  | zero =>
      cases x <;> cases y <;> simp_all [IsMin, count]
  | succ k ih =>
      rcases x with ⟨xl, xb, xr⟩
      rcases y with ⟨yl, yb, yr⟩
      simp only [profile, Profile, Prod.mk.injEq] at hp
      rcases hp with ⟨hd, hl, hr⟩
      change xb = false ∧ (IsMin k xl ∨ IsMin k xr) at hx
      rcases hx with ⟨rfl, hmin⟩
      change count k xl + bit false + count k xr ≤
        count k yl + bit yb + count k yr
      simp only [bit_false]
      rcases hmin with hmin | hmin
      · have hcl := ih hmin hl
        omega
      · have hcr := ih hmin hr
        omega

/-- On a detector fiber, the auxiliary sum has slope `p k` in the count. -/
theorem auxSum_profile {k : ℕ} {x y : Config k}
    (hp : profile k x = profile k y) :
    auxSum k x - auxSum k y = (p k : ℤ) * ((count k x : ℤ) - count k y) := by
  induction k with
  | zero => simp [auxSum, count]
  | succ k ih =>
      rcases x with ⟨xl, xb, xr⟩
      rcases y with ⟨yl, yb, yr⟩
      simp only [profile, Profile, Prod.mk.injEq] at hp
      rcases hp with ⟨hd, hl, hr⟩
      have hal := ih hl
      have har := ih hr
      simp only [auxSum, count, p_succ, N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination
        2 * (q k : ℤ) * hal +
        2 * ((p k : ℤ) + (q k : ℤ)) * har - (p k : ℤ) ^ 2 * hd

/-- On a detector fiber, the weighted left-spine sum has slope one. -/
theorem spineSum_profile {k : ℕ} {x y : Config k}
    (hp : profile k x = profile k y) :
    spineSum k x - spineSum k y = (count k x : ℤ) - count k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases x with ⟨xl, xb, xr⟩
      rcases y with ⟨yl, yb, yr⟩
      simp only [profile, Profile, Prod.mk.injEq] at hp
      rcases hp with ⟨hd, hl, _⟩
      have hsl := ih hl
      simp only [spineSum, count, Nat.cast_add]
      linear_combination 2 * hsl + hd

namespace Detector

/-- Every nonmaximal configuration has a successor of count one larger in its fiber. -/
theorem up_exists {k : ℕ} (x : Config k) (hx : ¬ IsMax k x) :
    ∃ y : Config k, profile k y = profile k x ∧ count k y = count k x + 1 := by
  induction k with
  | zero =>
      cases x with
      | false => exact ⟨true, rfl, rfl⟩
      | true => exact (hx rfl).elim
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      cases b with
      | false =>
          refine ⟨(l, true, r), rfl, ?_⟩
          simp only [count, bit_true, bit_false]
          omega
      | true =>
          have hl : ¬ IsMax k l := fun h => hx ⟨rfl, Or.inl h⟩
          have hr : ¬ IsMax k r := fun h => hx ⟨rfl, Or.inr h⟩
          obtain ⟨l', hlp, hlc⟩ := ih l hl
          obtain ⟨r', hrp, hrc⟩ := ih r hr
          refine ⟨(l', false, r'), ?_, ?_⟩
          · simp only [profile, Profile, Prod.mk.injEq]
            exact ⟨by omega, hlp, hrp⟩
          · simp only [count, bit_true, bit_false]
            omega

/-- Every nonminimal configuration has a predecessor of count one smaller in its fiber. -/
theorem down_exists {k : ℕ} (x : Config k) (hx : ¬ IsMin k x) :
    ∃ y : Config k, profile k y = profile k x ∧ count k y + 1 = count k x := by
  induction k with
  | zero =>
      cases x with
      | false => exact (hx rfl).elim
      | true => exact ⟨false, rfl, rfl⟩
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      cases b with
      | false =>
          have hl : ¬ IsMin k l := fun h => hx ⟨rfl, Or.inl h⟩
          have hr : ¬ IsMin k r := fun h => hx ⟨rfl, Or.inr h⟩
          obtain ⟨l', hlp, hlc⟩ := ih l hl
          obtain ⟨r', hrp, hrc⟩ := ih r hr
          refine ⟨(l', true, r'), ?_, ?_⟩
          · simp only [profile, Profile, Prod.mk.injEq]
            exact ⟨by omega, hlp, hrp⟩
          · simp only [count, bit_true, bit_false]
            omega
      | true =>
          refine ⟨(l, false, r), rfl, ?_⟩
          simp only [count, bit_true, bit_false]
          omega

end Detector

/-- Every profile fiber contains a recursively minimal configuration. -/
theorem exists_min_profile (k : ℕ) (x : Config k) :
    ∃ y, IsMin k y ∧ profile k y = profile k x := by
  classical
  let s : Finset (Config k) := Finset.univ.filter (fun y => profile k y = profile k x)
  have hs : x ∈ s := by simp [s]
  obtain ⟨y, hy, hleast⟩ := Finset.exists_min_image s (count k) ⟨x, hs⟩
  have hyp : profile k y = profile k x := (Finset.mem_filter.mp hy).2
  refine ⟨y, ?_, hyp⟩
  by_contra hnot
  obtain ⟨z, hzp, hzc⟩ := Detector.down_exists y hnot
  have hz : z ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hzp.trans hyp
  have hle := hleast z hz
  omega

/-- Every profile fiber contains a recursively maximal configuration. -/
theorem exists_max_profile (k : ℕ) (x : Config k) :
    ∃ y, IsMax k y ∧ profile k y = profile k x := by
  classical
  let s : Finset (Config k) := Finset.univ.filter (fun y => profile k y = profile k x)
  have hs : x ∈ s := by simp [s]
  obtain ⟨y, hy, hgreatest⟩ := Finset.exists_max_image s (count k) ⟨x, hs⟩
  have hyp : profile k y = profile k x := (Finset.mem_filter.mp hy).2
  refine ⟨y, ?_, hyp⟩
  by_contra hnot
  obtain ⟨z, hzp, hzc⟩ := Detector.up_exists y hnot
  have hz : z ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hzp.trans hyp
  have hle := hgreatest z hz
  omega

/-- A maximal configuration has a minimal endpoint exactly `q k` lower in auxiliary sum.

If the left child is maximal, take its endpoint and clear the root. Otherwise,
advance the left child one step, take the right child's endpoint, and clear the root.
-/
theorem endpoint_exists (k : ℕ) (x : Config k) (hx : IsMax k x) :
    ∃ y, IsMin k y ∧ auxSum k y = auxSum k x - (q k : ℤ) := by
  classical
  induction k with
  | zero =>
      change x = true at hx
      subst x
      refine ⟨false, rfl, ?_⟩
      norm_num [auxSum]
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      change b = true ∧ (IsMax k l ∨ IsMax k r) at hx
      rcases hx with ⟨rfl, hmax⟩
      by_cases hlmax : IsMax k l
      · obtain ⟨l', hlmin, hlaux⟩ := ih l hlmax
        refine ⟨(l', false, r), ⟨rfl, Or.inl hlmin⟩, ?_⟩
        simp only [auxSum, bit_false, bit_true, Nat.cast_zero, Nat.cast_one,
          mul_zero, mul_one, add_zero]
        rw [hlaux]
        simp only [q_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      · have hrmax : IsMax k r := hmax.resolve_left hlmax
        obtain ⟨r', hrmin, hraux⟩ := ih r hrmax
        obtain ⟨l', hlp, hlc⟩ := Detector.up_exists l hlmax
        have hlaux : auxSum k l' = auxSum k l + (p k : ℤ) := by
          have h := auxSum_profile hlp
          simp only [hlc, Nat.cast_add, Nat.cast_one] at h
          linear_combination h
        refine ⟨(l', false, r'), ⟨rfl, Or.inr hrmin⟩, ?_⟩
        simp only [auxSum, bit_false, bit_true, Nat.cast_zero, Nat.cast_one,
          mul_zero, mul_one, add_zero]
        rw [hlaux, hraux]
        simp only [q_succ, N, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- The empty configuration is recursively minimal. -/
theorem empty_isMin (k : ℕ) : IsMin k (emptyConfig k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨rfl, Or.inl ih⟩

/-- The empty configuration has zero auxiliary sum. -/
theorem auxSum_empty (k : ℕ) : auxSum k (emptyConfig k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [emptyConfig, auxSum, ih]

end TreeDSS
