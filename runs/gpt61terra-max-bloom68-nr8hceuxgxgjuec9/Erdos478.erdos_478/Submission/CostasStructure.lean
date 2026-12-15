import Mathlib

/-!
# Modular Costas property and reflection

Finite structural results for the discrete-log increments in Erdős 478.
The image-density and collision-energy asymptotics are not asserted here.
- No assumption about the factorial order is hidden in these definitions.
-/

namespace Erdos478Costas

variable {G : Type*} [AddCommGroup G]

/-- Every positive lag has pairwise distinct differences. -/
def FullLag (m : ℕ) (v : ℕ → G) : Prop :=
  ∀ (h i j : ℕ), 0 < h → 1 ≤ i → i + h ≤ m →
    1 ≤ j → j + h ≤ m → v (i + h) - v i = v (j + h) - v j → i = j

/-- The reflection of the increment word adds a fixed element. -/
def Reflected (m : ℕ) (v : ℕ → G) (e : G) : Prop :=
  ∀ i, 1 ≤ i → i ≤ m → v (m + 1 - i) = v i + e

/-- Full-lag Costas plus nontrivial reflection forces the word to be injective. -/
theorem injective_on_interval {m : ℕ} {v : ℕ → G} {e : G}
    (hc : FullLag m v) (hr : Reflected m v e) (he : e ≠ 0)
    {i j : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hv : v i = v j) : i = j := by
  by_contra hij
  wlog hlt : i < j generalizing i j
  · apply this hj hjm hi him hv.symm (Ne.symm hij)
    omega
  let h := j - i
  let k := m + 1 - j
  have hh : 0 < h := by dsimp [h]; omega
  have heq : i + h = j := by dsimp [h]; omega
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkm : k + h ≤ m := by dsimp [k, h]; omega
  have hk_end : k + h = m + 1 - i := by dsimp [k, h]; omega
  have hd : v (i + h) - v i = v (k + h) - v k := by
    rw [heq, hk_end, show k = m + 1 - j by rfl, hr i hi him, hr j hj hjm]
    rw [hv]
    simp
  have hik : i = k := hc h i k hh hi (by omega) hk hkm hd
  have hmir : j = m + 1 - i := by dsimp [k] at hik; omega
  have href := hr i hi him
  rw [← hmir, ← hv] at href
  apply he
  have heq0 : v i + e = v i + 0 := by simpa using href.symm
  exact add_left_cancel heq0

/-- A directed version of the rigidity of two-term sums. -/
theorem two_term_sum_eq_mirror_of_lt {m d i j : ℕ} {v : ℕ → G} {e : G}
    (hc : FullLag m v) (hr : Reflected m v e)
    (hi : 1 ≤ i) (hij : i < j) (hjm : j + d ≤ m)
    (hs : v i + v (i + d) = v j + v (j + d)) :
    j = m + 1 - d - i := by
  let h := j - i
  let k := m + 1 - j
  have hh : 0 < h := by dsimp [h]; omega
  have heq : i + h = j := by dsimp [h]; omega
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkm : k + h ≤ m := by dsimp [k, h]; omega
  have hk_end : k + h = m + 1 - i := by dsimp [k, h]; omega
  have hdiff : v (j + d) - v (i + d) = v i - v j := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa [add_comm, add_left_comm, add_assoc] using hs.symm
  have href_diff : v (k + h) - v k = v i - v j := by
    rw [hk_end, show k = m + 1 - j by rfl, hr i hi (by omega),
      hr j (by omega) (by omega)]
    abel
  have hsame : v ((i + d) + h) - v (i + d) = v (k + h) - v k := by
    have hindex : (i + d) + h = j + d := by omega
    rw [hindex, hdiff, href_diff]
  have hki : i + d = k :=
    hc h (i + d) k hh (by omega) (by omega) hk hkm hsame
  dsimp [k] at hki
  omega

/-- For each spacing, a two-term sum can repeat only at the reflected pair. -/
theorem two_term_sum_eq_iff {m d i j : ℕ} {v : ℕ → G} {e : G}
    (hc : FullLag m v) (hr : Reflected m v e) (he : e + e = 0)
    (hi : 1 ≤ i) (him : i + d ≤ m) (hj : 1 ≤ j) (hjm : j + d ≤ m) :
    v i + v (i + d) = v j + v (j + d) ↔
      i = j ∨ j = m + 1 - d - i := by
  constructor
  · intro hs
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inr (two_term_sum_eq_mirror_of_lt hc hr hi hlt hjm hs)
    · exact Or.inl heq
    · have h := two_term_sum_eq_mirror_of_lt hc hr hj hgt him hs.symm
      right
      omega
  · intro h
    rcases h with rfl | hmir
    · rfl
    · have hj' : j = m + 1 - (i + d) := by omega
      have hjd : j + d = m + 1 - i := by omega
      rw [hjd, hj', hr (i + d) (by omega) (by omega), hr i hi (by omega)]
      calc
        v i + v (i + d) = (v (i + d) + e) + (v i + e) := by
          calc
            _ = (v i + v (i + d)) + (e + e) := by rw [he, add_zero]
            _ = (v (i + d) + e) + (v i + e) := by abel
        _ = (v (i + d) + e) + (v i + e) := rfl

/-- Positions where a fixed two-term sum occurs. -/
noncomputable def twoTermFibre (m d : ℕ) (v : ℕ → G) (a : G) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (m - d)).filter (fun i => v i + v (i + d) = a)

/-- Every two-term fibre has at most two elements. -/
theorem two_term_fibre_card_le_two {m d : ℕ} {v : ℕ → G} {e a : G}
    (hc : FullLag m v) (hr : Reflected m v e) (he : e + e = 0) :
    (twoTermFibre m d v a).card ≤ 2 := by
  classical
  by_cases hn : (twoTermFibre m d v a).Nonempty
  · obtain ⟨i, hi⟩ := hn
    have hi' : i ∈ Finset.Icc 1 (m - d) ∧ v i + v (i + d) = a := by
      simpa [twoTermFibre] using hi
    have hib := Finset.mem_Icc.mp hi'.1
    have hsub : twoTermFibre m d v a ⊆ {i, m + 1 - d - i} := by
      intro j hj
      have hj' : j ∈ Finset.Icc 1 (m - d) ∧ v j + v (j + d) = a := by
        simpa [twoTermFibre] using hj
      have hjb := Finset.mem_Icc.mp hj'.1
      have hs : v i + v (i + d) = v j + v (j + d) := hi'.2.trans hj'.2.symm
      have h := (two_term_sum_eq_iff hc hr he hib.1 (by omega) hjb.1 (by omega)).mp hs
      rcases h with h | h
      · simp [h]
      · simp [h]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hempty : twoTermFibre m d v a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hempty]

/-- Equality of two-point sums at fixed spacing forces the reflected pair. -/
def PairSumRigid (m : ℕ) (v : ℕ → G) : Prop :=
  ∀ (d i j : ℕ), 1 ≤ i → i < j → j + d ≤ m →
    v i + v (i + d) = v j + v (j + d) → j = m + 1 - d - i

/-- Opposite equal-lag differences must occupy reflected positions. -/
theorem opposite_differences_reflected {m : ℕ} {v : ℕ → G}
    (hp : PairSumRigid m v) {h i k : ℕ} (hh : 0 < h)
    (hi : 1 ≤ i) (him : i + h ≤ m) (hk : 1 ≤ k) (hkm : k + h ≤ m)
    (hs : (v (i + h) - v i) + (v (k + h) - v k) = 0) :
    i + k + h = m + 1 := by
  wlog hik : i ≤ k generalizing i k
  · have h := this hk hkm hi him (by simpa [add_comm] using hs) (by omega)
    omega
  let d := k - i
  have hid : i + d = k := by dsimp [d]; omega
  have hys : i + h + d = k + h := by omega
  have hsum0 : v i + v k = v (i + h) + v (k + h) := by
    calc
      v i + v k = ((v (i + h) - v i) + (v (k + h) - v k)) + (v i + v k) := by
        rw [hs, zero_add]
      _ = v (i + h) + v (k + h) := by abel
  have hsum : v i + v (i + d) = v (i + h) + v (i + h + d) := by
    rw [hid, hys]
    exact hsum0
  have hmir := hp d i (i + h) hi (by omega) (by omega) hsum
  dsimp [d] at hmir
  omega

/-- With reflection, two-point sum rigidity is equivalent to the full-lag Costas property. -/
theorem fullLag_iff_pairSumRigid {m : ℕ} {v : ℕ → G} {e : G}
    (hr : Reflected m v e) : FullLag m v ↔ PairSumRigid m v := by
  constructor
  · intro hc d i j hi hij hjm hs
    exact two_term_sum_eq_mirror_of_lt hc hr hi hij hjm hs
  · intro hp h i j hh hi him hj hjm hd
    let k := m + 1 - h - j
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hkm : k + h ≤ m := by dsimp [k]; omega
    have hkmirror : k = m + 1 - (j + h) := by dsimp [k]; omega
    have hkend : k + h = m + 1 - j := by dsimp [k]; omega
    have hkd : v (k + h) - v k = -(v (j + h) - v j) := by
      rw [hkend, hkmirror, hr j hj (by omega), hr (j + h) (by omega) hjm]
      abel
    have hsum : (v (i + h) - v i) + (v (k + h) - v k) = 0 := by
      rw [hkd, hd]
      exact add_neg_cancel _
    have hrigid := opposite_differences_reflected hp hh hi him hk hkm hsum
    dsimp [k] at hrigid
    omega

/-- The field identity behind the discrete-log Costas property. -/
theorem shifted_ratio_injective {F : Type*} [Field F] {h x y : F}
    (hh : h ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : (x + h) / x = (y + h) / y) : x = y := by
  have hprod : (x + h) * y = (y + h) * x := (div_eq_div_iff hx hy).mp heq
  have hmul : h * y = h * x := by
    calc
      h * y = (x + h) * y - x * y := by ring
      _ = (y + h) * x - x * y := by rw [hprod]
      _ = h * x := by ring
  exact (mul_left_cancel₀ hh hmul).symm

/-- Every target ratio different from one has the expected unique preimage. -/
theorem shifted_ratio_inverse {F : Type*} [Field F] {h r : F}
    (hh : h ≠ 0) (hr : r ≠ 1) :
    (h / (r - 1) + h) / (h / (r - 1)) = r := by
  have hr0 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  field_simp
  ring

/-- Quadratic words have injective differences for every nonzero lag in odd characteristic. -/
theorem quadratic_shift_difference_injective {F : Type*} [Field F] (a b c h : F)
    (hcoeff : 2 * a * h ≠ 0) :
    Function.Injective (fun x : F =>
      (a * (x + h)^2 + b * (x + h) + c) - (a * x^2 + b * x + c)) := by
  intro x y heq
  dsimp only at heq
  apply mul_left_cancel₀ hcoeff
  calc
    2 * a * h * x =
        ((a * (x + h)^2 + b * (x + h) + c) - (a * x^2 + b * x + c)) -
          (a * h^2 + b * h) := by ring
    _ = ((a * (y + h)^2 + b * (y + h) + c) - (a * y^2 + b * y + c)) -
          (a * h^2 + b * h) := by rw [heq]
    _ = 2 * a * h * y := by ring

/-- The cyclic quadratic-increment countermodel has cubic prefix sums. -/
theorem cubic_increment_identity {R : Type*} [CommRing R] (x : R) :
    (x^3 - x) - ((x - 1)^3 - (x - 1)) = 3 * x * (x - 1) := by
  ring

end Erdos478Costas
