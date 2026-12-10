import Submission.E773.TriangleFilter15

/-! # Polynomial budget for the physical triangle filter

The two bounded legs pay a squared tail budget of `N/A^50` each, at threshold
`1/S`. The tested leg (index `0`) has energy budget `A` but no tail bound.
`plane_peaks_poly` keeps the parity and the joint frequency from `plane_peaks`.
-/

namespace E773.PeakBudget15
open Finset TrianglePeaks15

/-- At energies `(a,2,2)`, even the coarsest allowed spacing leaves room
for `D = 1/a^12` after paying both RMS tails at `τ = 1/a^17`. -/
private theorem price_room {a y P : ℝ} (ha : 2 ≤ a) (hy : 0 < y) (hsep : y^6 ≤ a*P) :
    1/a^12 + Chart.tailPrice (fun i => 3 * ![a, (2:ℝ), 2] i) (1/a^17) ≤
      (1/a)^3 * P / (8*y^6*a*2*2) := by
  have ha' : 0 < a := by linarith
  have h₄ : 6 ≤ a^4 := (by norm_num : (6:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) ha 4)
  have h₇ : 64 ≤ a^7 := (by norm_num : (64:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ (by norm_num) ha 7)
  have htail : Chart.tailPrice (fun i => 3 * ![a, (2:ℝ), 2] i) (1/a^17) ≤ 1/a^12 := by
    change Real.sqrt (3*a) * (1/a^17 * Real.sqrt (3*2) + Real.sqrt (3*2) * (1/a^17)) ≤ _
    calc _ ≤ Real.sqrt (3*a) * (1/a^17 * Real.sqrt (3*a) + Real.sqrt (3*a) * (1/a^17)) := by gcongr
         _ = Real.sqrt (3*a)^2 * (2/a^17) := by ring
         _ = (6*a)/a^17 := by rw [Real.sq_sqrt (by positivity)]; ring
         _ ≤ (a^4*a)/a^17 := by gcongr
         _ = 1/a^12 := by field_simp
  calc _ ≤ 1/a^12 + 1/a^12 := add_le_add_right htail _
       _ = 64/(32*a^12) := by ring
       _ ≤ a^7/(32*a^12) := by gcongr
       _ = 1/(32*a^5) := by field_simp
       _ ≤ (1/a)^3 * P / (8*y^6*a*2*2) := by
         apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
         calc 1*(8*y^6*a*2*2) ≤ 1*(8*(a*P)*a*2*2) := by gcongr
              _ = _ := by field_simp; ring

/-- The loss in the two-tail trimming step is exactly `2n/a^16`, at most
one quarter of the original rich family when `n ≤ a*r`. -/
private theorem card_of_trim {a n r g : ℝ} (ha : 2 ≤ a) (hr : 0 ≤ r) (hn : n ≤ a*r)
    (hg : r/2 - (n/a^50 + n/a^50)/(1/a^17)^2 ≤ g) : n ≤ 4*a*g := by
  have ha' : 0 < a := by linarith
  have h₁₅ : 8 ≤ a^15 := (by norm_num : (8:ℝ) ≤ 2^15).trans (pow_le_pow_left₀ (by norm_num) ha 15)
  have htrim : (n/a^50 + n/a^50)/(1/a^17)^2 = 2*n/a^16 := by field_simp; ring
  rw [htrim] at hg
  have hloss : 2*n/a^16 ≤ r/4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    calc 2*n*4 ≤ 2*(a*r)*4 := by gcongr
         _ = 8*(a*r) := by ring
         _ ≤ a^15*(a*r) := by gcongr
         _ = r*a^16 := by ring
  have hr' : r ≤ 4*g := by linarith
  exact hn.trans ((mul_le_mul_of_nonneg_left hr' ha'.le).trans_eq (by ring))

/-- Absorb the physical height denominator `144 A^12 S^4` in one natural budget. -/
private theorem height_cost {A S : ℕ} (hA : 2 ≤ A) (hS : 1 ≤ S) :
    144*A^12*S^4 ≤ (A*S)^50 := by
  have h : 144 ≤ A^38 := (by decide : 144 ≤ 2^38).trans (Nat.pow_le_pow_left hA _)
  calc _ ≤ A^38*A^12*S^50 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (Nat.pow_le_pow_right hS (by decide))
       _ = _ := by rw [← pow_add, mul_pow]

/-- A rich family of physical plane sums yields one parity, a polynomially
large subfamily, and one real frequency parameter per label at which **all
three original** coefficients are large. The only sieve hypotheses concern
legs `1,2`, at unrestricted label-dependent offsets but fixed parity. -/
theorem plane_peaks_poly {ι : Type*} (R : Finset ι) (F : ι → Chart) {Y A S : ℕ}
    (hA : 2 ≤ A) (hS : 1 ≤ S) (hcard : rootN Y ≤ A * R.card)
    (hrich : ∀ l ∈ R, 1/(A:ℝ) ≤ ((F l).planeSum (rootBox Y) (longU Y)).re)
    (hspace : ∀ l ∈ R, Y^6 ≤ A * (F l).P)
    (hq : ∀ l ∈ R, ∀ i, (F l).q i ≤ rootN Y)
    (hen : ∀ l ∈ R, ∀ i p, massSq Y ((F l).w i p) ≤ ![(A:ℝ), 2, 2] i)
    (hmass : ∀ l ∈ R, ∀ i p, (∑ z ∈ rootBox Y, ‖(F l).w i p z‖)/(rootN Y:ℝ) ≤ 2)
    (hsieve : ∀ (p : Fin 2) (ω : ι → ℝ),
      (∑ l ∈ R, (F l).tailSq (rootN Y) (rootBox Y) (1/(S:ℝ)) 1 p (ω l)) ≤ (rootN Y:ℝ)/(A:ℝ)^50 ∧
      (∑ l ∈ R, (F l).tailSq (rootN Y) (rootBox Y) (1/(S:ℝ)) 2 p (ω l)) ≤ (rootN Y:ℝ)/(A:ℝ)^50) :
    ∃ p : Fin 2, ∃ G ⊆ R, ∃ u : ι → ℝ, rootN Y ≤ (A*S)^50 * G.card ∧
      ∀ l ∈ G, ∀ i, 1 / (((A*S)^50 : ℕ) : ℝ) ≤ ‖(F l).W (rootN Y) (rootBox Y) i p (u l)‖ := by
  classical
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · exact ⟨0, ∅, empty_subset _, fun _ => 0, by simp [rootN], by simp⟩
  have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
  have ha' : (0:ℝ) < A := by linarith
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  have hu : (0:ℝ) < longU Y := by unfold longU; positivity
  have hn : (rootN Y:ℝ) = (longU Y:ℝ) * Y := by
    exact_mod_cast (show rootN Y = longU Y * Y from pow_succ Y 99)
  have hE (i : Fin 3) : 0 < ![(A:ℝ), 2, 2] i := by fin_cases i <;> first | exact ha' | exact zero_lt_two
  obtain ⟨p, G, hGR, hsize, hpeaks⟩ := plane_peaks R F (rootN Y) (rootBox Y) ![(A:ℝ), 2, 2]
    (D := 1/(A:ℝ)^12) (τ := 1/(A:ℝ)^17) (M := 2) hu hy hn (one_div_pos.mpr ha') (one_div_pos.mpr hs)
    (by positivity) (by norm_num) (by positivity) hE (erase_subset ..) hq hrich hen hmass
    (fun l hl => price_room ha hy (by exact_mod_cast hspace l hl)) hsieve
  have hfour : rootN Y ≤ 4*A*G.card := by
    exact_mod_cast card_of_trim ha (Nat.cast_nonneg R.card) (by exact_mod_cast hcard) hsize
  have hcost : 4*A ≤ (A*S)^50 := calc
    4*A ≤ A^49*A := Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^49).trans (Nat.pow_le_pow_left hA _))
    _ = A^50 := (pow_succ A 49).symm
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hS) _
  have hheight : 1 / (((A*S)^50 : ℕ) : ℝ) ≤ (1/(A:ℝ)^12)*(1/(S:ℝ))^4/(3*2*(3*2)*2^2) := calc
    _ ≤ 1 / ((144*A^12*S^4 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast height_cost hA hS)
    _ = _ := by push_cast; field_simp; ring
  have joint (l) (hl : l ∈ G) : ∃ v : ℝ, ∀ i,
      1 / (((A*S)^50 : ℕ) : ℝ) ≤ ‖(F l).W (rootN Y) (rootBox Y) i p v‖ := by
    obtain ⟨k, _, j, _, h⟩ := hpeaks l hl
    exact ⟨_, fun i => hheight.trans (h.2.2.2 i)⟩
  choose! u hu' using joint
  exact ⟨p, G, hGR, u, hfour.trans (Nat.mul_le_mul_right _ hcost), hu'⟩

end E773.PeakBudget15
