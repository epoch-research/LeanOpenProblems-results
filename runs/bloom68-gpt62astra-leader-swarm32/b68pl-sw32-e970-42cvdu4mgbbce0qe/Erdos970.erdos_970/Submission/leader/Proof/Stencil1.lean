import FormalConjecturesUtil
/-! Exact signed-interval error for a mixed product of arbitrary Dirichlet-polynomial sieves.
This keeps the actual coefficient ℓ¹ mass, including masked variants. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Stencil1
open Finset
open scoped Classical

theorem discrepancy (a : ℤ) (h : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((Ico a (a+h)).filter fun x => (d:ℤ) ∣ x).card:ℝ) - (h:ℝ)/d| ≤ 1 := by
  suffices hr : |(((Ico a (a+h)).filter fun x => (d:ℤ) ∣ x).card:ℚ) - (h:ℚ)/d| ≤ 1 by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).2 hr
  have he := Int.Ico_filter_dvd_card a (a+h) (r := (d:ℤ)) (by exact_mod_cast hd)
  let A : ℚ := a/(d:ℚ)
  let B : ℚ := ((a:ℚ) + h)/d
  have h' : A ≤ B := by dsimp [A,B]; gcongr; simp
  have h'' : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_le_ceil h'
  have he' : ((((Ico a (a+h)).filter fun x => (d:ℤ) ∣ x).card) : ℤ) = ⌈B⌉ - ⌈A⌉ := by
    simp [A,B] at he ⊢
    exact he.trans (max_eq_left (sub_nonneg.mpr h''))
  have he'' : ((((Ico a (a+h)).filter fun x => (d:ℤ) ∣ x).card) : ℚ) = (⌈B⌉:ℚ) - (⌈A⌉:ℚ) := by exact_mod_cast he'
  have ht : B - A = (h:ℚ)/d := by simp [A,B,add_div]
  rw [he'', ← ht, abs_le]
  constructor <;> linarith [Int.le_ceil A, Int.le_ceil B, Int.ceil_lt_add_one A, Int.ceil_lt_add_one B]

noncomputable def stencil (D : Finset ℕ) (w : ℕ → ℝ) (x : ℤ) : ℝ :=
  ∑ d ∈ D,if (d:ℤ) ∣ x then w d else 0
noncomputable def model (D E : Finset ℕ) (w v : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D,∑ e ∈ E,w d * v e / (Nat.lcm d e:ℝ)

theorem mixed (a : ℤ) (H : ℕ) (D E : Finset ℕ) (w v : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d) (hE : ∀ e ∈ E, 0 < e) :
    |(∑ x ∈ Ico a (a+H),stencil D w x * stencil E v x) - H*model D E w v| ≤
      (∑ d ∈ D,|w d|)*(∑ e ∈ E,|v e|) := by
  let I := Ico a (a+H)
  have co (d e : ℕ) (x : ℤ) : (if (d:ℤ) ∣ x then w d else 0)*(if (e:ℤ) ∣ x then v e else 0) =
      (if (Nat.lcm d e : ℤ) ∣ x then w d*v e else 0) := by
    simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  have expand (x : ℤ) : stencil D w x*stencil E v x =
      ∑ d ∈ D,∑ e ∈ E,if (Nat.lcm d e:ℤ) ∣ x then w d*v e else 0 := by
    unfold stencil
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum,co]
  let A (d e : ℕ) := (((I.filter (fun x => (Nat.lcm d e:ℤ) ∣ x)).card):ℝ)
  have comp : (∑ x ∈ I,stencil D w x*stencil E v x) = ∑ d ∈ D,∑ e ∈ E,A d e*(w d*v e) := by
    simp_rw [expand]; rw [sum_comm]; apply sum_congr rfl; intro d hd; rw [sum_comm]
    apply sum_congr rfl; intro e he; simp [A,sum_ite]
  have lcmp d (hd : d ∈ D) e (he : e ∈ E) := Nat.lcm_pos (hD d hd) (hE e he)
  change |(∑ x ∈ I,_) - _| ≤ _
  rw [comp,model, Finset.mul_sum (a := (H:ℝ)),←sum_sub_distrib]
  simp_rw [Finset.mul_sum (a := (H:ℝ)),←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_mul]; apply sum_le_sum; intro d hd; rw [mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro e he
  rw [show A d e*(w d*v e) - H*(w d*v e/(Nat.lcm d e:ℝ)) =
    (A d e - H/(Nat.lcm d e:ℝ))*(w d*v e) by ring,abs_mul,abs_mul]
  exact mul_le_of_le_one_left (by positivity) (discrepancy a H (lcmp d hd e he))

theorem square (a : ℤ) (H : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (hD : ∀ d ∈ D, 0 < d) :
    |(∑ x ∈ Ico a (a+H),(stencil D w x)^2) - H*model D D w w| ≤ (∑ d ∈ D,|w d|)^2 := by
  simpa [sq] using mixed a H D D w w hD hD

theorem square_majorant (a : ℤ) (H : ℕ) (S D : Finset ℕ) (w : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d) (h1 : 1 ∈ D)
    (hsupp : ∀ d ∈ D, d ≠ 1 → ∃ p ∈ S, p ∣ d) :
    (((Ico a (a+H)).filter (fun x => ∀ p ∈ S, ¬ (p:ℤ) ∣ x)).card:ℝ)*(w 1)^2 ≤
      H*model D D w w + (∑ d ∈ D,|w d|)^2 := by
  have hx x (hc : ∀ p ∈ S, ¬ (p:ℤ) ∣ x) : stencil D w x = w 1 := by
    unfold stencil
    rw [sum_eq_single_of_mem 1 h1]
    · simp
    · intro d hd hn
      apply if_neg
      obtain ⟨p,hp,hpd⟩ := hsupp d hd hn
      intro hf
      exact hc p hp (Int.natCast_dvd.mpr (hpd.trans (Int.natCast_dvd.mp hf)))
  have hv := sum_le_sum (s := Ico a (a+H)) (fun x _ =>
    show (if ∀ p ∈ S, ¬ (p:ℤ) ∣ x then (w 1)^2 else 0) ≤ (stencil D w x)^2 by
      split_ifs with hc
      · rw [hx _ hc]
      · exact sq_nonneg _)
  simp only [sum_ite,sum_const,nsmul_eq_mul] at hv
  linarith [(abs_le.mp (square a H D w hD)).2]

#print axioms square_majorant
end Stencil1
