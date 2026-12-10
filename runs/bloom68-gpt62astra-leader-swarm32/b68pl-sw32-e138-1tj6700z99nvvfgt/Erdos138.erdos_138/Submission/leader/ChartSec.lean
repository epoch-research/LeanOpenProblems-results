import Submission.Defs

/-! Secant identities on primary-tag fibers. -/
namespace E138
open Finset

private lemma fin_abs_sub_le {k : ℕ} (s t : Fin k) : |(s.val:ℤ)-t.val| ≤ k := by
  apply abs_le.mpr
  have := s.isLt; have := t.isLt
  omega

private lemma floor_error (A D : ℝ) (s t : ℕ) :
    |(⌊A+D*s⌋:ℝ)-⌊A+D*t⌋ - ((s:ℝ)-t)*D| < 1 := by
  apply abs_lt.mpr
  have h1 := Int.floor_le (A+D*s); have h2 := Int.floor_le (A+D*t)
  have h3 := Int.lt_floor_add_one (A+D*s); have h4 := Int.lt_floor_add_one (A+D*t)
  constructor <;> nlinarith

theorem floor_secant {k : ℕ} (A D : ℝ) (s t u : Fin k) (S : ℤ) (hS : 2*k < S)
    (ht : ⌊A+D*s.val⌋ ≡ ⌊A+D*t.val⌋ [ZMOD S])
    (hu : ⌊A+D*s.val⌋ ≡ ⌊A+D*u.val⌋ [ZMOD S]) :
    ((u.val:ℤ)-s.val)*(⌊A+D*t.val⌋-⌊A+D*s.val⌋) = ((t.val:ℤ)-s.val)*(⌊A+D*u.val⌋-⌊A+D*s.val⌋) := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd
  · exact dvd_sub (dvd_mul_of_dvd_right ht.dvd _) (dvd_mul_of_dvd_right hu.dvd _)
  · have hru : |(u.val:ℝ)-s.val| ≤ (k:ℝ) := by exact_mod_cast fin_abs_sub_le u s
    have hrt : |(t.val:ℝ)-s.val| ≤ (k:ℝ) := by exact_mod_cast fin_abs_sub_le t s
    have hEt := (floor_error A D t.val s.val).le
    have hEu := (floor_error A D u.val s.val).le
    have hS' : (2:ℝ)*k < S := by exact_mod_cast hS
    have hbd : |((u.val:ℝ)-s.val)*((⌊A+D*t.val⌋:ℝ)-⌊A+D*s.val⌋) -
        ((t.val:ℝ)-s.val)*((⌊A+D*u.val⌋:ℝ)-⌊A+D*s.val⌋)| < S := calc
      _ = |((u.val:ℝ)-s.val)*((⌊A+D*t.val⌋:ℝ)-⌊A+D*s.val⌋-((t.val:ℝ)-s.val)*D) -
            ((t.val:ℝ)-s.val)*((⌊A+D*u.val⌋:ℝ)-⌊A+D*s.val⌋-((u.val:ℝ)-s.val)*D)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ (k:ℝ)*1+k*1 := by
        rw [abs_mul, abs_mul]
        gcongr
      _ < _ := by linarith
    exact_mod_cast hbd

theorem floor_shifts_agree {x y a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (S : ℤ) (hS : 2 < S) (hx : ⌊x+a⌋ ≡ ⌊y+a⌋ [ZMOD S]) (hy : ⌊x+b⌋ ≡ ⌊y+b⌋ [ZMOD S]) :
    ⌊y+a⌋-⌊x+a⌋ = ⌊y+b⌋-⌊x+b⌋ := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (dvd_sub hx.dvd hy.dvd)
  have he (u : ℝ) : ⌊u+a⌋-⌊u+b⌋ ≤ 1 ∧ -1 ≤ ⌊u+a⌋-⌊u+b⌋ := by
    have hp : (⌊u+a⌋:ℝ) - (⌊u+b⌋:ℝ) < 2 := by linarith [Int.floor_le (u+a), Int.lt_floor_add_one (u+b)]
    have hn : -(2:ℝ) < (⌊u+a⌋:ℝ) - (⌊u+b⌋:ℝ) := by linarith [Int.floor_le (u+b), Int.lt_floor_add_one (u+a)]
    have hp' : ⌊u+a⌋-⌊u+b⌋ < 2 := by exact_mod_cast hp
    have hn' : -2 < ⌊u+a⌋-⌊u+b⌋ := by exact_mod_cast hn
    omega
  have := he x; have := he y
  apply abs_lt.mpr
  omega

private lemma checkMod_bd (k : ℕ) : (2:ℤ)*k < checkMod k := by
  simp only [checkMod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  nlinarith [sq_nonneg (k:ℤ), Nat.cast_nonneg (α := ℤ) k]

private theorem prim_congr {B m k K R a b : ℕ} {q : Fin m → ℕ}
    (h : (tag B m k K R q a).1 = (tag B m k K R q b).1)
    (i : Fin (B+1)) (j : Fin m) :
    chart m K R a i.val j.val ≡ chart m K R b i.val j.val [ZMOD (checkMod k:ℤ)] :=
  congrFun (congrFun h i) j

private lemma chart_AP (m K R a d t i j : ℕ) :
    chart m K R (a+t*d) i j =
      ⌊((K : ℝ) * a / (R:ℝ)^i + j / (m:ℝ)) + ((K:ℝ) * d / (R:ℝ)^i) * t⌋ := by
  simp only [chart, Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

theorem chart_secant {B m k K R a d : ℕ} {q : Fin m → ℕ}
    (s t u : Fin k)
    (ht : (tag B m k K R q (a+s.val*d)).1 = (tag B m k K R q (a+t.val*d)).1)
    (hu : (tag B m k K R q (a+s.val*d)).1 = (tag B m k K R q (a+u.val*d)).1)
    (i : Fin (B+1)) (j : Fin m) :
    ((u.val:ℤ)-s.val)*(chart m K R (a+t.val*d) i.val j.val-chart m K R (a+s.val*d) i.val j.val) =
    ((t.val:ℤ)-s.val)*(chart m K R (a+u.val*d) i.val j.val-chart m K R (a+s.val*d) i.val j.val) := by
  have ht' := prim_congr ht i j
  have hu' := prim_congr hu i j
  simp only [chart_AP] at ht' hu' ⊢
  exact floor_secant _ _ s t u _ (checkMod_bd k) ht' hu'

theorem chart_diff_agree {B m k K R a b : ℕ} {q : Fin m → ℕ}
    (h : (tag B m k K R q a).1 = (tag B m k K R q b).1)
    (i : Fin (B+1)) (j l : Fin m) :
    chart m K R b i.val j.val-chart m K R a i.val j.val =
    chart m K R b i.val l.val-chart m K R a i.val l.val := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  apply floor_shifts_agree (S := (checkMod k : ℤ))
  · positivity
  · exact (div_lt_one hm).mpr (by exact_mod_cast j.isLt)
  · positivity
  · exact (div_lt_one hm).mpr (by exact_mod_cast l.isLt)
  · simp only [checkMod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]; nlinarith [sq_nonneg (k:ℤ), Nat.cast_nonneg (α := ℤ) k]
  · exact prim_congr h i j
  · exact prim_congr h i l

theorem dig_secant {B m k K R a d : ℕ} {q : Fin m → ℕ}
    (s t u : Fin k)
    (ht : (tag B m k K R q (a+s.val*d)).1 = (tag B m k K R q (a+t.val*d)).1)
    (hu : (tag B m k K R q (a+s.val*d)).1 = (tag B m k K R q (a+u.val*d)).1)
    (i : Fin B) (j : Fin m) :
    ((u.val:ℤ)-s.val)*(dig m K R (a+t.val*d) i.val j.val-dig m K R (a+s.val*d) i.val j.val) =
    ((t.val:ℤ)-s.val)*(dig m K R (a+u.val*d) i.val j.val-dig m K R (a+s.val*d) i.val j.val) := by
  simp only [dig]
  have h₁ := chart_secant s t u ht hu i.castSucc j
  have h₂ := chart_secant s t u ht hu i.succ j
  simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  linear_combination h₁ - (R:ℤ)*h₂

theorem dig_diff_agree {B m k K R a b : ℕ} {q : Fin m → ℕ}
    (h : (tag B m k K R q a).1 = (tag B m k K R q b).1)
    (i : Fin B) (j l : Fin m) :
    dig m K R b i.val j.val-dig m K R a i.val j.val =
    dig m K R b i.val l.val-dig m K R a i.val l.val := by
  simp only [dig]
  have h₁ := chart_diff_agree h i.castSucc j l
  have h₂ := chart_diff_agree h i.succ j l
  simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  linear_combination h₁ - (R:ℤ)*h₂

end E138
