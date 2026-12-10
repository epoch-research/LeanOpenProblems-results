import Submission.PC.Chord
import Submission.PC.Fiber
import Submission.PC.Interpolate

/-! # A common quadratic curvature on all fibers of a fitting radix progression -/
namespace PC
open Finset

/-- Reduced simultaneous denominator for the slopes `x i / r`: `g` clears them
all, and divides precisely the integers that do so. Equivalently it is the least
positive clearing denominator. No choice of a distinguished coordinate is needed. -/
private theorem reduced_denominator {I : Type*} {r : ℤ} (hr : 0 < r) (x : I → ℤ) :
    ∃ (g : ℤ) (b : I → ℤ), 0 < g ∧ (∀ i, g * x i = r * b i) ∧
      ∀ n : ℤ, g ∣ n ↔ ∀ i, r ∣ n * x i := by
  let Clears (n : ℤ) := ∀ i, r ∣ n * x i
  obtain ⟨g, ⟨hg, hclear⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun n => 0 < n ∧ Clears n) ⟨0, fun _ h => h.1.le⟩
    ⟨r, hr, fun i => dvd_mul_right r (x i)⟩
  choose b hb using (show ∀ i, r ∣ g * x i from hclear)
  refine ⟨g, b, hg, hb, fun n => ⟨?_, ?_⟩⟩
  · rintro ⟨m, rfl⟩ i
    refine ⟨m * b i, ?_⟩
    linear_combination m * hb i
  · intro hn
    have hrem (i : I) : r ∣ (n % g) * x i := by
      have h : (n % g) * x i = n * x i - (n / g) * (g * x i) := by
        rw [Int.emod_def]; ring
      rw [h]
      exact dvd_sub (hn i) (dvd_mul_of_dvd_right (hclear i) _)
    apply Int.dvd_of_emod_eq_zero
    by_contra hne
    have hpos : 0 < n % g := lt_of_le_of_ne (Int.emod_nonneg n hg.ne') (Ne.symm hne)
    exact (Int.emod_lt_of_pos n hg).not_ge (hmin _ ⟨hpos, hrem⟩)

private theorem weighted_diff {t : ℕ} (c z u : Fin t → ℤ) (r g : ℤ)
    (h : ∀ i, g*z i = r*u i) : r*(∑ i, c i*u i) = g*(∑ i, c i*z i) := by
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  linear_combination -c i * h i

/-- Arithmetic interfaces `expand` and `readDigit` are `PC.digit_expansion` and
`PC.digit_of_sum`. `hv` is the natural energy of the row, and `hlo` allows any
injective relabelling of its hash (e.g. the explicitly bounded `Fin` labels). -/
theorem geometry_of_chords {k t B R a d : ℕ} {H : Type*} [DecidableEq H]
    (expand : ∀ {B t n : ℕ}, n < B^t → ∑ i ∈ range t, B^i * digit B n i = n)
    (readDigit : ∀ {B t : ℕ} (f : ℕ → ℕ), (∀ i < t, f i < B) → ∀ {i : ℕ},
      i < t → digit B (∑ l ∈ range t, B^l * f l) i = f i)
    (hB : 0<B) (ht : 0<t) (hd : 0<d) (hfit : ∀ j : Fin k, a+j.val*d < B^t)
    (w : Fin k → H) (v : Fin k → Fin (t*B^2+1))
    (hlo : ∀ x y : Fin k, w x = w y ↔ hash B R t (a+x.val*d) = hash B R t (a+y.val*d))
    (hv : ∀ j : Fin k, (v j).val = energy B t (a+j.val*d))
    (chord : ∀ x y x' y' : Fin k, w x = w y → w x' = w y' → ∀ i < t,
      ((y'.val:ℤ)-x'.val) * ((digit B (a+y.val*d) i:ℤ)-digit B (a+x.val*d) i) =
      ((y.val:ℤ)-x.val) * ((digit B (a+y'.val*d) i:ℤ)-digit B (a+x'.val*d) i)) :
    ∃ M : Fin (t*B^2+1), 0 < M.val ∧ IsRow w v M.val := by
  classical
  by_cases inj : Function.Injective w
  · exact ⟨⟨1, by have := Nat.mul_pos ht (Nat.pow_pos hB (n:=2)); omega⟩,by change 0 < 1; decide,
      isRow_of_injective w v 1 inj⟩
  obtain ⟨x,y,hxy,he⟩ : ∃ x y : Fin k, x < y ∧ w x = w y := by
    by_contra! no
    apply inj
    intro i j he
    exact le_antisymm (le_of_not_gt (fun h => no j i h he.symm)) (le_of_not_gt (fun h => no i j h he))
  let z (j : Fin k) (i : Fin t) : ℤ := digit B (a+j.val*d) i.val
  let r : ℤ := (y.val:ℤ)-x.val
  let dz (i : Fin t) := z y i-z x i
  have hr : 0 < r := by dsimp [r]; exact sub_pos.mpr (by exact_mod_cast hxy)
  obtain ⟨G,u,hG,hu,hden⟩ := reduced_denominator hr dz
  let g := G.toNat
  have hcast : (g : ℤ)=G := Int.toNat_of_nonneg hG.le
  have hg : 0<g := by omega
  have hGr : G ≤ r := Int.le_of_dvd hr ((hden r).mpr (fun i => dvd_mul_right ..))
  have hrel (x' y' : Fin k) (he' : w x'=w y') (i : Fin t) :
      ((y'.val:ℤ)-x'.val)*dz i = r*(z y' i-z x' i) := chord x y x' y' he he' i.val i.isLt
  have dvdGap (x' y' : Fin k) (hl : x'<y') (he' : w x'=w y') : g ∣ y'.val-x'.val := by
    have h : G ∣ ((y'.val:ℤ)-x'.val) := (hden _).mpr (fun i => ⟨_,hrel x' y' he' i⟩)
    rw [← hcast, ← Nat.cast_sub hl.le] at h
    exact_mod_cast h
  have vel (x' y' : Fin k) (he' : w x'=w y') (i : Fin t) :
      (g:ℤ)*(z y' i-z x' i) = ((y'.val:ℤ)-x'.val)*u i := by
    rw [hcast]
    apply mul_left_cancel₀ hr.ne'
    linear_combination -G*hrel x' y' he' i + ((y'.val:ℤ)-x'.val)*hu i
  have baseSum (j : Fin k) : ∑ i : Fin t, (B:ℤ)^i.val*z j i = (a:ℤ)+j.val*d := by
    dsimp only [z]
    exact_mod_cast (Fin.sum_univ_eq_sum_range (fun i => B^i*digit B (a+j.val*d) i) t).trans (expand (hfit j))
  have hsum (j : Fin k) : ∑ i : Fin t, (R:ℤ)^i.val*z j i = (hash B R t (a+j.val*d) : ℤ) := by
    dsimp only [z,hash]
    exact_mod_cast Fin.sum_univ_eq_sum_range (fun i => R^i * digit B (a+j.val*d) i) t
  have base : (g:ℤ)*d = ∑ i : Fin t, (B:ℤ)^i.val*u i := by
    have H := weighted_diff (fun i : Fin t => (B:ℤ)^i.val) dz u r G hu
    dsimp only [dz] at H
    simp only [mul_sub,sum_sub_distrib,baseSum] at H
    rw [hcast]
    apply mul_left_cancel₀ hr.ne'
    rw [H]
    dsimp [r]; ring
  have kern : (∑ i : Fin t, (R:ℤ)^i.val*u i) = 0 := by
    have H := weighted_diff (fun i : Fin t => (R:ℤ)^i.val) dz u r G hu
    dsimp only [dz] at H
    simp only [mul_sub,sum_sub_distrib,hsum,(hlo x y).mp he,sub_self,mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left hr.ne'
  have cont (x' y' : Fin k) (_ : x'<y') (he' : w x'=w y') (hgap : x'.val+g<y'.val) :
      w ⟨x'.val+g,hgap.trans y'.isLt⟩=w x' := (hlo _ _).mpr
    (interpolate_hash expand readDigit u hg base kern x' y' (hfit x') hgap.le (vel x' y' he'))
  have ub (i : Fin t) : |u i| ≤ (B:ℤ) := by
    have zl (j : Fin k) : 0 ≤ z j i ∧ z j i < (B:ℤ) :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ hB)⟩
    have bound : |dz i| ≤ (B:ℤ) := by have := zl x; have := zl y; apply abs_le.mpr; dsimp [dz]; omega
    have h := congrArg abs (hu i)
    simp only [abs_mul,abs_of_pos hG,abs_of_pos hr] at h
    exact le_of_mul_le_mul_left (a:=r) (h.ge.trans (mul_le_mul hGr bound (abs_nonneg _) hr.le)) hr
  let m : ℤ := ∑ i, u i^2
  have hm : 0 < m := by
    by_contra! hm
    have hz (i : Fin t) : u i = 0 := by
      have e : u i^2 ≤ m := single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)
      nlinarith only [e,hm,sq_nonneg (u i)]
    simp only [hz,mul_zero,sum_const_zero] at base
    exact (mul_pos (Int.natCast_pos.mpr hg) (Int.natCast_pos.mpr hd)).ne' base
  have hmle : m ≤ ((t*B^2 : ℕ) : ℤ) := calc
    m ≤ ∑ _i : Fin t, (B:ℤ)^2 := sum_le_sum (fun i _ => by
      calc u i ^ 2 = |u i|^2 := (sq_abs _).symm
           _ ≤ (B:ℤ)^2 := pow_le_pow_left₀ (abs_nonneg _) (ub i) 2)
    _ = _ := by simp
  let M : Fin (t*B^2+1) := ⟨m.toNat, by omega⟩
  have heq : (M.val : ℤ) = m := Int.toNat_of_nonneg hm.le
  refine ⟨M,by dsimp [M]; omega,isRow_of_fibers w v z u hg heq ?_ dvdGap (fun j l _ => vel j l) cont⟩
  intro j
  rw [hv j,energy]
  dsimp only [z]
  exact_mod_cast (Fin.sum_univ_eq_sum_range (fun i => digit B (a+j.val*d) i ^ 2) t).symm

end PC
