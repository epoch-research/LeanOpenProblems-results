import FormalConjecturesUtil

/-! # Trimming a nearly extremal incidence quotient and estimating its missing joins

All pair counts are ordered. The two sorts may be different types. The estimates
use an elementary second-moment identity and do not assume a bound on maximum
degree for the initial relation. -/

open Finset Function
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos713.QuotTrim
noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Indicator, as a natural number. -/
def ind (p : Prop) : ℕ := if p then 1 else 0

def deg (R : U → V → Prop) (u : U) := #(univ.filter fun y => R u y)
def cd (R : U → V → Prop) (u w : U) := #(univ.filter fun y => R u y ∧ R w y)
def flags (R : U → V → Prop) := ∑ u, deg R u
/-- Mass on non-diagonal ordered pairs with multiple joins. -/
def multi (R : U → V → Prop) := ∑ u, ∑ w, if u ≠ w ∧ 1 < cd R u w then cd R u w else 0
/-- Count of all non-clean pairs, including diagonal and holes. -/
def badCount (R : U → V → Prop) := ∑ u, ∑ w, ind (u = w ∨ cd R u w ≠ 1)
/-- Mass of non-clean pairs, including the diagonal. -/
def badMass (R : U → V → Prop) := ∑ u, ∑ w, if u = w ∨ cd R u w ≠ 1 then cd R u w else 0

lemma deg_eq (R : U → V → Prop) (u : U) : deg R u = ∑ y, ind (R u y) := by
  simp [deg, ind, sum_boole]
lemma cd_eq (R : U → V → Prop) (u w : U) : cd R u w = ∑ y, ind (R u y) * ind (R w y) := by
  calc
    _ = ∑ y, if R u y ∧ R w y then 1 else 0 := by
      simpa only [cd, Nat.cast_id] using (sum_boole (R := ℕ) (fun y ↦ R u y ∧ R w y) univ).symm
    _ = _ := ?_
  refine sum_congr rfl fun y _ => ?_
  by_cases h : R u y <;> simp [ind, h]
lemma cd_self (R : U → V → Prop) (u : U) : cd R u u = deg R u := by simp [cd, deg]
lemma flags_swap (R : U → V → Prop) : flags (swap R) = flags R := by
  simp only [flags, deg_eq, swap]; exact sum_comm
lemma wedge (R : U → V → Prop) : (∑ u, ∑ v, cd R u v) = ∑ y, deg (swap R) y ^ 2 := by
  simp only [cd_eq, deg_eq, swap, sq, sum_mul, mul_sum]
  calc
    _ = ∑ u : U, ∑ y : V, ∑ v : U, ind (R u y) * ind (R v y) := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ y : V, ∑ x : U, ∑ v : U, ind (R x y) * ind (R v y) := sum_comm
    _ = _ := by simp only [mul_comm]
lemma badMass_eq (R : U → V → Prop) : badMass R = flags R + multi R := by
  classical
  have loc (u w : U) : (if u = w ∨ cd R u w ≠ 1 then cd R u w else 0) =
      (if u = w then deg R w else 0) + (if u ≠ w ∧ 1 < cd R u w then cd R u w else 0) := by
    by_cases h : u = w
    · subst w; simp [cd_self]
    · simp only [h, false_or, ne_eq, not_false_eq_true, true_and, if_false, zero_add]
      split_ifs <;> omega
  simp only [badMass, loc, sum_add_distrib, sum_ite_eq, mem_univ, if_true, flags, multi]
lemma badCount_wedge (R : U → V → Prop) :
    badCount R + (∑ y, deg (swap R) y ^ 2) = Fintype.card U ^ 2 + badMass R := by
  rw [← wedge]
  have hc (u w : U) : ind (u = w ∨ cd R u w ≠ 1) + cd R u w =
      1 + (if u = w ∨ cd R u w ≠ 1 then cd R u w else 0) := by
    dsimp [ind]; split_ifs with h
    · rfl
    · push Not at h; rw [h.2]
  simp only [badCount, ← sum_add_distrib]
  simp only [hc, sum_add_distrib, badMass, sum_const, card_univ, nsmul_eq_mul, mul_one, sq, Nat.cast_id]
lemma wedge_le (R : U → V → Prop) : (∑ y, deg (swap R) y ^ 2) ≤
    Fintype.card U ^ 2 + (flags R + multi R) := by
  rw [← badMass_eq, ← badCount_wedge]; omega
lemma flags_le_product (R : U → V → Prop) : flags R ≤ Fintype.card U * Fintype.card V := by
  calc
    _ ≤ ∑ _ : U, Fintype.card V := sum_le_sum fun _ _ => card_le_univ _
    _ = _ := by simp
lemma flags_young (R : U → V → Prop) (t : ℝ) :
    2*t*(flags R:ℝ) ≤ (∑ u, (deg R u : ℝ)^2) + (Fintype.card U : ℝ)*t^2 := by
  have h (u : U) (_ : u ∈ (univ : Finset U)) : 2*t*(deg R u:ℝ) ≤ (deg R u:ℝ)^2 + t^2 := by
    nlinarith [sq_nonneg ((deg R u:ℝ)-t)]
  simpa [sum_add_distrib, ← mul_sum, flags] using (sum_le_sum h)

lemma deg_mono {R S : U → V → Prop} (h : ∀ u v, S u v → R u v) (u : U) : deg S u ≤ deg R u := by
  apply card_le_card
  exact fun y hy ↦ mem_filter.mpr ⟨mem_univ y, h _ _ (mem_filter.mp hy).2⟩
lemma cd_mono {R S : U → V → Prop} (h : ∀ u v, S u v → R u v) (u w : U) : cd S u w ≤ cd R u w := by
  apply card_le_card
  exact fun y hy ↦ mem_filter.mpr ⟨mem_univ y, h _ _ (mem_filter.mp hy).2.1, h _ _ (mem_filter.mp hy).2.2⟩
lemma multi_mono {R S : U → V → Prop} (h : ∀ u v, S u v → R u v) : multi S ≤ multi R := by
  refine sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ ?_
  have hw := cd_mono h u w
  by_cases hsw : u ≠ w ∧ 1 < cd S u w
  · simp [hsw, show u ≠ w ∧ 1 < cd R u w from ⟨hsw.1, hsw.2.trans_le hw⟩, hw]
  · simp [hsw]

/-- An upper bound for the total number of flags, when multi-wedges are bounded. -/
lemma flags_upper {n : ℕ} {R : U → V → Prop} (hU : Fintype.card U = n)
    (hV : Fintype.card V = n) (hm : multi R ≤ n^2) : (flags R : ℝ) ≤ 2*n*Real.sqrt n := by
  have heU := flags_le_product R
  rw [hU, hV] at heU
  have hs := wedge_le R
  have hC := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := deg (swap R))
  change flags (swap R) ^ 2 ≤ _ at hC
  rw [flags_swap, card_univ, hV] at hC
  rw [hU] at hs
  have h3 : flags R ^ 2 ≤ n * (3*n^2) := hC.trans (Nat.mul_le_mul_left n (by nlinarith only [hs, heU, hm]))
  have h3' : (flags R : ℝ)^2 ≤ n * (3*(n:ℝ)^2) := by exact_mod_cast h3
  have hq := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have hpq : 0 ≤ 2*(n:ℝ)*Real.sqrt n := by positivity
  have hpq' : (2*(n:ℝ)*Real.sqrt n)^2 = 4*(n:ℝ)^3 := by rw [mul_pow, hq]; ring
  nlinarith [hpq', pow_nonneg (show 0 ≤ (n:ℝ) by positivity) 3]

/-- Counting the flags lost by deleting rows where the degree exceeds `D`. -/
def cutMass (R : U → V → Prop) (D : ℝ) := ∑ u, if D < (deg R u:ℝ) then deg R u else 0

/-- Trim both sorts, retaining their vertex sets. -/
def trim (R : U → V → Prop) (D : ℝ) (u : U) (v : V) : Prop :=
    R u v ∧ (deg R u:ℝ) ≤ D ∧ (deg (swap R) v:ℝ) ≤ D
lemma trim_le (R : U → V → Prop) (D : ℝ) : ∀ u v, trim R D u v → R u v := fun _ _ h ↦ h.1
lemma swap_trim (R : U → V → Prop) (D : ℝ) : swap (trim R D) = trim (swap R) D := by
  ext v u; change (R u v ∧ _ ∧ _) ↔ (R u v ∧ _ ∧ _); exact and_congr_right fun _ => and_comm
lemma trim_deg_le (R : U → V → Prop) (D : ℝ) (hD : 0 ≤ D) (u : U) : (deg (trim R D) u:ℝ) ≤ D := by
  by_cases h : (deg R u:ℝ) ≤ D
  · exact (show (deg (trim R D) u:ℝ) ≤ deg R u by exact_mod_cast deg_mono (trim_le R D) u).trans h
  · have hz : deg (trim R D) u = 0 := by
      rw [deg_eq]; simp [trim, h, ind]
    simpa [hz] using hD

lemma flags_loss (R : U → V → Prop) (D : ℝ) :
    flags R ≤ flags (trim R D) + cutMass R D + cutMass (swap R) D := by
  classical
  let f (u : U) (v : V) := if D < (deg R u : ℝ) then ind (R u v) else 0
  let g (u : U) (v : V) := if D < (deg (swap R) v : ℝ) then ind (R u v) else 0
  have cell (u v) : ind (R u v) ≤ ind (trim R D u v) + f u v + g u v := by
    by_cases hu : (deg R u : ℝ) ≤ D <;> by_cases hv : (deg (swap R) v : ℝ) ≤ D <;>
      by_cases h : R u v <;> simp [f, g, trim, ind, hu, hv, h, not_lt_of_ge, lt_of_not_ge]
  calc
    flags R = ∑ u, ∑ v, ind (R u v) := by simp only [flags, deg_eq]
    _ ≤ ∑ u, ∑ v, (ind (trim R D u v) + f u v + g u v) :=
      sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ cell _ _
    _ = flags (trim R D) + cutMass R D + ∑ v, ∑ u, g u v := by
      simp only [sum_add_distrib, flags, cutMass, f, ← deg_eq, sum_ite_irrel, sum_const_zero]; rw [sum_comm (f:=g)]
    _ = _ := by simp only [g, cutMass, sum_ite_irrel, sum_const_zero, deg_eq, swap]

lemma cutMass_var (R : U → V → Prop) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) :
    δ^2*q*(cutMass R ((1+δ)*q):ℝ) ≤ (1+δ)*∑ u, ((deg R u:ℝ)-q)^2 := by
  have hpos : 0 ≤ 1+δ := by linarith
  simp only [cutMass, Nat.cast_sum, mul_sum, Nat.cast_ite, Nat.cast_zero]
  refine sum_le_sum fun u _ ↦ ?_
  split_ifs with h
  · have ha : δ*q ≤ (deg R u:ℝ)-q := by linarith
    have hb : δ*(deg R u:ℝ) ≤ (1+δ)*((deg R u:ℝ)-q) := by linarith
    have hp : 0 ≤ (deg R u:ℝ)-q := (mul_nonneg hδ hq).trans ha
    nlinarith only [mul_le_mul ha hb (mul_nonneg hδ (Nat.cast_nonneg _)) hp]
  · rw [mul_zero]; positivity

/-- The initial density and tail bound force concentration about `sqrt n` in L². -/
lemma variance {n : ℕ} {R : U → V → Prop} (hU : Fintype.card U = n)
    (hV : Fintype.card V = n) {q θ ρ : ℝ} (hq : 0 < q) (hqn : q^2 = n)
    (he : (1-θ)*n*q ≤ flags R) (hupper : (flags R:ℝ) ≤ 2*n*q)
    (hm : (multi (swap R):ℝ) ≤ ρ*n^2) :
    (∑ u, ((deg R u:ℝ)-q)^2) ≤ (ρ+2*θ+2/q)*n^2 := by
  have hs := wedge_le (swap R)
  rw [hV, flags_swap] at hs
  have hs' : (∑ u, (deg R u:ℝ)^2) ≤ (n:ℝ)^2 + ((flags R:ℝ) + (multi (swap R):ℝ)) := by
    exact_mod_cast hs
  have hvar : (∑ u, ((deg R u:ℝ)-q)^2) =
      (∑ u, (deg R u:ℝ)^2) - 2*q*flags R + (n:ℝ)*q^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, hU, nsmul_eq_mul]
    rw [flags, Nat.cast_sum, mul_sum]; congr 2
    apply sum_congr rfl; intros; ring
  rw [hvar]
  have hqn₁ : 2/q * (n:ℝ)^2 = 2*n*q := by rw [← hqn]; field_simp
  have hqe := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*q by positivity)
  rw [show 2*q*((1-θ)*n*q) = 2*(1-θ)*n*q^2 by ring, hqn] at hqe
  rw [hqn]
  nlinarith only [hs', hm, hupper, hqn₁, hqe, hqn]

/-- Normalized density loss after deleting both exceptional degree tails. -/
def err (q θ ρ δ : ℝ) := θ + 4*(ρ+2*θ+2/q)/δ^2

lemma trim_density {n : ℕ} {R : U → V → Prop} (hU : Fintype.card U = n)
    (hV : Fintype.card V = n) {q θ ρ δ : ℝ} (hq : 0 < q) (hqn : q^2 = n)
    (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : (1-θ)*n*q ≤ flags R) (hm : (multi R:ℝ) ≤ ρ*n^2)
    (hm' : (multi (swap R):ℝ) ≤ ρ*n^2) :
    (1-err q θ ρ δ)*n*q ≤ flags (trim R ((1+δ)*q)) := by
  let B := ρ+2*θ+2/q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmn : (multi R:ℝ) ≤ (n:ℝ)^2 :=
    hm.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ' (sq_nonneg (n:ℝ)))
  have hqu : q = Real.sqrt n := by rw [← hqn, Real.sqrt_sq hq.le]
  have hupper : (flags R : ℝ) ≤ 2*n*q := by
    rw [hqu]; apply flags_upper hU hV; exact_mod_cast hmn
  have hvar := variance hU hV hq hqn he hupper hm'
  have hes : (1-θ)*n*q ≤ flags (swap R) := by rwa [flags_swap]
  have hus : (flags (swap R):ℝ) ≤ 2*n*q := by rwa [flags_swap]
  have hvar' := variance hV hU hq hqn hes hus hm
  have line {a v : ℝ} (h : δ^2*q*a ≤ (1+δ)*v) (hv : v ≤ B*n^2) :
      a ≤ (2*B/δ^2)*n*q := by
    apply le_of_mul_le_mul_left (a := δ^2*q) _ (by positivity)
    calc
      _ ≤ (1+δ)*v := h
      _ ≤ (1+δ)*(B*n^2) := mul_le_mul_of_nonneg_left hv (by linarith)
      _ ≤ 2*(B*n^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ^2*q*((2*B/δ^2)*n*q) := by rw [← hqn]; field_simp
  have h1 := line (cutMass_var R hq.le hδ.le) hvar
  have h2 := line (cutMass_var (swap R) hq.le hδ.le) hvar'
  have hlos := flags_loss R ((1+δ)*q)
  have hl : (flags R:ℝ) ≤ (flags (trim R ((1+δ)*q)):ℝ) +
      (cutMass R ((1+δ)*q):ℝ) + (cutMass (swap R) ((1+δ)*q):ℝ) := by exact_mod_cast hlos
  change (1-(θ+4*B/δ^2))*n*q ≤ _
  calc
    _ = (1-θ)*n*q - (2*B/δ^2*n*q) - (2*B/δ^2*n*q) := by ring
    _ ≤ _ := by linarith only [he, hl, h1, h2]

lemma bad_bounds {n : ℕ} {R : U → V → Prop} (hU : Fintype.card U = n)
    (hV : Fintype.card V = n) {q θ ρ : ℝ} (hq : 0 < q) (hqn : q^2 = n)
    (he : (1-θ)*n*q ≤ flags R) (hupper : (flags R:ℝ) ≤ 2*n*q) (hm : (multi R:ℝ) ≤ ρ*n^2) :
    (badCount R:ℝ) ≤ (2*θ+ρ+2/q)*n^2 ∧ (badMass R:ℝ) ≤ (ρ+2/q)*n^2 := by
  have hnq : 2/q * (n:ℝ)^2 = 2*n*q := by rw [← hqn]; field_simp
  have hhb : (badMass R:ℝ) ≤ (ρ+2/q)*n^2 := by
    rw [badMass_eq, Nat.cast_add]; linarith only [hm, hupper, hnq]
  have hw := badCount_wedge R
  rw [hU] at hw
  have hw' : (badCount R:ℝ) + (∑ y, (deg (swap R) y:ℝ)^2) = (n:ℝ)^2 + (badMass R:ℝ) := by exact_mod_cast hw
  have hL := flags_young (swap R) q
  rw [hV,flags_swap, hqn] at hL
  have hqe := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*q by positivity)
  rw [show 2*q*((1-θ)*n*q) = 2*(1-θ)*n*q^2 by ring, hqn] at hqe
  exact ⟨by linarith only [hw', hL, hqe, hhb], hhb⟩

/-- Package for the nearly full Latin-table extraction. With `q=sqrt n`, both
orientations of the retained quotient have small bad-pair count and bad-pair mass,
including the diagonals, and every degree is at most `(1+δ)*q`. -/
theorem near_frame_input {n : ℕ} {R : U → V → Prop} (hU : Fintype.card U = n)
    (hV : Fintype.card V = n) {q θ ρ δ : ℝ} (hq : 0 < q) (hqn : q^2 = n)
    (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : (1-θ)*n*q ≤ flags R) (hm : (multi R:ℝ) ≤ ρ*n^2)
    (hm' : (multi (swap R):ℝ) ≤ ρ*n^2) :
    let D := (1+δ)*q
    let S := trim R D
    let l := err q θ ρ δ
    (∀ u v, S u v → R u v) ∧ (1-l)*n*q ≤ flags S ∧
    (∀ u, (deg S u:ℝ) ≤ D) ∧ (∀ v, (deg (swap S) v:ℝ) ≤ D) ∧
    ((badCount S:ℝ) ≤ (2*l+ρ+2/q)*n^2 ∧ (badMass S:ℝ) ≤ (ρ+2/q)*n^2) ∧
    ((badCount (swap S):ℝ) ≤ (2*l+ρ+2/q)*n^2 ∧ (badMass (swap S):ℝ) ≤ (ρ+2/q)*n^2) := by
  intro D S l
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS : ∀ u v, S u v → R u v := trim_le R D
  have hSs : ∀ v u, swap S v u → swap R v u := fun v u ↦ hS u v
  have he' := trim_density hU hV hq hqn hθ hρ hρ' hδ hδ' he hm hm'
  change (1-l)*n*q ≤ flags S at he'
  have hdir (v) : (deg (swap S) v:ℝ) ≤ D := by dsimp [S]; rw [swap_trim]; exact trim_deg_le _ D hD v
  have hmo : (multi S:ℝ) ≤ ρ*n^2 := le_trans (by exact_mod_cast multi_mono hS) hm
  have hmot : (multi (swap S):ℝ) ≤ ρ*n^2 := le_trans (by exact_mod_cast multi_mono hSs) hm'
  have htop : (flags S:ℝ) ≤ 2*n*q := by
    calc
      _ ≤ ∑ _ : U, D := by rw [flags, Nat.cast_sum]; exact sum_le_sum fun u _ ↦ trim_deg_le _ _ hD u
      _ = n*D := by simp [hU]
      _ ≤ 2*n*q := by dsimp [D]; nlinarith only [mul_nonneg (sub_nonneg.mpr hδ') (mul_nonneg (Nat.cast_nonneg n) hq.le)]
  refine ⟨hS, he', trim_deg_le _ D hD, hdir, bad_bounds hU hV hq hqn he' htop hmo, ?_⟩
  apply bad_bounds hV hU hq hqn _ _ hmot <;> rwa [flags_swap]

end
end Erdos713.QuotTrim

#print axioms Erdos713.QuotTrim.near_frame_input
