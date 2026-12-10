import FormalConjecturesUtil

/-! # Localization of periodic pair densities

Comparison of a weighted sum on an interval with a locally almost constant
weight, provided that the unweighted mass is approximately correct on full
periods.  The weight on the modeled count may differ from the desired weight
(e.g. it may have been rounded to the start of a large digit cell).
-/

namespace Erdos66.PeriodWeight

open Finset

/-- The mass in a complete period is invariant under changing its left endpoint. -/
lemma sum_period {q : ℕ} (hq : 0 < q) {U : ℕ → ℝ} (hp : Function.Periodic U q) (a : ℕ) :
    (∑ i ∈ Ico a (a+q), U i) = ∑ i ∈ range q, U i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+q = a+q+1 by omega, sum_Ico_succ_top (by omega), ← ih,
      sum_eq_sum_Ico_succ_bot (show a<a+q by omega) U, hp a, add_comm]

/-- Relative error for a single complete cell, allowing different left and
right weights `v` and `w`.  Only the total mass of `U` and the local oscillation
of the weights enter the estimate. -/
lemma complete_cell {ι : Type*} (s : Finset ι) (U v w : ι → ℝ) {d e : ℝ}
    (hU : ∀ i ∈ s, 0 ≤ U i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (he : 0 ≤ e) (hP : |(∑ i ∈ s, U i) - (s.card : ℝ)| ≤ d*s.card)
    (hV : ∀ i ∈ s, ∀ j ∈ s, |v i-w j| ≤ e*w j) :
    |(∑ i ∈ s, U i*v i) - (∑ i ∈ s, w i)| ≤ (d + (1+d)*e)*(∑ i ∈ s, w i) := by
  by_cases hne : s.Nonempty
  · let S : ℝ := s.card
    let G : ℝ := ∑ j ∈ s, w j
    let R : ℝ := ∑ i ∈ s, U i
    let M : ℝ := ∑ i ∈ s, U i*v i
    have hs : 0 < S := by dsimp [S]; exact_mod_cast card_pos.mpr hne
    have hg : 0 ≤ G := sum_nonneg hw
    have hmass : |R-S| ≤ d*S := hP
    have hr : R ≤ (1+d)*S := by linarith [(abs_le.mp hmass).2]
    have hi (i : ι) (hs' : i∈s) : |S*v i - G| ≤ e*G := by
      have hv := (abs_sum_le_sum_abs (fun j ↦ v i-w j) s).trans
        (sum_le_sum (fun j hj ↦ hV i hs' j hj))
      simpa [sum_sub_distrib, S, G, ← mul_sum] using hv
    have herr : |S*M-R*G| ≤ R*(e*G) := by
      have h := (abs_sum_le_sum_abs (fun i ↦ U i*(S*v i-G)) s).trans (sum_le_sum
        (fun i hi' ↦ show |U i*(S*v i-G)| ≤ U i*(e*G) from by
          rw [abs_mul, abs_of_nonneg (hU _ hi')]
          exact mul_le_mul_of_nonneg_left (hi _ hi') (hU _ hi')))
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
      have hsm : S*M = ∑ i ∈ s, U i*(S*v i) := by
        dsimp only [M]; rw [mul_sum]; apply sum_congr rfl
        intro i hi'; ring
      rw [hsm]; exact h
    have htt : |S*(M-G)| ≤ S*((d+(1+d)*e)*G) := calc
      _ = |(S*M-R*G) + (R-S)*G| := by ring_nf
      _ ≤ |S*M-R*G| + |(R-S)*G| := abs_add_le ..
      _ ≤ R*(e*G) + d*S*G := by
        rw [abs_mul, abs_of_nonneg hg]; gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg he hg)]
    rw [abs_mul, abs_of_pos hs] at htt
    exact (le_of_mul_le_mul_left htt hs)
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Estimate weighted mass on an interval of arbitrary length.  Every complete
period only costs relative error; the two truncated ends collectively cost
at most a constant times one period length times the supremum of `w`. -/
lemma interval {q : ℕ} (hq : 0<q) (U v w : ℕ → ℝ) {d e T : ℝ}
    (hU : ∀ i, 0 ≤ U i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hT : 0 ≤ T)
    (hP : ∀ a, |(∑ i ∈ Ico a (a+q), U i) - (q:ℝ)| ≤ d*q)
    (a b : ℕ) (hW : ∀ i∈Ico a b, w i ≤ T)
    (hV : ∀ i∈Ico a b, ∀ j∈Ico a b, (i ≤ j+q) → (j ≤ i+q) → |v i-w j| ≤ e*w j) :
    |(∑ i ∈ Ico a b, U i*v i) - (∑ i ∈ Ico a b, w i)| ≤ (d+(1+d)*e)*(∑ i ∈ Ico a b, w i) + (1+d)*(1+e)*q*T := by
  let E := d+(1+d)*e
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let C := (1+d)*(1+e)*q*T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_cases hab : a ≤ b
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction l using Nat.strong_induction_on generalizing a with
    | h l ih =>
      change _ ≤ E*(∑ i∈Ico a (a+l), w i) + C
      by_cases hl : q ≤ l
      · have sub1 : Ico a (a+q) ⊆ Ico a (a+l) := Ico_subset_Ico le_rfl (by omega)
        have sub2 : Ico (a+q) (a+l) ⊆ Ico a (a+l) := Ico_subset_Ico (by omega) le_rfl
        have hcard : (Ico a (a+q)).card=q := by simp
        have H₁ := complete_cell (Ico a (a+q)) U v w (d:=d) (e:=e)
          (fun i _ ↦ hU i) (fun i _ ↦ hw i) he (by rw [hcard]; exact hP a)
          (fun i hi j hj ↦ hV i (sub1 hi) j (sub1 hj) (by have := mem_Ico.mp hi; have := mem_Ico.mp hj; omega) (by have := mem_Ico.mp hi; have := mem_Ico.mp hj; omega))
        have heq : a+q+(l-q)=a+l := by omega
        have H₂ := ih (l-q) (by omega) (a+q) (by rw [heq]; exact fun i hi ↦ hW i (sub2 hi))
          (by rw [heq]; exact fun i hi j hj ↦ hV i (sub2 hi) j (sub2 hj))
        rw [heq] at H₂
        rw [← sum_Ico_consecutive (fun i ↦ U i*v i) (by omega : a ≤ a+q) (by omega : a+q ≤ a+l),
          ← sum_Ico_consecutive w (by omega : a ≤ a+q) (by omega : a+q ≤ a+l)]
        rw [show ∀ x y z t : ℝ, x+y-(z+t)=(x-z)+(y-t) by intros; ring]
        apply (abs_add_le ..).trans
        dsimp [E, C] at *; linarith
      · let I := Ico a (a+l)
        have sub : I ⊆ Ico a (a+q) := Ico_subset_Ico le_rfl (by omega)
        have hud : ∑ i∈I, U i ≤ (1+d)*q := by
          refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ hU i)).trans ?_
          linarith [(abs_le.mp (hP a)).2]
        have hvc (i : ℕ) (hi : i∈I) : v i ≤ (1+e)*T := calc
          _ ≤ (1+e)*w i := by linarith [(abs_le.mp (hV i hi i hi (by omega) (by omega))).2]
          _ ≤ _ := by gcongr; exact hW i hi
        have hudv : ∑ i∈I, U i*v i ≤ C := calc
          _ ≤ ∑ i∈I, U i*((1+e)*T) := sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hvc i hi) (hU i))
          _ = (∑ i∈I, U i)*((1+e)*T) := (sum_mul ..).symm
          _ ≤ ((1+d)*q)*((1+e)*T) := mul_le_mul_of_nonneg_right hud (by positivity)
          _ = C := by dsimp [C]; ring
        have hwc : ∑ i∈I, w i ≤ C := calc
          _ ≤ ∑ _i∈I, T := sum_le_sum hW
          _ = (l:ℝ)*T := by simp [I]
          _ ≤ (q:ℝ)*T := by gcongr; exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hl))
          _ ≤ C := by dsimp [C]; gcongr; nlinarith [mul_nonneg hd he]
        have hu0 := sum_nonneg (s:=I) (fun i _ ↦ mul_nonneg (hU i) (hv i))
        have hw0 := sum_nonneg (s:=I) (fun i _ ↦ hw i)
        change |(∑ i∈I, U i*v i) - ∑ i∈I, w i| ≤ E*(∑ i∈I, w i) + C
        exact (abs_le.mpr (by constructor <;> linarith)).trans (le_add_of_nonneg_left (mul_nonneg hE hw0))
  · simp [Ico_eq_empty_of_le (by omega : b ≤ a), hC, C]

/-- The part of an arcsine-style inclusion probability used here. -/
noncomputable def shape (B : ℕ → ℝ) (m : ℕ) : ℝ := B m * Real.sqrt (Real.log m)

lemma shape_nonneg {B : ℕ → ℝ} (hB : ∀ t, 0 ≤ B t) (m : ℕ) : 0 ≤ shape B m :=
  mul_nonneg (hB m) (Real.sqrt_nonneg _)

/-- For the central-binomial density, monotonicity of `B` and of `n * B n`
(in opposite directions) bound its variation on every short relative interval. -/
lemma shape_compare {B : ℕ → ℝ} (hB : ∀ t, 0 ≤ B t) (hb : Antitone B)
    (ht : Monotone (fun i : ℕ ↦ (i:ℝ)*B i))
    {a b : ℕ} (ha : 3 ≤ a) (hc : 3 ≤ b) {r : ℝ} (hr : 1 ≤ r)
    (har : (a:ℝ) ≤ r*b) (hbr : (b:ℝ) ≤ r*a) : shape B a ≤ r*shape B b := by
  have ha0 : (0:ℝ)<a := by exact_mod_cast (by omega : 0<a)
  have hb0 : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hr0 := zero_le_one.trans hr
  rcases le_total a b with hab|hba
  · have hbnd : B a ≤ r * B b := by
      apply le_of_mul_le_mul_left (a:= (a:ℝ)) _ ha0
      change (a:ℝ)*B a ≤ (a:ℝ)*(r*B b)
      have H : (a:ℝ)*B a ≤ (b:ℝ)*B b := ht hab
      nlinarith [mul_le_mul_of_nonneg_right hbr (hB b)]
    have hlog := Real.sqrt_le_sqrt (Real.log_le_log ha0 (Nat.cast_le.mpr hab))
    dsimp [shape]; calc
      _ ≤ (r*B b)*Real.sqrt (Real.log b) := mul_le_mul hbnd hlog (Real.sqrt_nonneg _) (mul_nonneg hr0 (hB b))
      _ = _ := by ring
  · have H := Real.log_div_self_antitoneOn (a:= (b:ℝ)) (b:= (a:ℝ))
        (show (b:ℝ)∈Set.Ici (Real.exp 1) from by have h := Real.exp_one_lt_d9; exact le_trans (by linarith : Real.exp 1 ≤ 3) (by exact_mod_cast hc))
        (show (a:ℝ)∈Set.Ici (Real.exp 1) from by have h := Real.exp_one_lt_d9; exact le_trans (by linarith : Real.exp 1 ≤ 3) (by exact_mod_cast ha))
        (Nat.cast_le.mpr hba)
    have hlg : Real.log a ≤ r * Real.log b := by
      have H' := (div_le_div_iff₀ ha0 hb0).mp H
      nlinarith [mul_le_mul_of_nonneg_right har hlb]
    have hsq : Real.sqrt (Real.log a) ≤ r * Real.sqrt (Real.log b) := by
      have h0 := Real.sqrt_nonneg (Real.log a)
      have h0' := mul_nonneg hr0 (Real.sqrt_nonneg (Real.log b))
      apply le_of_sq_le_sq _ h0'
      rw [mul_pow, Real.sq_sqrt hla, Real.sq_sqrt hlb]
      exact hlg.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)] : r ≤ r^2) hlb)
    dsimp [shape]; calc
      _ ≤ B b*(r*Real.sqrt (Real.log b)) := mul_le_mul (hb hba) hsq (Real.sqrt_nonneg _) (hB b)
      _ = _ := by ring

private lemma nat_ratio {u v A q : ℕ} (hA : 0<A) (hmin : A ≤ v) (hclose : u ≤ v+q) :
    (u:ℝ) ≤ (1+(q:ℝ)/A)*v := by
  have Apos : 0<(A:ℝ) := by exact_mod_cast hA
  have clos : (u:ℝ) ≤ (v:ℝ)+(q:ℝ) := by exact_mod_cast hclose
  have rat : (q:ℝ)/A * A = q := div_mul_cancel₀ _ Apos.ne'
  nlinarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hmin : (A:ℝ) ≤ v)
    (div_nonneg (Nat.cast_nonneg q) Apos.le)]

lemma shape_near {B : ℕ → ℝ} (hB : ∀ t, 0 ≤ B t) (hb : Antitone B)
    (ht : Monotone (fun i : ℕ ↦ (i:ℝ)*B i)) {u v A q : ℕ} (hA : 3 ≤ A)
    (hu : A ≤ u) (hv : A ≤ v) (h₁ : u ≤ v+q) (h₂ : v ≤ u+q) :
    shape B u ≤ (1+(q:ℝ)/A)*shape B v :=
  shape_compare hB hb ht (hA.trans hu) (hA.trans hv) (le_add_of_nonneg_right (by positivity))
    (nat_ratio (by omega) hv h₁) (nat_ratio (by omega) hu h₂)

private lemma abs_compare {x y K : ℝ} (_hy : 0 ≤ y) (hK : 1 ≤ K) (h₁ : x ≤ K*y) (h₂ : y ≤ K*x) :
    |x-y| ≤ (K-1)*y := by
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    nlinarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hK)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith

/-- Bound a product of the two target weights using just a square-root upper
bound on `B` and a lower cutoff for each summand. -/
lemma shape_product_le {B : ℕ → ℝ} (hB : ∀t, 0 ≤ B t)
    (hbnd : ∀ t, B t*Real.sqrt t ≤ 1) {u v A n : ℕ} (hA : 0<A)
    (hu : A ≤ u) (hv : A ≤ v) (hun : u ≤ n) (hvn : v ≤ n) :
    shape B u * shape B v ≤ Real.log n / A := by
  have H (x : ℕ) (hAx : A ≤ x) (hxn : x ≤ n) : shape B x * Real.sqrt A ≤ Real.sqrt (Real.log n) := by
    have hA' : Real.sqrt A ≤ Real.sqrt x := Real.sqrt_le_sqrt (Nat.cast_le.mpr hAx)
    have hB' : B x*Real.sqrt A ≤ 1 :=
      (mul_le_mul_of_nonneg_left hA' (hB x)).trans (hbnd x)
    have hx' : 0<(x:ℝ) := by exact_mod_cast (by omega : 0<x)
    have hl := Real.sqrt_le_sqrt (Real.log_le_log hx' (Nat.cast_le.mpr hxn))
    calc shape B x*Real.sqrt A = B x*Real.sqrt A*Real.sqrt (Real.log x) := by dsimp [shape]; ring
         _ ≤ 1*Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_right hB' (Real.sqrt_nonneg _)
         _ ≤ _ := by simpa using hl
  have hu' := H _ hu hun
  have hv' := H _ hv hvn
  have H' := mul_le_mul hu' hv' (mul_nonneg (shape_nonneg hB _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← sq, Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))] at H'
  have ha := Real.sq_sqrt (Nat.cast_nonneg A)
  apply (le_div_iff₀ (by exact_mod_cast hA : 0<(A:ℝ))).mpr
  calc _ = (shape B u * Real.sqrt A)*(shape B v * Real.sqrt A) := by linear_combination -(shape B u * shape B v)*ha
       _ ≤ _ := H'

private lemma rounded {x p q : ℕ} (hp : 0<p) (hpq : p ≤ q) :
    x / p * p ≤ x ∧ x ≤ x / p * p + q := by
  have h := Nat.mod_add_div x p; rw [mul_comm p] at h
  have h' := Nat.mod_lt x hp
  omega

/-- Weighted estimate on one pair of magnitude ranges.  The support shape
`U` is the product of the two *normalized* untrimmed digit indicators and its
complete-period sums are assumed within `d*q` of `q`. `p₁`, `p₂` are the
periods used in rounding the marginal activation weights. -/
theorem interval_rounded_convolution
    {B : ℕ → ℝ} (hB : ∀ t, 0 ≤ B t) (hb : Antitone B)
    (ht : Monotone (fun i : ℕ ↦ (i:ℝ)*B i)) (hbnd : ∀ t, B t*Real.sqrt t ≤ 1)
    {n a b q p₁ p₂ A : ℕ} (hA : 3 ≤ A) (hp₁ : 0<p₁) (hp₂ : 0<p₂)
    (hpq₁ : p₁ ≤ q) (hpq₂ : p₂ ≤ q) (hI : ∀ i∈Ico a b, (A+q ≤ i) ∧ (A+q ≤ n-i))
    (U : ℕ → ℝ) (hU : ∀ i, 0 ≤ U i) (hper : Function.Periodic U q) {d : ℝ} (hd : 0 ≤ d)
    (hP : |(∑ i ∈ range q, U i)-(q:ℝ)| ≤ d*q) :
    let g := fun i ↦ shape B i*shape B (n-i)
    let r := (1+(2*q:ℕ)/ (A:ℝ))^2
    |(∑ i∈Ico a b, U i*(shape B (i / p₁ * p₁)*shape B ((n-i) / p₂ * p₂))) - ∑ i∈Ico a b, g i| ≤ (d+(1+d)*(r-1))*(∑ i∈Ico a b, g i) + (1+d)*r*q*(Real.log n/A) := by
  intro g r
  let v := fun i ↦ shape B (i/p₁*p₁)*shape B ((n-i)/p₂*p₂)
  have hg : ∀i, 0 ≤ g i := fun i ↦ mul_nonneg (shape_nonneg hB _) (shape_nonneg hB _)
  have hv : ∀i, 0 ≤ v i := fun i ↦ mul_nonneg (shape_nonneg hB _) (shape_nonneg hB _)
  have hq : 0<q := hp₁.trans_le hpq₁
  have h0 : 0 ≤ Real.log n/A := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg A)
  let t := 1+ ((2*q:ℕ):ℝ)/A
  have ht1 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hr1 : 1 ≤ r := by change 1 ≤ t^2; nlinarith [sq_nonneg (t-1)]
  have hV (i) (hi : i∈Ico a b) (j) (hj : j∈Ico a b) (hij : i ≤ j+q) (hji : j ≤ i+q) :
      |v i-g j| ≤ (r-1)*g j := by
    obtain ⟨hi₁,hi₂⟩ := hI i hi
    obtain ⟨hj₁,hj₂⟩ := hI j hj
    obtain ⟨hri₁,hli₁⟩ := rounded (x:=i) hp₁ hpq₁
    obtain ⟨hri₂,hli₂⟩ := rounded (x:=n-i) hp₂ hpq₂
    have H (z k : ℕ) (hz : A ≤ z) (hk : A ≤ k) (hzk : z ≤ k+2*q) (hkz : k ≤ z+2*q) :=
      shape_near hB hb ht hA hz hk hzk hkz
    apply abs_compare (hg j) hr1
    · change _ ≤ t^2*(shape B j*shape B (n-j))
      dsimp only [v]
      rw [show t^2*(shape B j*shape B (n-j)) = (t*shape B j)*(t*shape B (n-j)) by ring]
      exact mul_le_mul (H _ _ (by omega) (by omega) (by omega) (by omega))
        (H _ _ (by omega) (by omega) (by omega) (by omega)) (shape_nonneg hB _)
        (mul_nonneg (zero_le_one.trans ht1) (shape_nonneg hB _))
    · change _ ≤ t^2*(shape B (i/p₁*p₁)*shape B ((n-i)/p₂*p₂))
      dsimp only [g]
      rw [show t^2*(shape B (i/p₁*p₁)*shape B ((n-i)/p₂*p₂)) =
          (t*shape B (i/p₁*p₁))*(t*shape B ((n-i)/p₂*p₂)) by ring]
      exact mul_le_mul (H _ _ (by omega) (by omega) (by omega) (by omega))
        (H _ _ (by omega) (by omega) (by omega) (by omega)) (shape_nonneg hB _)
        (mul_nonneg (zero_le_one.trans ht1) (shape_nonneg hB _))
  have E := interval hq U v g hU hv hg hd (sub_nonneg.mpr hr1) h0
    (fun a ↦ by rw [sum_period hq hper]; exact hP) a b
    (fun i hi ↦ shape_product_le hB hbnd (by omega) (by have := hI i hi; omega)
      (by have := hI i hi; omega) (by have := hI i hi; omega) (Nat.sub_le ..)) hV
  simpa only [add_sub_cancel] using E


/-- Parameters of a single near-range magnitude-pair interval. -/
structure Piece where
  a : ℕ
  b : ℕ
  p₁ : ℕ
  p₂ : ℕ
  q : ℕ
  U : ℕ → ℝ

namespace Piece

def intervalOf (P : Piece) := Ico P.a P.b

noncomputable def target (P : Piece) (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ P.intervalOf, shape B i * shape B (n-i)

noncomputable def model (P : Piece) (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ P.intervalOf, P.U i * (shape B (i/P.p₁*P.p₁) * shape B ((n-i)/P.p₂*P.p₂))

/-- Required separation of scales and positivity for an individual near-range cell. -/
structure Located (P : Piece) (n A : ℕ) (z : ℝ) : Prop where
  pos₁ : 0 < P.p₁
  pos₂ : 0 < P.p₂
  le₁ : P.p₁ ≤ P.q
  le₂ : P.p₂ ≤ P.q
  inside : ∀ i ∈ P.intervalOf, (A+P.q ≤ i) ∧ (A+P.q ≤ n-i)
  short : (P.q:ℝ) ≤ z*A
  nn : ∀ i, 0 ≤ P.U i
  periodic : Function.Periodic P.U P.q

/-- The only information about the two single-variable density factors needed
in the weighting step. -/
structure DensityLaw (B : ℕ → ℝ) : Prop where
  nn : ∀ t, 0 ≤ B t
  anti : Antitone B
  mul_mono : Monotone (fun i : ℕ ↦ (i:ℝ)*B i)
  decay : ∀ t, B t*Real.sqrt t ≤ 1

private lemma log_nat_nn (n : ℕ) : 0 ≤ Real.log n := by
  cases n with
  | zero => simp
  | succ n => exact Real.log_nonneg (Nat.one_le_cast.mpr (by omega))

/-- Simplified comparison with multiplicative mesh error `16*z` and endpoint
loss `18*z*log n`. The cutoff makes `z=q/A` decay far faster than any
power of the precision-stage parameter. -/
theorem model_comparison (P : Piece) {B : ℕ → ℝ} (hB : DensityLaw B)
    {n A : ℕ} (hA : 3 ≤ A) {z d : ℝ} (hz : z ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hL : P.Located n A z) (hP : |(∑ i ∈ range P.q, P.U i)-(P.q:ℝ)| ≤ d*P.q) :
    |P.model B n-P.target B n| ≤ (d+16*z)*P.target B n + 18*z*Real.log n := by
  have E := interval_rounded_convolution hB.nn hB.anti hB.mul_mono hB.decay hA hL.pos₁ hL.pos₂
    hL.le₁ hL.le₂ hL.inside P.U hL.nn hL.periodic hd hP
  let r := (1+((2*P.q:ℕ):ℝ)/A)^2
  change |P.model B n-P.target B n| ≤ (d+(1+d)*(r-1))*P.target B n + (1+d)*r*P.q*(Real.log n/A) at E
  have hA' : 0 < (A:ℝ) := by exact_mod_cast (by omega : 0<A)
  have hqz : (P.q:ℝ)/A ≤ z := (div_le_iff₀ hA').mpr hL.short
  have hqz0 : 0 ≤ (P.q:ℝ)/A := by positivity
  have hz0 : 0 ≤ z := hqz0.trans hqz
  have hr : r ≤ (1+2*z)^2 := by
    dsimp [r]; push_cast; rw [mul_div_assoc]; gcongr
  have hr1 : 1 ≤ r := by
    dsimp [r]
    have h : 0 ≤ ((2*P.q:ℕ):ℝ)/A := by positivity
    nlinarith [sq_nonneg (((2*P.q:ℕ):ℝ)/A)]
  have hr8 : r ≤ 1+8*z := by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz)]
  have hr9 : r ≤ 9 := by linarith
  have h1d : (1+d)*(r-1) ≤ 16*z := calc
    _ ≤ 2*(r-1) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr1)
    _ ≤ _ := by linarith
  have h9 : (1+d)*r ≤ 18 := by nlinarith [mul_le_mul_of_nonneg_right hd' (zero_le_one.trans hr1)]
  refine E.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg (fun i _ ↦
    mul_nonneg (shape_nonneg hB.nn i) (shape_nonneg hB.nn _)))) ?_)
  rw [show (1+d)*r*P.q*(Real.log n/A) = ((1+d)*r)*((P.q:ℝ)/A)*Real.log n by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h9 hqz hqz0 (by norm_num)) (log_nat_nn _)

/-- Rare-multiplicity cells only have a one-sided unweighted mean bound. The
full (weighted) error bound retains the rare factor `η`, including at endpoints. -/
theorem model_upper (P : Piece) {B : ℕ → ℝ} (hB : DensityLaw B) {n A : ℕ} (hA : 3 ≤ A)
    {z η : ℝ} (hz : z ≤ 1) (hη : 0 < η) (hL : P.Located n A z)
    (hP : (∑ i ∈ range P.q, P.U i) ≤ η*P.q) :
    P.model B n ≤ η*((2+16*z)*P.target B n + 18*z*Real.log n) := by
  let Q := {P with U := fun i ↦ P.U i/η}
  have hQ : Q.Located n A z := { hL with
    nn := fun i ↦ div_nonneg (hL.nn i) hη.le
    periodic := fun i ↦ congrArg (fun x ↦ x / η) (hL.periodic i) }
  have hQ' : |(∑ i∈range Q.q, Q.U i)-(Q.q:ℝ)| ≤ (1:ℝ)*Q.q := by
    change |(∑ i∈range P.q, P.U i/η)-(P.q:ℝ)| ≤ (1:ℝ)*P.q
    rw [← sum_div, one_mul, abs_le]
    have hsu := sum_nonneg (s:=range P.q) (fun i _ ↦ hL.nn i)
    have hsuu := (div_le_iff₀ hη).mpr (show (∑ i∈range P.q, P.U i) ≤ P.q*η by simpa [mul_comm] using hP)
    constructor <;> linarith [div_nonneg hsu hη.le, Nat.cast_nonneg (α:=ℝ) P.q]
  have E := (abs_le.mp (model_comparison Q hB hA hz (by norm_num : (0:ℝ)≤1) le_rfl hQ hQ')).2
  change Q.model B n - P.target B n ≤ (1 + 16*z)*P.target B n + 18*z*Real.log n at E
  have hM : Q.model B n = P.model B n / η := by
    dsimp only [model, intervalOf, Q]
    rw [sum_div]; apply sum_congr rfl; intro i _; ring
  rw [hM] at E
  have : P.model B n/η ≤ (2+16*z)*P.target B n+18*z*Real.log n := by linarith
  simpa only [mul_comm η] using (div_le_iff₀ hη).mp this

end Piece

/-- Sum of near-range expectations over magnitude pairs. `total` can be the
full deterministic arcsine convolution (always ≤ log n) or its near part. -/
theorem sum_models {ι : Type*} (s : Finset ι) (P : ι → Piece) {B : ℕ → ℝ}
    (hB : Piece.DensityLaw B) {n A : ℕ} (hA : 3≤A) {z d : ℝ} (hz : z≤1) (hd : 0≤d) (hd' : d≤1)
    (hL : ∀ j∈s, (P j).Located n A z)
    (hP : ∀ j∈s, |(∑ i∈range (P j).q, (P j).U i)-((P j).q:ℝ)| ≤ d*(P j).q) :
    |(∑ j∈s, (P j).model B n) - (∑ j∈s, (P j).target B n)| ≤
      (d+16*z)*(∑ j∈s, (P j).target B n) + s.card*(18*z*Real.log n) := by
  have H := (abs_sum_le_sum_abs (fun j ↦ (P j).model B n - (P j).target B n) s).trans
    (sum_le_sum (fun j hj ↦ (P j).model_comparison hB hA hz hd hd' (hL j hj) (hP j hj)))
  rw [← sum_sub_distrib]
  refine H.trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

end Erdos66.PeriodWeight
