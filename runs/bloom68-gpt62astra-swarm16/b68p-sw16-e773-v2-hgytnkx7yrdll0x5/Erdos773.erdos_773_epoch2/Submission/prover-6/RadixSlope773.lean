import Mathlib

/-! # Finite short-relation interpolation on the real circle
An elementary mixed-radix replacement for the relation-lattice reduction.
`e` denotes error per unit of coefficient height (e.g. C w / D).
No large multiplier occurs in the output. -/

namespace RadixSlope773
open Finset

/-- Distance to an integer at most `e`, using real lifts throughout. -/
def Near (x e : ℝ) : Prop := ∃ z : ℤ, |x - z| ≤ e

namespace Near
lemma mono {x e f : ℝ} (h : Near x e) (hef : e ≤ f) : Near x f := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz.trans hef⟩
lemma add {x y e f : ℝ} (h : Near x e) (k : Near y f) : Near (x+y) (e+f) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨t,ht⟩ := k
  refine ⟨z+t, ?_⟩
  rw [Int.cast_add, show x+y-(z+t) = (x-z)+(y-t) by ring]
  exact (abs_add_le ..).trans (add_le_add hz ht)
lemma intMul {x e : ℝ} (h : Near x e) (c : ℤ) : Near (c*x) (|(c:ℝ)| * e) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨c*z, by rw [Int.cast_mul, ← mul_sub, abs_mul]; gcongr⟩
lemma natMul {x e : ℝ} (h : Near x e) (c : ℕ) : Near (c*x) (c*e) := by
  simpa only [Int.cast_natCast, Nat.abs_cast] using h.intMul (c:ℤ)
lemma sum {ι : Type*} [Fintype ι] {x e : ι → ℝ} (h : ∀ i, Near (x i) (e i)) :
    Near (∑ i, x i) (∑ i, e i) := by
  choose z hz using h
  refine ⟨∑ i, z i, ?_⟩
  push_cast
  rw [← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hz i)
/-- Two tests remove their apparent loss of a factor B by integer separation. -/
lemma sharpen {x E F : ℝ} {B : ℕ} (hB : 0 < B) (h : Near x E) (h' : Near (B*x) F)
    (hsmall : (B:ℝ)*E + F < 1) : Near x (F/B) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨z',hz'⟩ := h'
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hlt : |((B:ℝ)*z-z')| < 1 := calc
    _ = |B*(z-x)+(B*x-z')| := by ring_nf
    _ ≤ |B*(z-x)| + |B*x-z'| := abs_add_le ..
    _ ≤ (B:ℝ)*E+F := by rw [abs_mul, abs_of_pos hb, abs_sub_comm (z:ℝ)]; gcongr
    _ < 1 := hsmall
  have hint : |((B:ℤ)*z - z')| < 1 := by exact_mod_cast hlt
  have heq : (B:ℤ)*z = z' := by rw [abs_lt] at hint; omega
  subst z'
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, abs_of_pos hb] at hz'
  exact ⟨z,(le_div_iff₀ hb).2 (by linarith)⟩
end Near

/-- Signed base-B digits with a possibly enlarged top digit. -/
theorem signed_digits (B : ℕ) (hB : 0 < B) (d T : ℕ) (x : ℤ)
    (hx : |x| ≤ (T:ℤ)*B^d) :
    ∃ c : Fin (d+1) → ℤ, (∀ i, |c i| ≤ (max B T : ℕ)) ∧
      ∑ i, c i*(B:ℤ)^i.val = x := by
  induction d generalizing x with
  | zero =>
    refine ⟨fun _ => x,fun _ => ?_,by simp⟩
    have h := le_max_right B T
    simp only [pow_zero, mul_one] at hx
    exact hx.trans (by exact_mod_cast h)
  | succ d ih =>
    have hb : (0:ℤ) < B := by exact_mod_cast hB
    rw [pow_succ, ← mul_assoc, abs_le] at hx
    have hdiv : |x / B| ≤ (T:ℤ)*B^d := abs_le.2 ⟨
      (Int.le_ediv_iff_mul_le hb).2 (by linarith [hx.1]),
      Int.ediv_le_of_le_mul hb hx.2⟩
    obtain ⟨c,hc,hcx⟩ := ih _ hdiv
    refine ⟨Fin.cases (x%B) c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cases_zero, abs_of_nonneg (Int.emod_nonneg _ hb.ne')]
        have := Int.emod_lt_of_pos x hb
        exact this.le.trans (by exact_mod_cast le_max_left B T)
      · simpa using hc j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.val_zero, pow_zero, mul_one, Fin.cases_succ, Fin.val_succ,
        pow_succ, ← mul_assoc, ← sum_mul, hcx]
      linarith [Int.emod_add_ediv_mul x (B:ℤ)]

/-- Lift consecutive carry constraints, correcting the slope on the newest anchor.
Changing slope costs only `e` at each earlier scale because it is at most 1/B as large. -/
theorem align_powers (B : ℕ) (hB : 0 < B) (d : ℕ) (x : ℕ → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hh : ∀ i < d, Near (x (i+1) - B*x i) ((B:ℝ)*e)) :
    ∃ v : ℝ, Near (x d-v*(B:ℝ)^d) 0 ∧
      ∀ i ≤ d, Near (x i - v*(B:ℝ)^i) (d*e) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hb1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  induction d with
  | zero =>
    refine ⟨x 0, ⟨0,by simp⟩, ?_⟩
    intro i hi
    have : i=0 := by omega
    subst i
    exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨v,⟨z,hz⟩,hold⟩ := ih fun i hi => hh i (by omega)
    have hz0 := abs_nonpos_iff.mp hz
    obtain ⟨t,ht⟩ := hh d (by omega)
    let u := x (d+1) - B*x d - t
    let v' := v+u/(B:ℝ)^(d+1)
    have hnew : Near (x (d+1)-v'*(B:ℝ)^(d+1)) 0 := by
      refine ⟨(B:ℤ)*z+t,?_⟩
      simp only [v', add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne'), Int.cast_add,
        Int.cast_mul, Int.cast_natCast]
      rw [pow_succ]
      dsimp [u]
      rw [show x d = v*(B:ℝ)^d+z by linarith]
      ring_nf
      simp
    refine ⟨v',hnew,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact hnew.mono (by positivity)
    have hid : i ≤ d := by omega
    obtain ⟨zi,hzi⟩ := hold i hid
    have hpow := pow_le_pow_right₀ hb1 hid
    have hpert : |u/(B:ℝ)^(d+1)*(B:ℝ)^i| ≤ e := by
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hb _), abs_of_pos (pow_pos hb _),
        div_mul_eq_mul_div, div_le_iff₀ (pow_pos hb _)]
      calc |u| * (B:ℝ)^i ≤ (B*e)*(B:ℝ)^d := mul_le_mul ht hpow (by positivity) (by positivity)
           _ = _ := by ring
    refine ⟨zi,?_⟩
    rw [show x i-v'*(B:ℝ)^i-zi = (x i-v*(B:ℝ)^i-zi) + -(u/(B:ℝ)^(d+1)*(B:ℝ)^i) by dsimp [v']; ring]
    calc _ ≤ _ := abs_add_le ..
         _ ≤ d*e + e := by rw [abs_neg]; gcongr
         _ = _ := by push_cast; ring

/-- A common multiple of finitely many small denominators, without taking a global lcm. -/
lemma common_multiple {ι : Type*} [Fintype ι] {K : ℕ} (s : ι → ℕ)
    (hs : ∀ i, 0 < s i) (hsK : ∀ i, s i ≤ K) :
    ∃ P : ℕ, 0 < P ∧ P ≤ K ^ Fintype.card ι ∧
      ∃ g : ι → ℕ, ∀ i, g i * s i = P ∧ g i ≤ P := by
  classical
  let P := ∏ i, s i
  refine ⟨P,prod_pos (fun i _ => hs i), ?_, fun i => ∏ j ∈ univ.erase i, s j, ?_⟩
  · simpa using (prod_le_prod' (s := (univ : Finset ι)) fun i _ => hsK i)
  · intro i
    have he := prod_erase_mul _ s (mem_univ i)
    refine ⟨he,?_⟩
    change _ ≤ ∏ i, s i
    rw [← he]
    exact Nat.le_mul_of_pos_right _ (hs i)

/-- Tests on an exact ladder of powers, including an arbitrary additional base lag. -/
def PowerTests (A : Finset ℤ) (θ : ℤ → ℝ) (x : ℕ → ℝ) (B d W K : ℕ) (e : ℝ) :=
  ∀ a ∈ A, ∀ (c : Fin (d+1) → ℤ) (k : ℤ) (q : ℕ), q ≤ W*B → |k| ≤ (q:ℤ) →
    (∀ i, |c i| ≤ (q:ℤ)) → (∑ i, c i * (B:ℤ)^i.val = k*a) →
    ∃ s : ℕ, 0 < s ∧ s ≤ K ∧ Near (s*(k*θ a - ∑ i, (c i:ℝ)*x i.val)) (q*e)

/-- Height-free loss after radix interpolation, excluding the cost of producing anchors. -/
def powerCost (d W K : ℕ) := K * W * ((1 + (d+1)*K*d) * K^d)

private lemma coord_test {A : Finset ℤ} {θ : ℤ → ℝ} {x : ℕ → ℝ} {B d W K : ℕ} {e : ℝ}
    (hT : PowerTests A θ x B d W K e) (a : ℤ) (ha : a∈A)
    (hB : 0 < B) (hW : 0 < W) (i : Fin d) :
    ∃ s : ℕ, 0 < s ∧ s ≤ K ∧ Near (s*(x (i.val+1) - B*x i.val)) (B*e) := by
  let c (j : Fin (d+1)) : ℤ := (if i.castSucc=j then (B:ℤ) else 0) - (if i.succ=j then 1 else 0)
  have hne : i.castSucc ≠ i.succ := by intro h; simpa using congrArg Fin.val h
  have hci (j : Fin (d+1)) : |c j| ≤ B := by
    by_cases h1 : i.castSucc = j <;> by_cases h2 : i.succ = j <;>
      simp_all [c, Nat.abs_cast]; omega
  have hsum : ∑ j, c j*(B:ℤ)^j.val = (0:ℤ)*a := by
    simp [c,sub_mul,ite_mul,sum_sub_distrib,pow_succ]; ring
  obtain ⟨s,hs,hK,h⟩ := hT a ha c 0 B (Nat.le_mul_of_pos_left B hW) (by simp) hci hsum
  refine ⟨s,hs,hK,?_⟩
  convert h using 1
  simp [c, sub_mul, ite_mul, sum_sub_distrib, apply_ite Int.cast]

private lemma test_at_mul {A : Finset ℤ} {θ : ℤ → ℝ} {x : ℕ → ℝ} {B d W K P : ℕ}
    {e v : ℝ} (he : 0 ≤ e) (hB : 0 < B) (hW : 0 < W) (hP : P ≤ K^d)
    (hT : PowerTests A θ x B d W K e)
    (align : ∀ i ≤ d, Near (P*x i - v*(B:ℝ)^i) ((d:ℝ)*((K:ℝ)^d*e)))
    (a : ℤ) (ha : a ∈ A) (k : ℕ) (hk : k ≤ W*B) (hw : |(k:ℤ)*a| ≤ ((W*B:ℕ):ℤ)*B^d) :
    ∃ s : ℕ, 0 < s ∧ s ≤ K ∧ Near (s*(k:ℝ)*(P*θ a - v*a))
      (((W*B:ℕ):ℝ) * (1+((d+1:ℕ):ℝ)*K*d) * ((K:ℝ)^d*e)) := by
  obtain ⟨c,hc,hcx⟩ := signed_digits B hB d (W*B) ((k:ℤ)*a) hw
  have hc' (i) : |c i| ≤ (↑(W*B):ℤ) := by
    simpa [max_eq_right (Nat.le_mul_of_pos_left B hW)] using hc i
  obtain ⟨s,hs,hsK,ht⟩ := hT a ha c k (W*B) le_rfl (by simpa using (Int.ofNat_le.mpr hk)) hc' hcx
  refine ⟨s,hs,hsK,?_⟩
  have hA (i : Fin (d+1)) := (((align i.val (by omega)).intMul (c i)).natMul s)
  have hsum := (ht.natMul P).add (Near.sum hA)
  have hcxR : ∑ i, (c i:ℝ)*(B:ℝ)^i.val = (k:ℝ)*a := by exact_mod_cast hcx
  have heq : P*(s*((k:ℝ)*θ a - ∑ i, (c i:ℝ)*x i.val)) +
      (∑ i, (s:ℝ) * (c i * (P*x i.val - v*(B:ℝ)^i.val))) =
      s*(k:ℝ)*(P*θ a - v*a) := by
    simp_rw [show ∀ i : Fin (d+1), (s:ℝ)*(c i*(P*x i.val-v*(B:ℝ)^i.val)) =
      P*s*((c i:ℝ)*x i.val) - v*s*((c i:ℝ)*(B:ℝ)^i.val) by intro i; ring]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hcxR]
    ring
  simp only [Int.cast_natCast] at hsum
  rw [heq] at hsum
  apply hsum.mono
  have hP' : (P:ℝ) ≤ (K:ℝ)^d := by exact_mod_cast hP
  have hsK' : (s:ℝ) ≤ K := by exact_mod_cast hsK
  have hsumle : (∑ i, (s:ℝ)*(|(c i:ℝ)| * (d*((K:ℝ)^d*e)))) ≤
      ((d+1:ℕ):ℝ) * ((K:ℝ)*((W*B:ℕ):ℝ)*(d*((K:ℝ)^d*e))) := by
    calc _ ≤ ∑ _ : Fin (d+1), (K:ℝ)*(((W*B:ℕ):ℝ)*(d*((K:ℝ)^d*e))) := by
           apply sum_le_sum
           intro i _
           have hci : |(c i:ℝ)| ≤ (W*B:ℕ) := by exact_mod_cast hc' i
           gcongr
         _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc _ ≤ (K:ℝ)^d * (((W*B:ℕ):ℝ)*e) + _ := add_le_add (by gcongr) hsumle
       _ = _ := by ring

/-- From weighted short-relation tests on the power ladder to a single slope.
Only `p ≤ K²` varies between lags; the centers are `p*v` with the same `v`.
No polynomial in B occurs in the conclusion. -/
theorem power_slope {A : Finset ℤ} {θ : ℤ → ℝ} {x : ℕ → ℝ} {B d W K : ℕ} {e : ℝ}
    (hA : A.Nonempty) (he : 0 ≤ e) (hB : 0 < B) (hW : 0 < W)
    (hsize : ∀ a ∈ A, |a| ≤ (W:ℤ)*B^d)
    (hT : PowerTests A θ x B d W K e)
    (hsmall : ((B:ℝ)+1)*B*(powerCost d W K)*e < 1) :
    ∃ (P : ℕ) (v : ℝ), 0 < P ∧ P ≤ K^d ∧ ∀ a ∈ A,
      ∃ p : ℕ, 0 < p ∧ p ≤ K^2 ∧ Near (p*(P*θ a-v*a)) (powerCost d W K*e) := by
  classical
  obtain ⟨a₀,ha₀⟩ := hA
  choose s hs hsK hloc using coord_test hT a₀ ha₀ hB hW
  obtain ⟨P,hP0,hP,g,hg⟩ := common_multiple s hs hsK
  simp only [Fintype.card_fin] at hP
  have hP' : (P:ℝ) ≤ (K:ℝ)^d := by exact_mod_cast hP
  have hloc' (i : ℕ) (hi : i<d) :
      Near (P*x (i+1) - B*(P*x i)) (B*((K:ℝ)^d*e)) := by
    let j : Fin d := ⟨i,hi⟩
    have h := (hloc j).natMul (g j)
    have hgP : (g j:ℝ)*s j = P := by exact_mod_cast (hg j).1
    have hge : (g j:ℝ) ≤ (K:ℝ)^d := by exact_mod_cast (hg j).2.trans hP
    change Near ((g j:ℝ)*((s j:ℝ)*(x (i+1)-B*x i))) (g j*(B*e)) at h
    rw [← mul_assoc, hgP] at h
    convert h.mono (mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ (B:ℝ)*e)) using 1 <;> ring
  obtain ⟨v,_,align⟩ := align_powers B hB d (fun i => P*x i) _ (by positivity) hloc'
  refine ⟨P,v,hP0,hP,?_⟩
  intro a ha
  have hq : B ≤ W*B := Nat.le_mul_of_pos_left B hW
  have hq' : (1:ℕ) ≤ W*B := by omega
  have hb : (0:ℤ) ≤ B := by positivity
  have hWle : (W:ℤ) ≤ (W*B:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right W hB
  have hone : |((1:ℕ):ℤ)*a| ≤ ((W*B:ℕ):ℤ)*B^d := by
    simpa only [Nat.cast_one,one_mul] using ((hsize a ha).trans (mul_le_mul_of_nonneg_right hWle (pow_nonneg hb d)))
  have hbig : |(B:ℤ)*a| ≤ ((W*B:ℕ):ℤ)*B^d := by
    rw [abs_mul,abs_of_nonneg hb,Nat.cast_mul]
    calc (B:ℤ)*|a| ≤ B*((W:ℤ)*B^d) := by gcongr; exact hsize a ha
         _ = _ := by ring
  obtain ⟨s₁,hs₁,h₁K,h₁⟩ := test_at_mul he hB hW hP hT align a ha 1 hq' hone
  obtain ⟨s₂,hs₂,h₂K,h₂⟩ := test_at_mul he hB hW hP hT align a ha B hq hbig
  let y := P*θ a-v*a
  let E := (B:ℝ)*(powerCost d W K)*e
  have scale_bound (t : ℕ) (ht : t ≤ K) :
      (t:ℝ)*(((W*B:ℕ):ℝ)*(1+((d+1:ℕ):ℝ)*K*d)*((K:ℝ)^d*e)) ≤ E := by
    have ht' : (t:ℝ) ≤ K := by exact_mod_cast ht
    calc _ ≤ (K:ℝ)*_ := mul_le_mul_of_nonneg_right ht' (by positivity)
         _ = E := by simp [E,powerCost]; ring
  have h₁' := (h₁.natMul s₂).mono (scale_bound s₂ h₂K)
  have h₂' := (h₂.natMul s₁).mono (scale_bound s₁ h₁K)
  have hcoarse : Near (((s₁*s₂:ℕ):ℝ)*y) E := by convert h₁' using 1; simp [y]; ring
  have hfine : Near (B*(((s₁*s₂:ℕ):ℝ)*y)) E := by convert h₂' using 1; simp [y]; ring
  have hsmall' : (B:ℝ)*E+E<1 := by dsimp [E]; linarith only [hsmall]
  have hsharp := Near.sharpen hB hcoarse hfine hsmall'
  refine ⟨s₁*s₂,Nat.mul_pos hs₁ hs₂,by simpa [pow_two] using Nat.mul_le_mul h₁K h₂K,?_⟩
  convert hsharp using 1
  dsimp [E]
  field_simp

/-- The sole phase hypothesis. The index is a *tuple*; repeated generators are allowed.
For §2, take `e` equal to its coefficient-sensitive accuracy, and `K` its denominator cap. -/
def ShortRelations (A : Finset ℤ) (θ : ℤ → ℝ) (n R K : ℕ) (e : ℝ) : Prop :=
  ∀ (a c : Fin n → ℤ) (q : ℕ), (∀ i, a i ∈ A) → q ≤ R → (∀ i, |c i| ≤ (q:ℤ)) →
    (∑ i, c i*a i = 0) → ∃ s : ℕ, 0 < s ∧ s ≤ K ∧ Near (s*(∑ i, (c i:ℝ)*θ (a i))) (q*e)

private lemma ShortRelations.reindex {A θ n R K e} (h : ShortRelations A θ n R K e)
    {ι : Type*} [Fintype ι] (hn : Fintype.card ι=n) (a c : ι→ℤ) (q : ℕ)
    (ha : ∀ i, a i∈A) (hq : q≤R) (hc : ∀ i, |c i| ≤ (q:ℤ)) (hlag : ∑ i, c i*a i=0) :
    ∃ s : ℕ, 0<s ∧ s≤K ∧ Near (s*(∑ i, (c i:ℝ)*θ (a i))) (q*e) := by
  let f := (Fintype.equivFinOfCardEq hn).symm
  have h' := h (a ∘ f) (c ∘ f) q (fun i => ha (f i)) hq (fun i => hc (f i))
  simp only [Function.comp_apply] at h'
  rw [f.sum_comp (fun i => c i*a i),f.sum_comp (fun i => (c i:ℝ)*θ (a i))] at h'
  exact h' hlag

/-- A difference which is a small multiple of any *prescribed* scale q.
Collision of the translates `A + j*q` gives actual occupied endpoints. -/
theorem gap_at_scale {A : Finset ℤ} {H K q : ℕ} (hq : 0 < q) (hcard : 2*q ≤ A.card)
    (hdens : H ≤ K*A.card) (hsize : ∀ a∈A, |a| ≤ (H:ℤ)) :
    ∃ (t : ℕ) (u v : ℤ), 0<t ∧ t≤4*K+4 ∧ u∈A ∧ v∈A ∧ u-v=(t:ℤ)*q := by
  let J := 4*K+4
  let P := A ×ˢ range (J+1)
  let I := Icc (-(H:ℤ)) ((H:ℤ)+J*q)
  let f (p : ℤ × ℕ) : ℤ := p.1 + p.2*q
  have hpos : 2 ≤ A.card := by omega
  have hc : I.card < P.card := by
    simp only [I,Int.card_Icc,P,card_product,card_range]
    have hbox : (H+(J:ℤ)*q+1-(-(H:ℤ))).toNat = 2*H+J*q+1 := by
      rw [show (H+(J:ℤ)*q+1-(-(H:ℤ))) = ((2*H+J*q+1:ℕ):ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
    rw [hbox]
    have h2 := Nat.mul_le_mul_left J hcard
    dsimp [J] at *
    nlinarith
  have hf : Set.MapsTo f P I := by
    rintro ⟨a,i⟩ hip
    have hip' : a∈A ∧ i<J+1 := by simpa [P] using hip
    have hi : (i:ℤ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ hip'.2
    have ha := abs_le.mp (hsize a hip'.1)
    refine mem_Icc.mpr ⟨?_,?_⟩
    · dsimp [f]; linarith [show 0 ≤ (i:ℤ)*q by positivity]
    · dsimp [f]; exact add_le_add ha.2 (mul_le_mul_of_nonneg_right hi (by positivity))
  obtain ⟨⟨a,i⟩,hai,⟨b,j⟩,hbj,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  have hai' : a∈A ∧ i<J+1 := by simpa [P] using hai
  have hbj' : b∈A ∧ j<J+1 := by simpa [P] using hbj
  change a+(i:ℤ)*q=b+(j:ℤ)*q at heq
  rcases lt_trichotomy i j with hij|rfl|hji
  · refine ⟨j-i,a,b,by omega, by change j-i≤J; omega,hai'.1,hbj'.1,?_⟩
    rw [Nat.cast_sub hij.le]; linarith
  · have := add_right_cancel heq
    exact (hne (by simp [this])).elim
  · refine ⟨i-j,b,a,by omega, by change i-j≤J; omega,hbj'.1,hai'.1,?_⟩
    rw [Nat.cast_sub hji.le]; linarith

/-- Expand the power-ladder relations into exactly `2*(d+1)+1` original entries. -/
theorem tests_of_gaps {A : Finset ℤ} {θ : ℤ → ℝ} {B d W J K R : ℕ} {e : ℝ}
    (he : 0 ≤ e) (hR : W*B*J^(d+1) ≤ R) (hT : ShortRelations A θ (2*(d+1)+1) R K e)
    (t : Fin (d+1) → ℕ) (u v : Fin (d+1) → ℤ) (ht₀ : ∀ i, 0<t i) (htJ : ∀ i, t i≤J)
    (hu : ∀ i, u i∈A) (hv : ∀ i, v i∈A) (hgap : ∀ i, u i-v i=(t i:ℤ)*B^i.val) :
    ∃ (L : ℕ) (x : ℕ → ℝ), 0<L ∧ L≤J^(d+1) ∧
      PowerTests A (fun a => L*θ a) x B d W K (J^(d+1)*e) := by
  classical
  obtain ⟨L,hL0,hL,g,hg⟩ := common_multiple t ht₀ htJ
  simp only [Fintype.card_fin] at hL
  let x (i : ℕ) : ℝ := if hi : i<d+1 then
    (g ⟨i,hi⟩:ℝ)*(θ (u ⟨i,hi⟩)-θ (v ⟨i,hi⟩)) else 0
  have hxi (i : Fin (d+1)) : x i.val = (g i:ℝ)*(θ (u i)-θ (v i)) := by simp only [x, dif_pos i.isLt]
  refine ⟨L,x,hL0,hL,?_⟩
  intro a ha c k q hq hk hc hlag
  let lags : Option (Fin (d+1) ⊕ Fin (d+1)) → ℤ
    | none => a | some (.inl i) => u i | some (.inr i) => v i
  let coeff : Option (Fin (d+1) ⊕ Fin (d+1)) → ℤ
    | none => k*L | some (.inl i) => -(c i*(g i:ℤ)) | some (.inr i) => c i*(g i:ℤ)
  have hcL (i) : |c i*(g i:ℤ)| ≤ ((q*L:ℕ):ℤ) := by
    rw [abs_mul,Nat.abs_cast,Nat.cast_mul]
    exact mul_le_mul (hc i) (by exact_mod_cast (hg i).2) (by positivity) (by positivity)
  have hcoeff (j) : |coeff j| ≤ ((q*L:ℕ):ℤ) := by
    cases j with
    | none => simpa [coeff,abs_mul] using mul_le_mul_of_nonneg_right hk (by positivity : 0≤(L:ℤ))
    | some z => cases z with
      | inl i => simpa [coeff] using hcL i
      | inr i => exact hcL i
  have horig (j) : lags j ∈ A := by cases j with
    | none => exact ha
    | some z => cases z with | inl i => exact hu i | inr i => exact hv i
  have hid (i) : -(c i*(g i:ℤ))*u i + c i*(g i:ℤ)*v i = -(L:ℤ)*(c i*(B:ℤ)^i.val) := by
    have hh : (g i:ℤ)*t i=L := by exact_mod_cast (hg i).1
    calc _ = -(c i*(g i:ℤ))*(u i-v i) := by ring
         _ = _ := by rw [hgap,← hh]; ring
  have hsum : ∑ j, coeff j*lags j=0 := by
    simp only [Fintype.sum_option,Fintype.sum_sum_type,coeff,lags,← sum_add_distrib,hid,← mul_sum,hlag]
    ring
  have hn : Fintype.card (Option (Fin (d+1) ⊕ Fin (d+1)))=2*(d+1)+1 := by simp; omega
  obtain ⟨s,hs,hK,h⟩ := hT.reindex hn lags coeff (q*L) horig ((Nat.mul_le_mul hq hL).trans hR) hcoeff hsum
  have hphase (i) : -((c i:ℝ)*(g i:ℝ))*θ (u i) + (c i:ℝ)*(g i:ℝ)*θ (v i) = -((c i:ℝ)*x i.val) := by
    rw [hxi]; ring
  simp only [Fintype.sum_option,Fintype.sum_sum_type,coeff,lags,Int.cast_neg,Int.cast_mul,Int.cast_natCast,
    ← sum_add_distrib,hphase,sum_neg_distrib,Nat.cast_mul] at h
  refine ⟨s,hs,hK,?_⟩
  rw [show (k:ℝ)*(L*θ a) - ∑ i, (c i:ℝ)*x i.val = (k:ℝ)*L*θ a + -(∑ i, (c i:ℝ)*x i.val) by ring]
  apply h.mono
  have hL' : (L:ℝ) ≤ (J:ℝ)^(d+1) := by exact_mod_cast hL
  rw [mul_assoc]
  gcongr

/-- Freeze a bounded multiplier, losing at most its cap in the cardinality. -/
lemma freeze {A : Finset ℤ} {M : ℕ} (hM : 0<M) (p : ℤ → ℕ)
    (hp : ∀ a ∈ A, 0<p a ∧ p a≤M) :
    ∃ (j : ℕ) (T : Finset ℤ), 0<j ∧ j≤M ∧ T⊆A ∧ A.card≤M*T.card ∧ ∀ a∈T, p a=j := by
  classical
  let Q := Icc 1 M
  have hQ : Q.card=M := by simp [Q,Nat.card_Icc]
  have hm : (0:ℚ)<M := by exact_mod_cast hM
  have hmap (a) (ha : a∈A) : p a∈Q := mem_Icc.2 ⟨(hp a ha).1,(hp a ha).2⟩
  have hcnt : Q.card • ((A.card:ℚ)/M) ≤ A.card := by rw [hQ,nsmul_eq_mul]; field_simp; rfl
  obtain ⟨j,hj,hfib⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap (nonempty_Icc.2 hM) hcnt
  let T := A.filter (fun a => p a=j)
  have hcnt' : (A.card:ℚ) ≤ T.card*M := (div_le_iff₀ hm).mp hfib
  obtain ⟨hj₀,hjM⟩ := mem_Icc.mp hj
  exact ⟨j,T,hj₀,hjM,filter_subset ..,by rw [mul_comm]; exact_mod_cast hcnt',
    fun a ha => (mem_filter.mp ha).2⟩

/-- Span of the largest ladder anchor relative to the support height. -/
def spanFactor (d K : ℕ) := 2*K*2^d
/-- Required relation height divided by the supplied radix bound. -/
def heightFactor (d K : ℕ) := spanFactor d K * (4*K+4)^(d+1)
/-- Output precision divided by the §2 precision per unit of coefficient height. -/
def slopeCost (d K : ℕ) := powerCost d (spanFactor d K) K * (4*K+4)^(d+1)
/-- Output vertical multiplier cap. -/
def freqCap (d K : ℕ) := K^2 * K^d * (4*K+4)^(d+1)

/-- **Dense finite common-slope theorem.** `A` consists of distinct occupied integer lags.
The only phase input is near-vanishing of short relations on `2*d+3` generators.
Use any `Bmax` with `H ≤ Bmax^d`. Both the required height factor and all output
costs are explicit polynomials in K (for fixed d), *independent* of H and Bmax.
In particular no hypothesis on `H*e` is needed; `e = 0` is allowed. -/
theorem dense_common_slope {A : Finset ℤ} {θ : ℤ→ℝ} {H d Bmax K R : ℕ} {e : ℝ}
    (hA : 2 ≤ A.card) (hd : 0<d) (hK : 0<K) (hdens : H ≤ K*A.card)
    (hsize : ∀ a∈A, |a|≤(H:ℤ)) (hscale : H ≤ Bmax^d)
    (he : 0 ≤ e) (hR : Bmax*heightFactor d K ≤ R)
    (hsmall : ((Bmax:ℝ)+1)*Bmax*slopeCost d K*e < 1)
    (hrel : ShortRelations A θ (2*(d+1)+1) R K e) :
    ∃ (S : ℕ) (v : ℝ) (T : Finset ℤ), 0<S ∧ S≤freqCap d K ∧ T⊆A ∧
      A.card≤K^2*T.card ∧ ∀ a∈T, Near (S*θ a-v*a) (slopeCost d K*e) := by
  classical
  let B := Nat.nthRoot d (A.card/2)
  let W := spanFactor d K
  let J := 4*K+4
  have hW : 0 < W := by dsimp [W,spanFactor]; positivity
  have hB : 0<B := (Nat.le_nthRoot_iff hd.ne').mpr (by simpa using (show 1 ≤ A.card/2 by omega))
  have hpow : B^d ≤ A.card/2 := Nat.pow_nthRoot_le (Or.inl hd.ne')
  have htop : A.card < (B+1)^d*2 := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).1
    (Nat.lt_pow_nthRoot_add_one hd.ne' (A.card/2))
  have hcard : A.card ≤ 2*H+1 := by
    have hsub : A ⊆ Icc (-(H:ℤ)) (H:ℤ) := fun a ha => mem_Icc.mpr (abs_le.mp (hsize a ha))
    have hh := card_le_card hsub
    rw [Int.card_Icc,show (H:ℤ)+1-(-(H:ℤ)) = ((2*H+1:ℕ):ℤ) by push_cast; ring] at hh
    exact hh
  have hBM : B≤Bmax := (Nat.pow_le_pow_iff_left hd.ne').mp (hpow.trans ((by omega : A.card/2 ≤ H).trans hscale))
  have hspan : H ≤ W*B^d := by
    have h := Nat.pow_le_pow_left (show B+1 ≤ 2*B by omega) d
    rw [mul_pow] at h
    calc H ≤ K*A.card := hdens
         _ ≤ K*((B+1)^d*2) := Nat.mul_le_mul_left _ htop.le
         _ ≤ K*((2^d*B^d)*2) := by gcongr
         _ = W*B^d := by dsimp [W,spanFactor]; ring
  have hgap (i : Fin (d+1)) : ∃ (t : ℕ) (u v : ℤ), 0<t ∧ t≤J ∧ u∈A ∧ v∈A ∧ u-v=(t:ℤ)*B^i.val := by
    have hq := (Nat.pow_le_pow_right hB (show i.val ≤ d by omega)).trans hpow
    simpa only [Nat.cast_pow] using gap_at_scale (q:=B^i.val) (pow_pos hB _) (by omega) hdens hsize
  choose t u v htp htJ hu hv hgap' using hgap
  have hR' : W*B*J^(d+1)≤R := calc
    _ ≤ W*Bmax*J^(d+1) := by gcongr
    _ = Bmax*heightFactor d K := by dsimp [W,J,heightFactor]; ring
    _ ≤ R := hR
  obtain ⟨L,x,hLp,hL,hpowtest⟩ := tests_of_gaps he hR' hrel t u v htp htJ hu hv hgap'
  have hbox (a) (ha : a∈A) : |a| ≤ (W:ℤ)*B^d := (hsize a ha).trans (by exact_mod_cast hspan)
  have hC : (powerCost d W K:ℝ)*((J:ℝ)^(d+1)*e)=slopeCost d K*e := by
    simp only [slopeCost,W,J,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]; ring
  have hb' : (B:ℝ) ≤ Bmax := by exact_mod_cast hBM
  have hsmall' : ((B:ℝ)+1)*B*powerCost d W K*((J:ℝ)^(d+1)*e)<1 := calc
    _ = ((B:ℝ)+1)*B*slopeCost d K*e := by linear_combination ((B:ℝ)+1)*B*hC
    _ ≤ ((Bmax:ℝ)+1)*Bmax*slopeCost d K*e := by gcongr
    _ < 1 := hsmall
  obtain ⟨P,v₀,hPp,hP,hfit⟩ := power_slope (card_pos.mp (by omega)) (by positivity) hB hW hbox hpowtest hsmall'
  let p (a : ℤ) := if ha : a∈A then (hfit a ha).choose else 1
  have hp (a) (ha : a∈A) : 0<p a ∧ p a≤K^2 ∧ Near (p a*(P*(L*θ a)-v₀*a)) (slopeCost d K*e) := by
    simpa only [p,dif_pos ha,hC] using (hfit a ha).choose_spec
  obtain ⟨j,T,hj₀,hjK,hsub,hcardT,hfix⟩ := freeze (pow_pos hK 2) p (fun a ha => ⟨(hp a ha).1,(hp a ha).2.1⟩)
  refine ⟨j*P*L,j*v₀,T,by positivity,Nat.mul_le_mul (Nat.mul_le_mul hjK hP) hL,hsub,hcardT,?_⟩
  intro a ha
  have hh := (hp a (hsub ha)).2.2
  rw [hfix a ha] at hh
  convert hh using 1; push_cast; ring

/-- Optional adapter: §2 need only test nonzero tuples at their actual maximum height. -/
def coeffHeight {n : ℕ} (c : Fin n → ℤ) := univ.sup fun i => (c i).natAbs

theorem shortRelations_of_max {A : Finset ℤ} {θ : ℤ → ℝ} {n R K : ℕ} {e : ℝ}
    (hK : 0<K) (he : 0≤e)
    (raw : ∀ (a c : Fin n → ℤ), (∀ i, a i∈A) → c≠0 → coeffHeight c ≤ R →
      (∑ i, c i*a i=0) → ∃ s : ℕ, 0<s ∧ s≤K ∧
        Near (s*∑ i, (c i:ℝ)*θ (a i)) (coeffHeight c*e)) : ShortRelations A θ n R K e := by
  intro a c q ha hR hc hsum
  by_cases hc₀ : c=0
  · subst c
    exact ⟨1,by decide,hK,0,by simp; positivity⟩
  have hle : coeffHeight c ≤ q := by
    apply Finset.sup_le
    intro i _
    exact_mod_cast (show ((c i).natAbs:ℤ) ≤ q by rw [Int.natCast_natAbs]; exact hc i)
  obtain ⟨s,hs,hK',h⟩ := raw a c ha hc₀ (hle.trans hR) hsum
  exact ⟨s,hs,hK',h.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) he)⟩

end RadixSlope773

namespace RadixSlope773

/-- Relate the finite exponent `m` to the hypothesis `N^ν ≤ D`: take any
integer `m ≥ 1/ν` for positive `ν`. -/
theorem height_power_of_scale {H N D m : ℕ} {ν : ℝ} (hN : 1 ≤ N) (hH : H ≤ N)
    (hD : (N:ℝ)^ν ≤ D) (hm : 1 ≤ ν*(m:ℝ)) : H ≤ D^m := by
  have h : (H:ℝ) ≤ (D:ℝ)^m := calc
    _ ≤ (N:ℝ) := by exact_mod_cast hH
    _ = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (N:ℝ)^(ν*(m:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hm
    _ = ((N:ℝ)^ν)^m := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ (D:ℝ)^m := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hD _
  exact_mod_cast h

/-- Direct §2 to §3 specialization. If `H ≤ D^m`, it suffices to test arity
`16*m+3` at height `Nat.sqrt D`. For fixed `m`, the threshold on D and the
output costs are polynomials in K. The strict smallness is on `D*C*e`,
not on `H*e`; for `e = C₀ w / D` it reduces to `C*C₀*w<1`. -/
theorem dense_common_slope_sqrt {A : Finset ℤ} {θ : ℤ→ℝ} {H D m K : ℕ} {e : ℝ}
    (hA : 2 ≤ A.card) (hm : 0 < m) (hK : 0<K) (hdens : H ≤ K*A.card)
    (hsize : ∀ a∈A, |a|≤(H:ℤ)) (hcover : H ≤ D^m) (hD : 16 ≤ D)
    (hlarge : (heightFactor (8*m) K)^4 ≤ D) (he : 0≤e)
    (hsmall : (D:ℝ)*slopeCost (8*m) K*e < 1)
    (hrel : ShortRelations A θ (16*m+3) D.sqrt K e) :
    ∃ (S : ℕ) (v : ℝ) (T : Finset ℤ), 0<S ∧ S≤freqCap (8*m) K ∧ T⊆A ∧
      A.card≤K^2*T.card ∧ ∀ a∈T, Near (S*θ a-v*a) (slopeCost (8*m) K*e) := by
  let B := Nat.nthRoot 4 D
  have hb : 2 ≤ B := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).2 hD
  have hB4 : B^4 ≤ D := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hsucc : B+1 ≤ B^2 := by nlinarith [Nat.mul_le_mul_right B hb]
  have hDB : D ≤ B^8 := calc
    D ≤ (B+1)^4 := (Nat.lt_pow_nthRoot_add_one (by decide : 4 ≠ 0) D).le
    _ ≤ (B^2)^4 := Nat.pow_le_pow_left hsucc _
    _ = _ := by ring
  have hscale : H ≤ B^(8*m) := by
    rw [pow_mul]; exact hcover.trans (Nat.pow_le_pow_left hDB m)
  have hF : heightFactor (8*m) K ≤ B := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).2 hlarge
  have hR : B*heightFactor (8*m) K ≤ D.sqrt := Nat.le_sqrt'.2 (calc
    _ ≤ (B*B)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left B hF) _
    _ = B^4 := by ring
    _ ≤ D := hB4)
  have hBD : (B+1)*B ≤ D := calc
    _ ≤ B^2*B := Nat.mul_le_mul_right B hsucc
    _ = B^3 := by ring
    _ ≤ B^4 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ D := hB4
  have hBD' : ((B:ℝ)+1)*B ≤ D := by exact_mod_cast hBD
  apply dense_common_slope hA (show 0<8*m by omega) hK hdens hsize hscale he hR
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBD' (by positivity)) he).trans_lt hsmall
  · simpa only [show 2*(8*m+1)+1=16*m+3 by omega] using hrel

end RadixSlope773
