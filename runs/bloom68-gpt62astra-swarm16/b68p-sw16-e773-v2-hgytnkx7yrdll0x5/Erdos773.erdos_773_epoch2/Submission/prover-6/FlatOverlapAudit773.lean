import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite divisor-selector proof for the good-frame arithmetic weight in FlatTailCRT773
§2. Independent of Submission and of asymptotic probability/number theoretic APIs. -/
namespace Erdos773.FlatOverlap
open Finset
variable {α : Type*}

/-- A variable divisor of both a fixed Q and F(x), at size at most M on a selected event,
can be averaged directly via the one-frame divisibility law; no conditioning on the event. -/
theorem divisorSelector (X : Finset α) (p : α → ℝ) (F r : α → ℕ) (A : α → Prop)
    [DecidablePred A] {Q M : ℕ} (hQ : Q ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x ∈ X, 0 ≤ p x)
    (hA : ∀ x ∈ X, A x → r x ≤ M ∧ r x ∣ Q ∧ r x ∣ F x)
    (law : ∀ t : ℕ, 0 < t → t ≤ M →
      (t : ℝ) * (∑ x ∈ X with t ∣ F x, p x) ≤ C) :
    (∑ x ∈ X, if A x then (r x : ℝ)*p x else 0) ≤ Q.divisors.card*C := by
  classical
  let D := Q.divisors.filter (· ≤ M)
  let Z := fun (x : α) (t : ℕ) => if t ∣ F x then (t : ℝ)*p x else 0
  have hn (x) (hx : x ∈ X) (t) : 0 ≤ Z x t := by
    dsimp [Z]; split_ifs <;> first | exact mul_nonneg (by positivity) (hp x hx) | rfl
  calc
    _ ≤ ∑ x ∈ X, ∑ t ∈ D, Z x t := by
      refine sum_le_sum (fun x hx => ?_)
      split_ifs with h
      · obtain ⟨hle, hdiv, hF⟩ := hA x hx h
        have hmem : r x ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hQ⟩,hle⟩
        have hsingle := single_le_sum (s := D) (fun t _ => hn x hx t) hmem
        simpa [Z,hF] using hsingle
      · exact sum_nonneg (fun t _ => hn x hx t)
    _ = ∑ t ∈ D, ∑ x ∈ X, Z x t := sum_comm
    _ ≤ ∑ _t ∈ D, C := by
      refine sum_le_sum (fun t ht => ?_)
      obtain ⟨hdiv,hle⟩ := mem_filter.mp ht
      have hpos := Nat.pos_of_mem_divisors hdiv
      have h := law t hpos hle
      simpa [Z, mul_sum, sum_filter, mul_ite] using h
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) hC

/-- Product of four moduli divided by their lcm: a sequential rather than a prime-by-prime
overlap encoding. -/
theorem overlap4 (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    a*b*c*d / (((a.lcm b).lcm c).lcm d) =
      a.gcd b * (a.lcm b).gcd c * ((a.lcm b).lcm c).gcd d := by
  apply Nat.div_eq_of_eq_mul_left (Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos ha hb) hc) hd)
  calc
    a*b*c*d = ((a.gcd b) * (a.lcm b)) * c * d := by rw [Nat.gcd_mul_lcm]
    _ = (a.gcd b) * (((a.lcm b).gcd c) * ((a.lcm b).lcm c)) * d := by
      rw [Nat.gcd_mul_lcm (a.lcm b) c]; ac_rfl
    _ = (a.gcd b * (a.lcm b).gcd c) *
        ((((a.lcm b).lcm c).gcd d) * (((a.lcm b).lcm c).lcm d)) := by
      rw [Nat.gcd_mul_lcm ((a.lcm b).lcm c) d]; ac_rfl
    _ = _ := by ac_rfl

/-- A one-line elementary bound for gcd with an lcm; no prime valuations required. -/
theorem gcd_lcm_dvd (a b c : ℕ) : a.gcd (b.lcm c) ∣ (a.gcd b)*(a.gcd c) :=
  (Nat.gcd_dvd_gcd_of_dvd_right a (Nat.lcm_dvd_mul b c)).trans
    (gcd_mul_dvd_mul_gcd a b c)

/-- Terminal selector satisfies the two simultaneous divisibilities; no coprimality needed. -/
theorem terminal_dvd (d₁ d₂ d₃ d₄ s₁ s₂ s₃ s₄ : ℕ) :
    (((d₁.gcd d₂).gcd d₃).gcd d₄ * ((s₁.lcm s₂).lcm s₃).gcd s₄) ∣ d₁ * ((s₁.lcm s₂).lcm s₃) ∧
    (((d₁.gcd d₂).gcd d₃).gcd d₄ * ((s₁.lcm s₂).lcm s₃).gcd s₄) ∣ d₄*s₄ := by
  constructor
  · exact mul_dvd_mul (((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)).trans (Nat.gcd_dvd_left ..))
      (Nat.gcd_dvd_left ..)
  · exact mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)

theorem gcd_lcm_le {a : ℕ} (ha : 0<a) (b c : ℕ) :
    a.gcd (b.lcm c) ≤ (a.gcd b)*(a.gcd c) :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ ha))
    (gcd_lcm_dvd ..)

abbrev pairOK (d s : α → ℕ) (B : ℕ) (i j : α) : Prop := (d i*s i).gcd (d j*s j) ≤ B
abbrev tr (P : Prop) [Decidable P] (r : ℕ) (p : ℝ) : ℝ := if P then (r:ℝ)*p else 0
abbrev W₂ (d s : α → ℕ) (B : ℕ) (p : α → ℝ) (i j : α) : ℝ :=
  tr (pairOK d s B i j) ((s i).gcd (s j)) (p j)
abbrev W₃ (d s : α → ℕ) (B : ℕ) (p : α → ℝ) (i j k : α) : ℝ :=
  tr (pairOK d s B i k ∧ pairOK d s B j k) (((s i).lcm (s j)).gcd (s k)) (p k)
abbrev W₄ (d s : α → ℕ) (B : ℕ) (p : α → ℝ) (i j k l : α) : ℝ :=
  tr (pairOK d s B i l ∧ pairOK d s B j l ∧ pairOK d s B k l)
    (((((d i).gcd (d j)).gcd (d k)).gcd (d l)) * ((((s i).lcm (s j)).lcm (s k)).gcd (s l))) (p l)

/-- The complete good-frame arithmetic bound, in a factored indicator form: W₂W₃W₄
imposes precisely the six good-pair tests, and its numeric part is `g * G * p₂ p₃ p₄`
by `overlap4`. `law` is the single-frame scaled divisibility bound at t≤M, `divcap` the
maximum divisor count through P⁴, p any nonnegative subprobability. -/
theorem goodFourOverlap (X : Finset α) (d s : α → ℕ) (p : α → ℝ)
    {B M P : ℕ} {C T : ℝ} (hB : 0<B) (hM : B^4 ≤ M) (hC : 0≤C) (hT : 0≤T)
    (hd : ∀ i ∈ X, 0<d i ∧ d i≤P) (hs : ∀ i ∈ X, 0<s i ∧ s i≤P)
    (hp : ∀ i ∈ X, 0≤p i) (hp' : ∑ i ∈ X, p i ≤ 1)
    (law : ∀ t : ℕ, 0<t → t≤M → (t:ℝ)*(∑ i ∈ X with t ∣ (d i*s i), p i) ≤ C)
    (divcap : ∀ Q : ℕ, Q ≤ P^4 → (Q.divisors.card:ℝ) ≤ T) :
    (∑ i ∈ X, p i * ∑ j ∈ X, W₂ d s B p i j * ∑ k ∈ X, W₃ d s B p i j k *
      ∑ l ∈ X, W₄ d s B p i j k l) ≤ (T*C)^3 := by
  classical
  have hTC : 0 ≤ T*C := mul_nonneg hT hC
  have B4 : B≤B^4 := Nat.le_pow (by decide)
  have B24 : B*B ≤ B^4 := by
    simpa only [pow_two] using Nat.pow_le_pow_right hB (show 2≤4 by decide)
  have pairSmall (i j : α) (hi : i∈X) (hij : pairOK d s B i j) :
      (s i).gcd (s j) ≤ B := by
    have h : ((s i).gcd (s j)) ∣ (d i*s i).gcd (d j*s j) :=
      gcd_dvd_gcd (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _
      (Nat.mul_pos (hd i hi).1 (hs i hi).1)) h).trans hij
  have selector (Q : ℕ) (hQ : 0<Q) (hle : Q≤P^4) (r : α → ℕ) (A : α → Prop)
      [DecidablePred A]
      (hA : ∀ x ∈ X, A x → r x ≤ M ∧ r x ∣ Q ∧ r x ∣ (d x*s x)) :
      (∑ x ∈ X, tr (A x) (r x) (p x)) ≤ T*C :=
    (divisorSelector X p _ r A hQ.ne' hC hp hA law).trans
      (mul_le_mul_of_nonneg_right (divcap Q hle) hC)
  have Z2 (i : α) (hi : i∈X) : (∑ j ∈ X, W₂ d s B p i j) ≤ T*C := by
    apply selector (s i) (hs i hi).1 ((hs i hi).2.trans (Nat.le_pow (by decide)))
    intro j hj hij
    exact ⟨(pairSmall i j hi hij).trans (B4.trans hM), Nat.gcd_dvd_left ..,
      (Nat.gcd_dvd_right ..).trans (Nat.dvd_mul_left ..)⟩
  have Z3 (i j : α) (hi : i∈X) (hj : j∈X) : (∑ k ∈ X, W₃ d s B p i j k) ≤ T*C := by
    have hP : 0<P := lt_of_lt_of_le (hs i hi).1 (hs i hi).2
    have hpast : (s i).lcm (s j) ≤ P^4 := calc
      _ ≤ s i*s j := Nat.lcm_le_mul (hs i hi).1 (hs j hj).1
      _ ≤ P^2 := by rw [pow_two]; exact Nat.mul_le_mul (hs i hi).2 (hs j hj).2
      _ ≤ P^4 := Nat.pow_le_pow_right hP (by decide)
    apply selector ((s i).lcm (s j)) (Nat.lcm_pos (hs i hi).1 (hs j hj).1) hpast
    rintro k hk ⟨hik,hjk⟩
    refine ⟨?_, Nat.gcd_dvd_left .., (Nat.gcd_dvd_right ..).trans (Nat.dvd_mul_left ..)⟩
    rw [Nat.gcd_comm _ (s k)]
    apply (gcd_lcm_le (hs k hk).1 ..).trans
    rw [Nat.gcd_comm (s k) (s i),Nat.gcd_comm (s k) (s j)]
    exact (Nat.mul_le_mul (pairSmall _ _ hi hik) (pairSmall _ _ hj hjk)).trans (B24.trans hM)
  have Z4 (i j k : α) (hi : i∈X) (hj : j∈X) (hk : k∈X) :
      (∑ l ∈ X, W₄ d s B p i j k l) ≤ T*C := by
    let L := ((s i).lcm (s j)).lcm (s k)
    have h12 := Nat.lcm_pos (hs i hi).1 (hs j hj).1
    have hL : L ≤ ((s i)*(s j))*(s k) :=
      (Nat.lcm_le_mul h12 (hs k hk).1).trans
        (Nat.mul_le_mul_right _ (Nat.lcm_le_mul (hs i hi).1 (hs j hj).1))
    have hQ : d i*L ≤ P^4 := calc
      d i*L ≤ d i*((s i*s j)*s k) := Nat.mul_le_mul_left _ hL
      _ ≤ P*((P*P)*P) := Nat.mul_le_mul (hd i hi).2
        (Nat.mul_le_mul (Nat.mul_le_mul (hs i hi).2 (hs j hj).2) (hs k hk).2)
      _ = P^4 := by ring
    apply selector (d i*L) (Nat.mul_pos (hd i hi).1 (Nat.lcm_pos h12 (hs k hk).1)) hQ
    rintro l hl ⟨hil,hjl,hkl⟩
    have hterminal := terminal_dvd (d i) (d j) (d k) (d l) (s i) (s j) (s k) (s l)
    refine ⟨?_, hterminal.1, hterminal.2⟩
    let g := (((d i).gcd (d j)).gcd (d k)).gcd (d l)
    have hg1 : g ∣ d i := ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)).trans (Nat.gcd_dvd_left ..)
    have hg : g ≤ B := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _
      (Nat.mul_pos (hd i hi).1 (hs i hi).1)) (Nat.dvd_gcd
        (hg1.trans (Nat.dvd_mul_right ..)) ((Nat.gcd_dvd_right ..).trans (Nat.dvd_mul_right ..)))).trans hil
    have hls : (s l).gcd L ≤ (B*B)*B := by
      refine (gcd_lcm_le (hs l hl).1 ..).trans (Nat.mul_le_mul ?_ ?_)
      · refine (gcd_lcm_le (hs l hl).1 ..).trans (Nat.mul_le_mul ?_ ?_)
        · rw [Nat.gcd_comm]; exact pairSmall _ _ hi hil
        · rw [Nat.gcd_comm]; exact pairSmall _ _ hj hjl
      · rw [Nat.gcd_comm]; exact pairSmall _ _ hk hkl
    change g * L.gcd (s l) ≤ M
    rw [Nat.gcd_comm L]
    exact (Nat.mul_le_mul hg hls).trans ((show B * (B*B*B) = B^4 by ring).symm ▸ hM)
  have bounds (i j k : α) (hk : k∈X) : 0 ≤ W₃ d s B p i j k := by
    dsimp [W₃,tr]; split_ifs <;> first | exact mul_nonneg (by positivity) (hp k hk) | rfl
  have bounds' (i j : α) (hj : j∈X) : 0 ≤ W₂ d s B p i j := by
    dsimp [W₂,tr]; split_ifs <;> first | exact mul_nonneg (by positivity) (hp j hj) | rfl
  have H3 (i j : α) (hi : i∈X) (hj : j∈X) :
      (∑ k ∈ X, W₃ d s B p i j k * ∑ l ∈ X, W₄ d s B p i j k l) ≤ (T*C)*(T*C) := calc
    _ ≤ ∑ k ∈ X, W₃ d s B p i j k * (T*C) := sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (Z4 i j k hi hj hk) (bounds i j k hk))
    _ = (∑ k ∈ X, W₃ d s B p i j k) * (T*C) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Z3 i j hi hj) hTC
  have H2 (i : α) (hi : i∈X) : (∑ j ∈ X, W₂ d s B p i j *
      ∑ k ∈ X, W₃ d s B p i j k * ∑ l ∈ X, W₄ d s B p i j k l) ≤ (T*C)*((T*C)*(T*C)) := calc
    _ ≤ ∑ j ∈ X, W₂ d s B p i j * ((T*C)*(T*C)) := sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (H3 i j hi hj) (bounds' i j hj))
    _ = (∑ j ∈ X, W₂ d s B p i j) * ((T*C)*(T*C)) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Z2 i hi) (mul_nonneg hTC hTC)
  calc
    _ ≤ ∑ i ∈ X, p i * ((T*C)*((T*C)*(T*C))) := sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (H2 i hi) (hp i hi))
    _ = (∑ i ∈ X, p i) * (T*C)^3 := by rw [← sum_mul]; ring
    _ ≤ (1:ℝ)*(T*C)^3 := mul_le_mul_of_nonneg_right hp' (by positivity)
    _ = _ := one_mul _

/-- Connect the factored weight to the literal product/lcm in the four-cycle. -/
theorem factoredWeight (d s : α → ℕ) (B : ℕ) (p : α → ℝ) (i j k l : α)
    (hi : 0<s i) (hj : 0<s j) (hk : 0<s k) (hl : 0<s l) :
    p i * (W₂ d s B p i j * (W₃ d s B p i j k * W₄ d s B p i j k l)) =
      if pairOK d s B i j ∧ (pairOK d s B i k ∧ pairOK d s B j k) ∧
        (pairOK d s B i l ∧ pairOK d s B j l ∧ pairOK d s B k l) then
        (p i*p j*p k*p l) * (((((d i).gcd (d j)).gcd (d k)).gcd (d l)):ℝ) *
        (((s i*s j*s k*s l)/((((s i).lcm (s j)).lcm (s k)).lcm (s l)):ℕ):ℝ)
      else 0 := by
  rw [overlap4 _ _ _ _ hi hj hk hl]
  dsimp only [W₂,W₃,W₄,tr]
  by_cases e₂ : pairOK d s B i j
  · by_cases e₃ : pairOK d s B i k ∧ pairOK d s B j k
    · by_cases e₄ : pairOK d s B i l ∧ pairOK d s B j l ∧ pairOK d s B k l
      · simp only [if_pos e₂,if_pos e₃,if_pos e₄,if_pos (And.intro e₂ (And.intro e₃ e₄)),Nat.cast_mul]; ring
      · simp [e₄]
    · simp [e₃]
  · simp [e₂]

end Erdos773.FlatOverlap
