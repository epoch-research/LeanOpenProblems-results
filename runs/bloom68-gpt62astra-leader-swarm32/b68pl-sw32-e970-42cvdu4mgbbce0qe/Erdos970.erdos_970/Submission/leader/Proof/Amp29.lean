import Submission.Proof.BankControl29
import Submission.Proof.W23

/-! Uniform price of the *literal* frozen Selberg coefficients.  The low and
high decompositions use the same original summand but freeze different slots.
The scalar bounds do not test which arm is tagged. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Amp29
open Finset HostFreeze29 Real Filter Asymptotics
open scoped ArithmeticFunction.Moebius Classical
noncomputable section

/-- All totient ratios on the polynomial span fit in one envelope.
The zero convention is Lean's `0 / 0 = 0`. -/
structure SpanBound (U H : ℝ) : Prop where
  one_le : 1 ≤ H
  ratio : ∀ n : ℕ, (n:ℝ) ≤ U → (n:ℝ) / n.totient ≤ H

theorem abs_mu (r : ℕ) : |(μ r : ℝ)| ≤ 1 := ResMob2.muR_bound r

theorem abs_weight (n : ℕ) : |weight n| ≤ (n:ℝ) / n.totient := by
  rw [weight,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg _),
    abs_of_nonneg (show 0 ≤ (n.totient:ℝ) from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (abs_mu n) (Nat.cast_nonneg n)).trans_eq (one_mul _))
    (Nat.cast_nonneg _)

theorem abs_rho (S : Set ℕ) (n : ℕ) : |BankControl29.rho S n| ≤ (n:ℝ) / n.totient := by
  rw [BankControl29.rho,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg _),
    abs_of_nonneg (show 0 ≤ (n.totient:ℝ) from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (ResMob2.muS_bound S n) (Nat.cast_nonneg n)).trans_eq
      (one_mul _)) (Nat.cast_nonneg _)

theorem abs_mass (j : ℕ) : |jMass j| ≤ 1 / (j.totient:ℝ) := by
  rw [jMass,abs_div,abs_pow,abs_of_nonneg (show 0 ≤ (j.totient:ℝ) from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (abs_mu j)) (Nat.cast_nonneg _)

theorem SpanBound.weight {U H : ℝ} (h : SpanBound U H) {n : ℕ} (hn : (n:ℝ) ≤ U) :
    |HostFreeze29.weight n| ≤ H := (abs_weight n).trans (h.ratio _ hn)

theorem SpanBound.off {U H : ℝ} (h : SpanBound U H) {K E : ℕ} (j : ℕ)
    (hK : (K:ℝ) ≤ U) (hE : (E:ℝ) ≤ U) : |offAmp j K E| ≤ H^2 / j.totient := by
  have h0 : 0 ≤ H := zero_le_one.trans h.one_le
  rw [offAmp,abs_mul,abs_mul]
  calc
    _ ≤ 1 / (j.totient:ℝ) * H * H := by
      gcongr
      · exact abs_mass j
      · exact h.weight hK
      · exact h.weight hE
    _ = _ := by ring

/-- A finite bank norm, including a harmless sentinel 1 for empty banks. -/
def bankB (S : Finset ℕ) : ℝ :=
  (insert 1 (S.image fun n ↦ |weight n|)).max' (insert_nonempty ..)

theorem bankB_one (S : Finset ℕ) : 1 ≤ bankB S := le_max' _ _ (mem_insert_self ..)

theorem bankB_mem {S : Finset ℕ} {n : ℕ} (hn : n ∈ S) : |weight n| ≤ bankB S := by
  unfold bankB
  apply le_max'
  exact mem_insert_of_mem (mem_image_of_mem _ hn)

theorem bankB_le {S : Finset ℕ} {H : ℝ} (h1 : 1 ≤ H) (hs : ∀ n ∈ S, |weight n| ≤ H) :
    bankB S ≤ H := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact h1
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact hs n hn

/-- The actual restricted weight of a variable bank; no size or support
conditions are required of its *argument*. -/
def masked (S : Finset ℕ) (n : ℕ) : ℝ := if n ∈ S then weight n else 0

theorem abs_masked (S : Finset ℕ) (n : ℕ) : |masked S n| ≤ bankB S := by
  by_cases hn : n ∈ S
  · simpa [masked,hn] using bankB_mem hn
  · simpa [masked,hn] using (zero_le_one.trans (bankB_one S))

theorem abs_coeff (C : Palette) (A : Arm) (j K N E p n : ℕ) :
    |BankControl29.coeff C A j K N E p n| ≤ bankB (restBank C A j K N) := by
  unfold BankControl29.coeff
  split_ifs with h
  · exact bankB_mem h.1
  · rw [abs_zero]; exact zero_le_one.trans (bankB_one _)

theorem rest_le {U H : ℝ} (h : SpanBound U H) (C : Palette) (A : Arm) (j K : ℕ)
    {N : ℕ} (hN : (N:ℝ) ≤ U) : bankB (restBank C A j K N) ≤ H := by
  apply bankB_le h.one_le
  intro n hn
  have hm : n ∈ Icc 1 N := (mem_filter.mp hn).1
  exact h.weight ((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hN)

theorem tag_weight {C : Palette} {A : Arm} {j K p : ℕ} (hp : p ∈ tagBank C A j K) :
    |weight p| ≤ 2 := by
  have hm : p ∈ bank C A := (mem_filter.mp hp).1
  cases ha : A.tagged with
  | false => simp [bank,ha] at hm; simp [hm]
  | true =>
    have hprime := C.prime p (by simpa [bank,ha] using hm)
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hprime.two_le
    apply (abs_weight p).trans
    rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le,Nat.cast_one]
    exact (div_le_iff₀ (by linarith)).2 (by linarith)

/-- One common algebraic form; the last two arguments are the two
frozen unary slots. `K` denotes the entire product `g*r`, not `g*r²`. -/
def frozenPref (j k r K E E' a b : ℕ) : ℝ :=
  (μ r : ℝ) * offAmp j K E * offAmp k K E' * weight a * weight b

/-- Parentheses used by `shellPref * axisPref` in the dyadic reindexing. -/
theorem frozenPref_eq (j k r K E E' a b : ℕ) : frozenPref j k r K E E' a b =
    ((μ r : ℝ) * (offAmp j K E * offAmp k K E')) * (weight a * weight b) := by
  simp only [frozenPref,mul_assoc]

theorem SpanBound.pref {U H : ℝ} (h : SpanBound U H) (j k r : ℕ) {K E E' a b : ℕ}
    (hK : (K:ℝ) ≤ U) (he : (E:ℝ) ≤ U) (he' : (E':ℝ) ≤ U)
    (ha : (a:ℝ) ≤ U) (hb : (b:ℝ) ≤ U) :
    |frozenPref j k r K E E' a b| ≤ H^6 / ((j.totient:ℝ)*k.totient) := by
  simp only [frozenPref,abs_mul]
  have h0 : 0 ≤ H := zero_le_one.trans h.one_le
  calc
    _ ≤ 1 * (H^2 / j.totient) * (H^2 / k.totient) * H * H := by
      gcongr
      · exact abs_mu r
      · exact h.off j hK he
      · exact h.off k hK he'
      · exact h.weight ha
      · exact h.weight hb
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

namespace Low
/-- Both tags frozen; variables are the two cofactors. -/
def Pref (g r E E' p p' j k : ℕ) := frozenPref j k r (g*r) E E' p p'
/-- f393 right coefficient bound, constant across the entire box. -/
def B (C : Palette) (right : Arm) (k K N : ℕ) := bankB (restBank C right k K N)
/-- The actual integer-window coefficient, usable as either `a` or `b` in f393. -/
def coef (C : Palette) (D : Arm) (j K N E p : ℕ) (m : ℤ) :=
  BankControl29.coeff C D j K N E p m.toNat

theorem coef_bound (C : Palette) (D : Arm) (j K N E p : ℕ) (m : ℤ) :
    |coef C D j K N E p m| ≤ B C D j K N := abs_coeff ..

/-- Exact source required by f412, even outside positive dyads. -/
theorem source (C : Palette) (D : Arm) {j K N E p : ℕ} (hj : 0 < j) (hK : 0 < K)
    (hE : 0 < E) (hp : 0 < p) (m : ℤ) : coef C D j K N E p m =
      if m ∈ Icc (BankControl29.low D j K E p : ℤ) (BankControl29.high D j K N E p : ℤ)
      then BankControl29.rho (BankControl29.allowed C D j K) m.toNat else 0 := by
  simp only [coef,BankControl29.coeff_eq C D hj hK hE hp,mem_Icc]
  have hl : 0 < BankControl29.low D j K E p := Nat.succ_pos _
  split_ifs <;> first | rfl | omega

/-- Ledger bound; the left cofactor is *not* charged to `Pref * B`.
It carries the AP cancellation separately. -/
theorem price {U H : ℝ} (h : SpanBound U H) (C : Palette) (right : Arm)
    (j k : ℕ) {g r E E' p p' N : ℕ} (hK : ((g*r:ℕ):ℝ) ≤ U)
    (he : (E:ℝ) ≤ U) (he' : (E':ℝ) ≤ U) (hp : (p:ℝ) ≤ U) (hp' : (p':ℝ) ≤ U)
    (hN : (N:ℝ) ≤ U) :
    |Pref g r E E' p p' j k| * B C right k (g*r) N ≤ H^7 / ((j.totient:ℝ)*k.totient) := by
  calc
    _ ≤ (H^6 / ((j.totient:ℝ)*k.totient)) * H := mul_le_mul
      (h.pref j k r hK he he' hp hp') (rest_le h C right k _ hN)
      (zero_le_one.trans (bankB_one _)) (by positivity)
    _ = _ := by ring
end Low

namespace High
/-- The right tag AND right cofactor are frozen.  The left tag and cofactor
are the two separate variables, with only the mixed `Slab` test remaining. -/
def Pref (g r E E' p' t j k : ℕ) := frozenPref j k r (g*r) E E' p' t

def A (C : Palette) (left : Arm) (j K : ℕ) := bankB (tagBank C left j K)
def B (C : Palette) (left : Arm) (j K N : ℕ) := bankB (restBank C left j K N)
def a (C : Palette) (left : Arm) (j K : ℕ) := masked (tagBank C left j K)
def b (C : Palette) (left : Arm) (j K N : ℕ) := masked (restBank C left j K N)

theorem a_bound (C : Palette) (left : Arm) (j K p : ℕ) :
    |a C left j K p| ≤ A C left j K := abs_masked ..
theorem b_bound (C : Palette) (left : Arm) (j K N n : ℕ) :
    |b C left j K N n| ≤ B C left j K N := abs_masked ..

theorem A_le (C : Palette) (left : Arm) (j K : ℕ) : A C left j K ≤ 2 :=
  bankB_le (by norm_num) fun _ hp ↦ tag_weight hp

theorem price {U H : ℝ} (h : SpanBound U H) (C : Palette) (left : Arm)
    (j k : ℕ) {g r E E' p' t N : ℕ} (hK : ((g*r:ℕ):ℝ) ≤ U)
    (he : (E:ℝ) ≤ U) (he' : (E':ℝ) ≤ U) (hp' : (p':ℝ) ≤ U) (ht : (t:ℝ) ≤ U)
    (hN : (N:ℝ) ≤ U) :
    |Pref g r E E' p' t j k| * A C left j (g*r) * B C left j (g*r) N ≤
      (2 * H^7) / ((j.totient:ℝ)*k.totient) := by
  have h0 : 0 ≤ H := zero_le_one.trans h.one_le
  calc
    _ ≤ (H^6 / ((j.totient:ℝ)*k.totient)) * 2 * H := by
      apply mul_le_mul _ (rest_le h C left j _ hN) (zero_le_one.trans (bankB_one _))
        (by positivity)
      exact mul_le_mul (h.pref j k r hK he he' hp' ht) (A_le ..)
        (zero_le_one.trans (bankB_one _)) (by positivity)
    _ = _ := by ring
end High

/-- An individual coefficient from `shellBlock`, with *both* bank and slab
tests. Off-bank indices are already frozen. -/
def entry (C : Palette) (left right : Arm) (N g r E E' p n p' t j k : ℕ) : ℝ :=
  if (p,n) ∈ pairBank C left j (g*r) N E ∧ (p',t) ∈ pairBank C right k (g*r) N E'
  then (μ r : ℝ) * amp j (g*r) E p n * amp k (g*r) E' p' t else 0

theorem low_entry (C : Palette) (left right : Arm) (N g r E E' p n p' t j k : ℕ) :
    entry C left right N g r E E' p n p' t j k =
      if p ∈ tagBank C left j (g*r) ∧ p' ∈ tagBank C right k (g*r) then
        Low.Pref g r E E' p p' j k * Low.coef C left j (g*r) N E p n *
          Low.coef C right k (g*r) N E' p' t else 0 := by
  simp only [entry,pairBank,mem_filter,mem_product,Low.coef,Int.toNat_natCast,BankControl29.coeff]
  split_ifs
  all_goals first | (exfalso; tauto) | (simp only [Low.Pref,frozenPref,amp,offAmp,mul_zero,zero_mul] <;> ring)

theorem high_entry (C : Palette) (left right : Arm) (N g r E E' p n p' t j k : ℕ) :
    entry C left right N g r E E' p n p' t j k =
      if (p',t) ∈ pairBank C right k (g*r) N E' ∧ Slab left j (g*r) N E (p*n) then
        High.Pref g r E E' p' t j k * High.a C left j (g*r) p * High.b C left j (g*r) N n
      else 0 := by
  simp only [entry,pairBank,mem_filter,mem_product,High.a,High.b,masked]
  split_ifs
  all_goals first | (exfalso; tauto) | (simp only [High.Pref,frozenPref,amp,offAmp,mul_zero,zero_mul] <;> ring)

/-- Link the priced coefficient to the original two-arm `shellBlock`, for
an arbitrary signed kernel, without any dyadic or analytical assumption. -/
theorem shell_entries (C : Palette) (left right : Arm) (R g r j k : ℕ) (D : ℕ → ℝ) :
    let K := g*r
    let N := R/K
    shellBlock C left right R g r j k D =
      ∑ E ∈ offBank C left j K N, ∑ E' ∈ offBank C right k K N,
      ∑ a ∈ pairBank C left j K N E, ∑ b ∈ pairBank C right k K N E',
        entry C left right N g r E E' a.1 a.2 b.1 b.2 j k *
          D (offMod C g r E E' * matchMod C g r a.1 a.2 b.1 b.2) := by
  dsimp only [shellBlock,pnSum]
  simp_rw [mul_sum]
  refine sum_congr rfl fun E _ ↦ sum_congr rfl fun E' _ ↦
    sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  simp only [entry,Prod.mk.eta,ha,hb,and_self,if_true,amp,offAmp]
  ring

/-- Pointwise version: `N` (the original shell cutoff) need not be inside the
span, as long as the particular argument is. -/
theorem SpanBound.coef {U H : ℝ} (h : SpanBound U H) (C : Palette) (D : Arm)
    (j K N E p : ℕ) {n : ℕ} (hn : (n:ℝ) ≤ U) : |BankControl29.coeff C D j K N E p n| ≤ H := by
  unfold BankControl29.coeff
  split_ifs
  · exact h.weight hn
  · rw [abs_zero]; exact zero_le_one.trans h.one_le

theorem SpanBound.masked {U H : ℝ} (h : SpanBound U H) (S : Finset ℕ) {n : ℕ}
    (hn : (n:ℝ) ≤ U) : |Amp29.masked S n| ≤ H := by
  unfold Amp29.masked
  split_ifs
  · exact h.weight hn
  · rw [abs_zero]; exact zero_le_one.trans h.one_le

/-- Envelope version of `Low.price`: valid with arbitrary original cofactor
cutoff and just the window `t ≤ U`, by `SpanBound.coef`. -/
theorem SpanBound.pref_B {U H : ℝ} (h : SpanBound U H) (j k r : ℕ) {K E E' a b : ℕ}
    (hK : (K:ℝ) ≤ U) (he : (E:ℝ) ≤ U) (he' : (E':ℝ) ≤ U)
    (ha : (a:ℝ) ≤ U) (hb : (b:ℝ) ≤ U) {B : ℝ} (hB : B ≤ H) :
    |frozenPref j k r K E E' a b| * B ≤ H^7 / ((j.totient:ℝ)*k.totient) := by
  have h0 := zero_le_one.trans h.one_le
  calc
    _ ≤ |frozenPref j k r K E E' a b| * H := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    _ ≤ (H^6 / ((j.totient:ℝ)*k.totient)) * H :=
      mul_le_mul_of_nonneg_right (h.pref j k r hK he he' ha hb) h0
    _ = _ := by ring

/-- For moderate/far floor bounds both cofactors have an absolute price. -/
theorem Low.total {U H : ℝ} (h : SpanBound U H) (C : Palette) (left right : Arm)
    (j k : ℕ) {g r E E' p p' N : ℕ} (hK : ((g*r:ℕ):ℝ) ≤ U)
    (he : (E:ℝ) ≤ U) (he' : (E':ℝ) ≤ U) (hp : (p:ℝ) ≤ U) (hp' : (p':ℝ) ≤ U)
    (hN : (N:ℝ) ≤ U) :
    |Low.Pref g r E E' p p' j k| * Low.B C left j (g*r) N * Low.B C right k (g*r) N ≤
      H^8 / ((j.totient:ℝ)*k.totient) := by
  have h0 := zero_le_one.trans h.one_le
  calc
    _ ≤ (H^7 / ((j.totient:ℝ)*k.totient)) * H :=
      mul_le_mul (h.pref_B j k r hK he he' hp hp' (rest_le h C left j _ hN))
        (rest_le h C right k _ hN) (zero_le_one.trans (bankB_one _)) (by positivity)
    _ = _ := by ring

/-- In an occupied frozen key even its tag, whose *whole* tagBank need not
be small, is on the physical cofactor span. -/
theorem key_span {C : Palette} {D : Arm} {j K N E p n : ℕ} (h : (E,p,n) ∈ keys C D j K N) :
    E ≤ N ∧ p ≤ N ∧ n ≤ N := by
  simp only [keys,mem_filter,mem_product] at h
  obtain ⟨⟨hE,_,hn⟩,sl⟩ := h
  obtain ⟨hE0,hEN⟩ := mem_Icc.mp (mem_filter.mp hE).1
  obtain ⟨hn0,hnN⟩ := mem_Icc.mp (mem_filter.mp hn).1
  exact ⟨hEN, (Nat.le_mul_of_pos_right p hn0).trans
    ((Nat.le_mul_of_pos_left _ hE0).trans sl.1),hnN⟩

theorem keys_iff {C : Palette} {D : Arm} {j K N E p n : ℕ} :
    (E,p,n) ∈ keys C D j K N ↔ E ∈ offBank C D j K N ∧ (p,n) ∈ pairBank C D j K N E := by
  simp only [keys,pairBank,mem_filter,mem_product]; tauto

/-- For true shell cutoff `R/K`, occupancy and a bound on `R` alone supply
both numerical span hypotheses to `Aux.occupied`. -/
theorem span_from_R {C : Palette} {D : Arm} {j K R E p n : ℕ} {U : ℝ}
    (h : (E,p,n) ∈ keys C D j K (R/K)) (hR : (R:ℝ) ≤ U) :
    (K:ℝ) ≤ U ∧ ((R/K:ℕ):ℝ) ≤ U := by
  have hE := (keys_iff.mp h).1
  have hN : 0 < R/K := (mem_Icc.mp (mem_filter.mp hE).1).1.trans (key_span h).1
  exact ⟨(Nat.cast_le.mpr (Nat.div_pos_iff.mp hN).2).trans hR,
    (Nat.cast_le.mpr (Nat.div_le_self R K)).trans hR⟩

/-- Exact numerical endpoint supplied by f321. -/
def RatioInput : Prop := ∃ c > (0:ℝ), ∀ n : ℕ, 0 < n →
  (n:ℝ) / n.totient ≤ c * (1 + log (1 + log n))

/-- A *single* bank envelope on every `n ≤ Y^d`, with `X = log Y`.
The exponent `d` need not be integral. -/
def cap (c X : ℝ) := c * (1 + log X)

theorem spans_of_ratio (hratio : RatioInput) {d : ℝ} (hd : 0 ≤ d) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ Y : ℝ, 0 < Y → 1 ≤ log Y → SpanBound (Y^d) (cap c (log Y)) := by
  obtain ⟨c₀,hc₀,h⟩ := hratio
  let c := max 1 (c₀ * (1 + log (1+d)))
  have hc : 1 ≤ c := le_max_left ..
  refine ⟨c,hc,?_⟩
  intro Y hY hX
  have hlogX := Real.log_nonneg hX
  have hQ : 0 < 1+d := by linarith
  have hlogQ : 0 ≤ log (1+d) := Real.log_nonneg (by linarith)
  have hcap : 1 ≤ cap c (log Y) := one_le_mul_of_one_le_of_one_le hc (by linarith)
  refine ⟨hcap,?_⟩
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simpa using (zero_le_one.trans hcap)
  have hn0 : (0:ℝ) < n := by exact_mod_cast h0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h0
  have hlog := Real.log_le_log hn0 hn
  rw [Real.log_rpow hY] at hlog
  have hsize : 1 + log n ≤ (1+d) * log Y := by linarith
  have hll := Real.log_le_log (by linarith [Real.log_nonneg hn1]) hsize
  rw [Real.log_mul hQ.ne' (by linarith)] at hll
  calc
    _ ≤ c₀ * (1 + log (1 + log n)) := h n h0
    _ ≤ c₀ * ((1 + log (1+d)) * (1 + log (log Y))) := by
      apply mul_le_mul_of_nonneg_left _ hc₀.le
      nlinarith [mul_nonneg hlogQ hlogX]
    _ ≤ cap c (log Y) := by
      rw [←mul_assoc,cap]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)

/-- Unconditional polynomial-span envelope from the original W23 theorem. -/
theorem spans {d : ℝ} (hd : 0 ≤ d) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ Y : ℝ, 0 < Y → 1 ≤ log Y → SpanBound (Y^d) (cap c (log Y)) :=
  spans_of_ratio Masked23.ratio_loglog hd

/-- Any fixed power of the log of `X` is affordable at *any* positive
power of `X`, with arbitrary fixed real leading coefficient. -/
theorem log_price_littleO (c : ℝ) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦ c * (1+log X)^J) =o[atTop] fun X ↦ X^ε := by
  have hO : (fun X : ℝ ↦ (1+log X)^J) =O[atTop] fun X ↦ (log X)^J := by
    apply IsBigO.of_bound ((2:ℝ)^J)
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1] with X hX
    have hx : 0 ≤ log X := by linarith
    simp only [Real.norm_of_nonneg (show 0 ≤ (1+log X)^J by positivity),
      Real.norm_of_nonneg (pow_nonneg hx J), ←mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hl : (fun X : ℝ ↦ (log X)^J) =o[atTop] fun X ↦ X^ε := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (J:ℝ) hε
  exact (hO.trans_isLittleO hl).const_mul_left c

/-- Chosen before the palette, arms, bank cutoffs, Fourier variables and box
keys. `X` is exactly `log Y`, not a dyadic row length or a new free scale. -/
structure Aux (d c ε Y : ℝ) : Prop where
  large : 1 ≤ log Y
  span : SpanBound (Y^d) (cap c (log Y))
  budget : 2 * (cap c (log Y))^8 ≤ (log Y)^ε

theorem eventually_aux {d : ℝ} (hd : 0 ≤ d) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {ε : ℝ}, 0 < ε → ∀ᶠ Y : ℝ in atTop, Aux d c ε Y := by
  obtain ⟨c,hc,hs⟩ := spans hd
  refine ⟨c,hc,?_⟩
  intro ε hε
  have hO := (log_price_littleO (2*c^8) 8 hε).comp_tendsto tendsto_log_atTop
  have hev := hO.def (c := (1:ℝ)) one_pos
  filter_upwards [hev,tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)]
    with Y hb hX hY
  refine ⟨hX,hs Y hY hX,?_⟩
  have h0 : 0 ≤ c := zero_le_one.trans hc
  have hx : 0 ≤ log Y := zero_le_one.trans hX
  have hx' := Real.log_nonneg hX
  simp only [Function.comp_apply,Real.norm_of_nonneg (by positivity :
    0 ≤ 2*c^8 * (1+log (log Y))^8),Real.norm_of_nonneg (Real.rpow_nonneg hx ε),one_mul] at hb
  simpa only [cap,mul_pow,mul_assoc] using hb

namespace Aux
variable {d c ε Y : ℝ} (u : Aux d c ε Y)
include u

/-- Exact `|pref| B` price for f393, with the universal envelope as `B`.
Apply `u.span.coef` to bound `b(t)` even if only the current dyad is short. -/
theorem low_B (j k : ℕ) {g r E E' p p' : ℕ} (hK : ((g*r:ℕ):ℝ) ≤ Y^d)
    (he : (E:ℝ) ≤ Y^d) (he' : (E':ℝ) ≤ Y^d) (hp : (p:ℝ) ≤ Y^d) (hp' : (p':ℝ) ≤ Y^d)
    {B : ℝ} (hB : B ≤ cap c (log Y)) :
    |Low.Pref g r E E' p p' j k| * B ≤ c^7 * (1+log (log Y))^7 / ((j.totient:ℝ)*k.totient) := by
  simpa only [Low.Pref,cap,mul_pow] using u.span.pref_B j k r hK he he' hp hp' hB

/-- Literal finite right-bank norm can be used instead of the envelope. -/
theorem low (C : Palette) (right : Arm) (j k : ℕ) {g r E E' p p' N : ℕ}
    (hK : ((g*r:ℕ):ℝ) ≤ Y^d) (he : (E:ℝ) ≤ Y^d) (he' : (E':ℝ) ≤ Y^d)
    (hp : (p:ℝ) ≤ Y^d) (hp' : (p':ℝ) ≤ Y^d) (hN : (N:ℝ) ≤ Y^d) :
    |Low.Pref g r E E' p p' j k| * Low.B C right k (g*r) N ≤
      c^7 * (1+log (log Y))^7 / ((j.totient:ℝ)*k.totient) :=
  u.low_B j k hK he he' hp hp' (rest_le u.span C right k _ hN)

/-- Window-only high bound. Take `A = 2`, `B = cap c (log Y)` or use the
actual magnitudes in either slot. No cap on the *whole* varying banks is needed. -/
theorem high_AB (j k : ℕ) {g r E E' p' t : ℕ} (hK : ((g*r:ℕ):ℝ) ≤ Y^d)
    (he : (E:ℝ) ≤ Y^d) (he' : (E':ℝ) ≤ Y^d) (hp' : (p':ℝ) ≤ Y^d) (ht : (t:ℝ) ≤ Y^d)
    {A B : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 2) (hB : B ≤ cap c (log Y)) :
    |High.Pref g r E E' p' t j k| * A * B ≤
      (2*c^7) * (1+log (log Y))^7 / ((j.totient:ℝ)*k.totient) := by
  have hH := zero_le_one.trans u.span.one_le
  calc
    _ = (|High.Pref g r E E' p' t j k| * B) * A := by ring
    _ ≤ ((cap c (log Y))^7 / ((j.totient:ℝ)*k.totient)) * 2 :=
      mul_le_mul (u.span.pref_B j k r hK he he' hp' ht hB) hA hA0 (by positivity)
    _ = _ := by rw [cap,mul_pow]; ring

/-- Both variable high axes included, not merely the frozen `Pref`. -/
theorem high (C : Palette) (left : Arm) (j k : ℕ) {g r E E' p' t N : ℕ}
    (hK : ((g*r:ℕ):ℝ) ≤ Y^d) (he : (E:ℝ) ≤ Y^d) (he' : (E':ℝ) ≤ Y^d)
    (hp' : (p':ℝ) ≤ Y^d) (ht : (t:ℝ) ≤ Y^d) (hN : (N:ℝ) ≤ Y^d) :
    |High.Pref g r E E' p' t j k| * High.A C left j (g*r) * High.B C left j (g*r) N ≤
      (2*c^7) * (1+log (log Y))^7 / ((j.totient:ℝ)*k.totient) := by
  exact u.high_AB j k hK he he' hp' ht (zero_le_one.trans (bankB_one _))
    (High.A_le ..) (rest_le u.span C left j _ hN)

/-- On genuine occupied triples all the individual size checks collapse to
`K = gr` and the bank cutoff `N`. No relation between the two tags is used. -/
theorem occupied {C : Palette} {left right : Arm} {j k g r N E E' p n p' t : ℕ}
    (hK : ((g*r:ℕ):ℝ) ≤ Y^d) (hN : (N:ℝ) ≤ Y^d)
    (hl : (E,p,n) ∈ keys C left j (g*r) N) (hr : (E',p',t) ∈ keys C right k (g*r) N) :
    |Low.Pref g r E E' p p' j k| * Low.B C right k (g*r) N ≤
        c^7*(1+log (log Y))^7 / ((j.totient:ℝ)*k.totient) ∧
    |Low.Pref g r E E' p p' j k| * Low.B C left j (g*r) N * Low.B C right k (g*r) N ≤
        (log Y)^ε / ((j.totient:ℝ)*k.totient) ∧
    |High.Pref g r E E' p' t j k| * High.A C left j (g*r) * High.B C left j (g*r) N ≤
        (log Y)^ε / ((j.totient:ℝ)*k.totient) := by
  obtain ⟨hE,hp,_⟩ := key_span hl
  obtain ⟨hE',hp',ht⟩ := key_span hr
  have cast {v : ℕ} (hv : v ≤ N) : (v:ℝ) ≤ Y^d := (Nat.cast_le.mpr hv).trans hN
  have hb := u.budget
  have hle : (cap c (log Y))^7 ≤ (cap c (log Y))^8 := pow_le_pow_right₀ u.span.one_le (by decide)
  exact ⟨u.low C right j k hK (cast hE) (cast hE') (cast hp) (cast hp') hN,
    (Low.total u.span C left right j k hK (cast hE) (cast hE') (cast hp) (cast hp') hN).trans
      (div_le_div_of_nonneg_right (by linarith [show 0 ≤ (cap c (log Y))^8 by positivity]) (by positivity)),
    (High.price u.span C left j k hK (cast hE) (cast hE') (cast hp') (cast ht) hN).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
end Aux

/-- Turn a normalized scalar price into a genuine absolute log-power budget. -/
theorem drop_totients {P Z : ℝ} (hz : 0 ≤ Z) {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (h : P ≤ Z / ((j.totient:ℝ)*k.totient)) : P ≤ Z :=
  h.trans (div_le_self hz (one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hj)) (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hk))))

/-- Absorb the coefficient price in a per-volume saving before summing boxes.
`A,B` may be the actual low/high bank norms; `V` is the actual volume. -/
theorem spend {X e s V pref A B Z : ℝ} (hX : 0 < X) (hV : 0 ≤ V)
    (hp : |pref| * A * B ≤ X^e) (hk : |Z| ≤ (A*B) * V / X^(s+e)) :
    |pref * Z| ≤ V / X^s := by
  have hxs := Real.rpow_pos_of_pos hX s
  have hxe := Real.rpow_pos_of_pos hX e
  rw [abs_mul]
  calc
    _ ≤ |pref| * ((A*B)*V/X^(s+e)) := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = (|pref| * A*B) * (V / X^(s+e)) := by ring
    _ ≤ X^e * (V / X^(s+e)) := mul_le_mul_of_nonneg_right hp
      (div_nonneg hV (Real.rpow_nonneg hX.le _))
    _ = _ := by rw [Real.rpow_add hX]; field_simp

/-- The same spending rule for complex coefficients/subtotals or a bounded
scalar action. Only the two displayed norms enter. -/
theorem spend_norm {𝕜 V : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup V]
    [SMulZeroClass 𝕜 V] [IsBoundedSMul 𝕜 V] {X e s vol A B : ℝ} {w : 𝕜} {z : V}
    (hX : 0 < X) (hV : 0 ≤ vol) (hp : ‖w‖ * A * B ≤ X^e)
    (hz : ‖z‖ ≤ (A*B) * vol / X^(s+e)) : ‖w • z‖ ≤ vol / X^s := by
  apply (norm_smul_le ..).trans
  simpa only [abs_mul,abs_of_nonneg (norm_nonneg _)] using
    (spend (pref:=‖w‖) (Z:=‖z‖) hX hV (by simpa using hp) (by simpa using hz))

end
end Erdos970.Amp29
