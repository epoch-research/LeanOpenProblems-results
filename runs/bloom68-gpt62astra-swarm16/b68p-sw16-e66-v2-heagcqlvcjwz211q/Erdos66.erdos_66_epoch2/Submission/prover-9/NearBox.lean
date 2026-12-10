import FormalConjecturesUtil

/-!
Finite packing and activation bounds for raw-context boxes with congruence-class clipping.
No assumption about independence, digit occupancy, or representation counts is used here.
-/

namespace Erdos66.NearBox
open Finset Real
noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Forgetting the middle digits leaves at most `E * L * H` possible raw contexts. -/
theorem card_box (s : Finset V) (era low top : V → ℕ) (E L H : ℕ)
    (hbox : ∀ v ∈ s, era v < E ∧ low v < L ∧ top v < H)
    (hinj : Set.InjOn (fun v => (era v, low v, top v)) ↑s) :
    s.card ≤ E * L * H := by
  let t := (range E) ×ˢ ((range L) ×ˢ range H)
  simpa [t, mul_assoc] using (card_le_card_of_injOn (s:=s) (t:=t)
      (fun v => (era v, low v, top v)) (by
    intro v hv
    simpa [t] using hbox v hv) hinj)

/-- On a fixed low residue, the low-part counting factor is `ceil(L/D)` rather than `L`. -/
theorem card_mod_box (s : Finset V) (era low top : V → ℕ) (E L H D r : ℕ)
    (hbox : ∀ v ∈ s, era v < E ∧ low v < L ∧ top v < H)
    (hinj : Set.InjOn (fun v => (era v, low v, top v)) ↑s) :
    (s.filter fun v => low v % D = r).card ≤ E * (L / D + 1) * H := by
  apply card_box _ era (fun v => low v / D) top _ _ _
  · intro v hv
    have hh := hbox v (mem_filter.mp hv).1
    exact ⟨hh.1, Nat.lt_succ_of_le (Nat.div_le_div_right hh.2.1.le), hh.2.2⟩
  · intro a ha b hb hab
    have ha' := mem_filter.mp ha
    have hb' := mem_filter.mp hb
    simp only [Prod.mk.injEq] at hab
    have habr := ha'.2.trans hb'.2.symm
    have hlow : low a = low b := by
      have h1 := Nat.mod_add_div (low a) D
      have h2 := Nat.mod_add_div (low b) D
      rw [habr, hab.2.1] at h1
      omega
    exact hinj ha'.1 hb'.1 (by simp [hab.1, hlow, hab.2.2])

/-- Expected mass of one residue class given a uniform activation bound. -/
theorem sum_mod_box (s : Finset V) (era low top : V → ℕ) (E L H D r : ℕ)
    (hbox : ∀ v ∈ s, era v < E ∧ low v < L ∧ top v < H)
    (hinj : Set.InjOn (fun v => (era v, low v, top v)) ↑s)
    (q : V → ℝ) (Q : ℝ) (hQ : 0 ≤ Q) (hq : ∀ v ∈ s, q v ≤ Q) :
    ∑ v ∈ s.filter (fun v => low v % D = r), q v ≤ E * ((L / D + 1 : ℕ):ℝ) * H * Q := by
  calc
    _ ≤ ∑ v ∈ s.filter (fun v => low v % D = r), Q := by
      gcongr with v hv
      exact hq v (mem_filter.mp hv).1
    _ = ((s.filter (fun v => low v % D = r)).card : ℝ) * Q := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hQ
      exact_mod_cast card_mod_box s era low top E L H D r hbox hinj

/-- Real-valued coarse bounds, with convenient slack constants.
`F` stands for the low-cut scale, asymptotic to `f * log N`. -/
structure Budget (E L H D : ℕ) (F : ℝ) : Prop where
  large : 64 ≤ F
  eras : (E : ℝ) ≤ exp (F/64)
  low : (L : ℝ) ≤ exp (65*F/64)
  high : (H : ℝ) ≤ exp (F/64)
  modulus : exp (63*F/64) ≤ (D : ℝ)

/-- Number of possible vertices (stronger than `exp(2F)`). -/
theorem card_budget (s : Finset V) (era low top : V → ℕ) (E L H D : ℕ)
    (hbox : ∀ v ∈ s, era v < E ∧ low v < L ∧ top v < H)
    (hinj : Set.InjOn (fun v => (era v, low v, top v)) ↑s) {F : ℝ} (h : Budget E L H D F) :
    (s.card : ℝ) ≤ exp (67*F/64) := by
  calc
    _ ≤ (E:ℝ) * L * H := by exact_mod_cast card_box s era low top E L H hbox hinj
    _ ≤ exp (F/64) * exp (65*F/64) * exp (F/64) := by gcongr <;> first | exact h.eras | exact h.low | exact h.high
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

/-- Per class, the probability-weighted number of eligible vertices is exponentially small. -/
theorem mass_budget (s : Finset V) (era low top : V → ℕ) (E L H D : ℕ) (r : ℕ)
    (hbox : ∀ v ∈ s, era v < E ∧ low v < L ∧ top v < H)
    (hinj : Set.InjOn (fun v => (era v, low v, top v)) ↑s) {F : ℝ} (h : Budget E L H D F)
    (q : V → ℝ) (hq : ∀ v ∈ s, q v ≤ exp (-(7*F)/16)) :
    ∑ v ∈ s.filter (fun v => low v % D = r), q v ≤ exp (-F/3) := by
  have hD : 0 < (D:ℝ) := lt_of_lt_of_le (exp_pos _) h.modulus
  have hLD : ((L/D : ℕ) : ℝ) ≤ (L:ℝ)/D := Nat.cast_div_le
  have hD' : (L:ℝ)/D ≤ exp (2*F/64) := by
    apply (div_le_iff₀ hD).2
    calc
      (L : ℝ) ≤ exp (65*F/64) := h.low
      _ = exp (2*F/64) * exp (63*F/64) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.modulus (exp_nonneg _)
  have hlarge := h.large
  have h1 : 1 ≤ exp (2*F/64) := one_le_exp (by linarith)
  have h2 : 2 ≤ exp (F/64) := le_trans (by linarith) (Real.add_one_le_exp (F/64))
  have hr : ((L/D+1 : ℕ) : ℝ) ≤ exp (3*F/64) := by
    push_cast
    calc
      _ ≤ 2 * exp (2*F/64) := by linarith
      _ ≤ exp (F/64) * exp (2*F/64) := by gcongr
      _ = _ := by rw [← exp_add]; congr 1; ring
  calc
    _ ≤ (E:ℝ) * ((L / D + 1 : ℕ):ℝ) * H * exp (-(7*F)/16) :=
      sum_mod_box s era low top E L H D r hbox hinj q _ (exp_nonneg _) hq
    _ ≤ exp (F/64) * exp (3*F/64) * exp (F/64) * exp (-(7*F)/16) := by
      gcongr <;> first | exact h.eras | exact hr | exact h.high
    _ ≤ _ := by rw [←exp_add, ←exp_add, ←exp_add, exp_le_exp]; linarith


/- ## Individual activation amounts.  `b` is a profile with `b x * sqrt x ≤ 1`
  (in the application the central-binomial coefficient profile). -/

/-- Uncapped mass of a raw context, with `K` mask colors and bottom/top periods `L`, `U`.
The `h`th top tile starts at `h * U`. -/
def rawMass (b : ℕ → ℝ) (K L U h : ℕ) : ℝ :=
  (K : ℝ) * sqrt ((U : ℝ)/L) * (b (h*U) * sqrt (log (h*U : ℕ)))

def activation (b : ℕ → ℝ) (K L U h : ℕ) : ℝ := min 1 (rawMass b K L U h)

theorem activation_mem {b : ℕ → ℝ} (hb : ∀ x, 0 ≤ b x) (K L U h : ℕ) :
    activation b K L U h ∈ Set.Icc 0 1 := by
  exact ⟨le_min zero_le_one (by unfold rawMass; exact mul_nonneg (by positivity) (mul_nonneg (hb _) (sqrt_nonneg _))), min_le_left _ _⟩

/-- `sqrt h` cancels the top-period factor, leaving only the product of the two raw
coordinate ranges in the denominator. -/
theorem rawMass_le {b : ℕ → ℝ} (hb : ∀ x, b x * sqrt x ≤ 1) (K : ℕ) {L U h : ℕ}
    (hL : 0 < L) (hU : 0 < U) (hh : 0 < h) :
    rawMass b K L U h ≤ (K : ℝ) * sqrt (log (h*U : ℕ)) / sqrt (L * h : ℕ) := by
  have hx : 0 < ((h*U : ℕ):ℝ) := by positivity
  have hpL : 0 < (L : ℝ) := by exact_mod_cast hL
  have hpU : 0 < (U : ℝ) := by exact_mod_cast hU
  have hph : 0 < (h : ℝ) := by exact_mod_cast hh
  have hb' := (le_div_iff₀ (sqrt_pos.2 hx)).2 (hb (h*U))
  rw [rawMass]
  calc
    _ ≤ K * sqrt ((U:ℝ)/L) * ((1 / sqrt (h*U : ℕ)) * sqrt (log (h*U:ℕ))) := by
      gcongr
    _ = _ := by
      push_cast
      rw [sqrt_div hpU.le, sqrt_mul hph.le, sqrt_mul hpL.le]
      field_simp [ne_of_gt (sqrt_pos.2 hpU), ne_of_gt (sqrt_pos.2 hpL), ne_of_gt (sqrt_pos.2 hph)]

/-- Activation bound when only the dyadic location of one member of a tile is known. -/
theorem rawMass_le_band {b : ℕ → ℝ} (hb : ∀ x, b x * sqrt x ≤ 1) (K : ℕ) {L U h X x : ℕ}
    (hL : 0 < L) (hU : 0 < U) (hh : 0 < h) (hX : 0 < X)
    (hx : X ≤ x) (hx' : x ≤ 2*X) (hx0 : h*U ≤ x) (hx1 : x < (h+1)*U) :
    rawMass b K L U h ≤ (K : ℝ) * sqrt (2 * log (2*X : ℕ) * ((U:ℝ)/L) / X) := by
  have h2 : X ≤ 2*(h*U) := by
    calc
      X ≤ x := hx
      _ ≤ (h+1)*U := hx1.le
      _ ≤ (h+h)*U := Nat.mul_le_mul_right U (by omega)
      _ = _ := by ring
  have hx'' : h*U ≤ 2*X := hx0.trans hx'
  have hxpos : 0 < ((h*U : ℕ):ℝ) := by positivity
  have hpL : 0 < (L : ℝ) := by exact_mod_cast hL
  have hpU : 0 < (U : ℝ) := by exact_mod_cast hU
  have hph : 0 < (h : ℝ) := by exact_mod_cast hh
  have hpX : 0 < (X : ℝ) := by exact_mod_cast hX
  have hlog : 0 ≤ log (2*X : ℕ) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*X by omega))
  have hlog' := log_le_log hxpos (show ((h*U : ℕ):ℝ) ≤ (2*X : ℕ) by exact_mod_cast hx'')
  have h2r : (X:ℝ) ≤ 2*(h*U) := by exact_mod_cast h2
  calc
    _ ≤ (K:ℝ) * sqrt (log (h*U:ℕ)) / sqrt (L*h:ℕ) := rawMass_le hb K hL hU hh
    _ ≤ _ := by
      rw [mul_div_assoc, ← sqrt_div (log_nonneg (by exact_mod_cast (show 1≤h*U from Nat.mul_pos hh hU)))]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sqrt_le_sqrt
      calc
        _ ≤ log (2*X : ℕ) / (L*h:ℕ) := div_le_div_of_nonneg_right hlog' (by positivity)
        _ ≤ _ := by
          push_cast
          push_cast at hlog
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left h2r hlog]

/-- The finite palette and logarithmic factor cost at most `exp(F/64)`. -/
theorem rawMass_budget {b : ℕ → ℝ} (hb : ∀ x, b x * sqrt x ≤ 1) (K : ℕ) {L U h : ℕ} {F : ℝ}
    (hU : 0 < U) (hh : 0 < h) (hF : 0 ≤ F)
    (hD : exp (63*F/64) ≤ (L:ℝ)) (hP : (K:ℝ)*sqrt (log (h*U:ℕ)) ≤ exp (F/64)) :
    rawMass b K L U h ≤ exp (-(7*F)/16) := by
  have hL' : 0 < (L:ℝ) := (exp_pos _).trans_le hD
  have hL : 0 < L := by exact_mod_cast hL'
  have hden : exp (63*F/128) ≤ sqrt (L*h:ℕ) := by
    rw [show 63*F/128 = (63*F/64)/2 by ring, exp_half]
    exact sqrt_le_sqrt (hD.trans (by exact_mod_cast (show L ≤ L*h from Nat.le_mul_of_pos_right _ hh)))
  calc
    _ ≤ (K:ℝ)*sqrt (log (h*U:ℕ)) / sqrt (L*h:ℕ) := rawMass_le hb K hL hU hh
    _ ≤ exp (F/64) / exp (63*F/128) := div_le_div₀ (exp_nonneg _) hP (exp_pos _) hden
    _ ≤ _ := by rw [←exp_sub, exp_le_exp]; linarith

theorem rawMass_eq_activation_of_budget {b : ℕ → ℝ} (hb : ∀ x, b x * sqrt x ≤ 1)
    (K : ℕ) {L U h : ℕ} {F : ℝ} (hU : 0 < U) (hh : 0 < h) (hF : 0 ≤ F)
    (hD : exp (63*F/64) ≤ (L:ℝ)) (hP : (K:ℝ)*sqrt (log (h*U:ℕ)) ≤ exp (F/64)) :
    activation b K L U h = rawMass b K L U h := by
  exact min_eq_right ((rawMass_budget hb K hU hh hF hD hP).trans (exp_le_one_iff.mpr (by linarith)))

/-- Exponential cost of a slab overflow when clipping at a fixed, absolute multiplicity.
`D` is the number of low residue classes. -/
theorem clip_overflow_le {D : ℕ} {F lam : ℝ} (hF : 0 ≤ F) (hD : (D:ℝ) ≤ exp (65*F/64))
    (hlam : 0 ≤ lam) (hmass : lam ≤ exp (-F/3)) :
    (D:ℝ) * lam^40 ≤ exp (-12*F) := by
  calc
    _ ≤ exp (65*F/64) * exp (-F/3)^40 := by gcongr
    _ = exp (65*F/64 + (40:ℕ)*(-F/3)) := by rw [exp_add, exp_nat_mul]
    _ ≤ _ := by rw [exp_le_exp]; norm_num; linarith

/-- The worst conceivable loss on an overflow is harmless in expectation, even before
skipping same-context contributions. -/
theorem clip_expectation_loss {F W p : ℝ} {n : ℕ} (hF : 0 ≤ F)
    (hp : p ≤ exp (-12*F)) (hW : 0 ≤ W) (hW' : W ≤ exp F) (hn : (n:ℝ) ≤ exp (67*F/64)) :
    ((n:ℝ)^2*W)*p ≤ exp (-8*F) := by
  calc
    _ ≤ ((n:ℝ)^2*W)*exp (-12*F) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (exp (67*F/64)^2*exp F)*exp (-12*F) := by gcongr
    _ = exp ((2:ℕ)*(67*F/64)+F-12*F) := by rw [sub_eq_add_neg,exp_add,exp_add,exp_nat_mul]; ring_nf
    _ ≤ _ := by rw [exp_le_exp]; norm_num; linarith

open Filter
/-- A negligible exponential bound is summable when the scale dominates logarithms. -/
theorem summable_exp_neg {F : ℕ → ℝ} (h : ∀ᶠ n : ℕ in atTop, 2 * log (n:ℝ) ≤ F n) :
    Summable (fun n : ℕ => exp (-F n)) := by
  apply (summable_one_div_nat_pow (p:=2) |>.2 (by decide)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn'
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  calc
    exp (-F n) ≤ exp (-(2*log (n:ℝ))) := exp_le_exp.mpr (neg_le_neg hn)
    _ = 1 / (n:ℝ)^2 := by rw [exp_neg, show (2:ℝ)*log n = (2:ℕ)*log n by norm_num, exp_nat_mul, exp_log hnpos, one_div]

end
end Erdos66.NearBox
