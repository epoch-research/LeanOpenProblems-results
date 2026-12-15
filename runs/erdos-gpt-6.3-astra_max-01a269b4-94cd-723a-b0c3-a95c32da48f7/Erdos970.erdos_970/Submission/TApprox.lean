import Submission.TDef

/-!
# From dyadic blocks to the one-step approximation

We first use closed upper endpoints for the prime sums and allow a real
logarithmic cutoff `u ≤ cap b t`. This makes the integral terms telescope
when halving `u`. Rapid decay controls both the last term of the telescoping
sum (below the first prime) and the possible endpoint prime when passing
back to the strict cutoff in `kids`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset

namespace ApproxAux
variable {f g : ℝ → ℝ}

/-- Natural error scale at a real logarithmic cutoff. -/
private def scale (k : ℕ) (t u : ℝ) := (u/t)^k / t^3

private lemma scale_nonneg (k : ℕ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    0 ≤ scale k t u := by unfold scale; positivity

/-- Taking one extra power of decay gives an error bound times `u`, on
precisely the domains where the two harmonic laws are positive. -/
private def Decays (f g : ℝ → ℝ) (k : ℕ) (D : ℝ) : Prop :=
  ∀ (b : Bool) (t u : ℝ), 0 < u → u ≤ t → (b = true → 2*u ≤ t) →
    |hg f g b (t/u) / t^2| ≤ D * scale k t u * u

private lemma decays (hl : Harm.Law f g) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ Decays f g k D := by
  obtain ⟨D, hD, hd⟩ := hl.decay (k+1)
  have bound (b : Bool) (s : ℝ) (hs : 1 ≤ s) (he : b = true → 2 ≤ s) :
      |hg f g b s| ≤ D / s^(k+1) := by
    cases b with
    | true =>
      change |f s| ≤ _
      rw [abs_of_pos (hl.fpos s (he rfl))]
      exact (le_add_of_nonneg_right (hl.gpos s hs).le).trans (hd s (he rfl))
    | false =>
      change |g s| ≤ _
      rw [abs_of_pos (hl.gpos s hs)]
      rcases le_total 2 s with h | h
      · exact (le_add_of_nonneg_left (hl.fpos s h).le).trans (hd s h)
      -- On [1,2], use the decay bound at 2 and the constancy of g.
      have hs' : 0 < s := by linarith
      calc
        g s = g 2 := by rw [hl.g3 _ hs (by linarith), hl.g3 2 (by norm_num) (by norm_num)]
        _ ≤ f 2 + g 2 := le_add_of_nonneg_left (hl.fpos _ le_rfl).le
        _ ≤ D / 2^(k+1) := hd 2 le_rfl
        _ ≤ D / s^(k+1) := div_le_div_of_nonneg_left hD.le (by positivity)
          (pow_le_pow_left₀ hs'.le h _)
  refine ⟨D, hD, ?_⟩
  intro b t u hu hut he
  have ht := hu.trans_le hut
  rw [abs_div, abs_of_pos (by positivity : 0 < t^2)]
  calc
    _ ≤ D / (t/u)^(k+1) / t^2 := div_le_div_of_nonneg_right
      (bound b _ ((one_le_div hu).mpr hut) (fun hb ↦ (le_div_iff₀ hu).mpr (he hb)))
      (sq_nonneg _)
    _ = D * scale k t u * u := by
      rw [div_eq_mul_inv D, ← inv_pow, inv_div, pow_succ]
      unfold scale
      ring

private lemma twice_le {b : Bool} {t u : ℝ} (hu : 0 < u) (hc : u ≤ cap b t) :
    2*u ≤ t := by
  cases b <;> simp [cap] at hc <;> linarith

/-- At the upper endpoint `u = log z` the extra factor `u` in `Decays`
is paid for by the divisor `z`. The child has at least half the parent's
residual logarithmic length, so changing the scale costs a constant. -/
private lemma endpoint {k : ℕ} {D : ℝ} (hD : 0 < D) (hd : Decays f g k D)
    {b : Bool} {t u y : ℝ} (hu : 0 < u) (hc : u ≤ cap b t) (hy : u ≤ y) :
    |hg f g (!b) ((t-u)/u) / (t-u)^2 / y| ≤ (D * 2^(k+3)) * scale k t u := by
  have h2 := twice_le hu hc
  have ht : 0 < t := by linarith
  have hhalf : t/2 ≤ t-u := by linarith
  have hchild : (!b) = true → 2*u ≤ t-u := by
    intro hb
    cases b with
    | true => simp at hb
    | false => simp [cap] at hc; linarith
  have hscale : scale k (t-u) u ≤ 2^(k+3) * scale k t u := by
    calc
      _ ≤ scale k (t/2) u := by
        have ht' : 0 < t-u := by linarith
        unfold scale
        gcongr
      _ = _ := by
        unfold scale
        rw [show u / (t/2) = 2 * (u/t) by ring, mul_pow, pow_add]
        ring
  have hy' := hu.trans_le hy
  have hs := scale_nonneg k ht hu
  rw [abs_div, abs_of_pos hy', div_le_iff₀ hy']
  calc
    _ ≤ D * scale k (t-u) u * u := hd (!b) _ _ hu (by linarith) hchild
    _ ≤ D * (2^(k+3) * scale k t u) * y :=
      mul_le_mul (mul_le_mul_of_nonneg_left hscale hD.le) hy hu.le (by positivity)
    _ = _ := by ring

/-- The sum with closed upper endpoint `exp u`. -/
private def closed (f g : ℝ → ℝ) (b : Bool) (t u : ℝ) :=
  ∑ p ∈ pr 0 (exp u), lawW f g (!b) (t - log p) p / p

private lemma pr_empty {u : ℝ} (hu : u < log 2) : pr 0 (exp u) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro p hp
  obtain ⟨hp, -, he⟩ := mem_pr.mp hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact (not_lt_of_ge (h2.trans he)) ((lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)).mp hu)

private lemma pr_split {u : ℝ} (hu : 0 < u) (w : ℕ → ℝ) :
    (∑ p ∈ pr 0 (exp u), w p) = (∑ p ∈ pr 0 (exp (u/2)), w p) +
      ∑ p ∈ pr (exp (u/2)) (exp u), w p := by
  have dis : Disjoint (pr 0 (exp (u/2))) (pr (exp (u/2)) (exp u)) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact (not_lt_of_ge (mem_pr.mp hp).2.2) (mem_pr.mp hq).2.1
  have hun : pr 0 (exp (u/2)) ∪ pr (exp (u/2)) (exp u) = pr 0 (exp u) := by
    ext p
    simp only [mem_union, mem_pr]
    constructor
    · rintro (⟨hp, h0, hle⟩ | ⟨hp, hlt, hle⟩)
      · exact ⟨hp, h0, hle.trans (exp_le_exp.mpr (by linarith))⟩
      · exact ⟨hp, (exp_pos _).trans hlt, hle⟩
    · rintro ⟨hp, h0, hle⟩
      rcases le_or_gt (p:ℝ) (exp (u/2)) with h|h
      · exact .inl ⟨hp, h0, h⟩
      · exact .inr ⟨hp, h, hle⟩
  rw [← sum_union dis, hun]

private lemma scale_half {k : ℕ} (hk : 1 ≤ k) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    scale k t (u/2) ≤ (1/2) * scale k t u := by
  have hp : (1/2:ℝ)^k ≤ 1/2 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (pow_one _)
  calc
    _ = (1/2:ℝ)^k * scale k t u := by
      unfold scale
      rw [show u/2/t = 1/2 * (u/t) by ring, mul_pow, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (scale_nonneg k ht hu)

/-- Combine the lower part (error constant `A`) and the next block
(error constant `C`). Halving the cutoff saves at least a factor of two. -/
private lemma combine {k : ℕ} (hk : 1 ≤ k) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {A C : ℝ} (hA : 1 ≤ A) (hC : 2*C ≤ A) {x y a d : ℝ}
    (hx : |x - a| ≤ A * scale k t (u/2))
    (hy : |y - (d - a)| ≤ C * (u/t)^k / t^3) :
    |x + y - d| ≤ A * scale k t u := by
  calc
    |x + y - d| = |(x - a) + (y - (d - a))| := by congr 1; ring
    _ ≤ A * scale k t (u/2) + C * scale k t u :=
      (abs_add_le _ _).trans (add_le_add hx (hy.trans_eq (mul_div_assoc _ _ _)))
    _ ≤ A * ((1/2) * scale k t u) + C * scale k t u :=
      add_le_add_left (mul_le_mul_of_nonneg_left (scale_half hk ht hu) (by linarith)) _
    _ = (A/2 + C) * scale k t u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (scale_nonneg k ht hu)

/-- Stop halving once `u < log 2`. `BlockInt` identifies each integral with
exactly the difference of consecutive values of the real-cutoff weight. -/
private lemma closed_approx (hi : BlockInt f g) (ha : BlockApprox f g)
    {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 < D) (hd : Decays f g k D) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (b : Bool) (t u : ℝ), 0 < u → u ≤ cap b t →
      |closed f g b t u - hg f g b (t/u) / t^2| ≤ A * scale k t u := by
  obtain ⟨C, hC, hblock⟩ := ha k hk
  let A := 2*C + D
  have hA : 1 ≤ A := by dsimp [A]; linarith
  refine ⟨A, hA, ?_⟩
  intro b t u hu hc
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u / log 2) (by norm_num : (1:ℝ) < 2)
  replace hn := (div_lt_iff₀ hlog).mp hn
  induction n generalizing u with
  | zero =>
    rw [pow_zero, one_mul] at hn
    have h2 := twice_le hu hc
    have ht : 0 < t := by linarith
    have h1 : u ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold closed
    rw [pr_empty hn, sum_empty, zero_sub, abs_neg]
    have hs := scale_nonneg k ht hu
    calc
      _ ≤ D * scale k t u * u := hd b t u hu (by linarith) (fun _ ↦ h2)
      _ ≤ D * scale k t u := mul_le_of_le_one_right (by positivity) h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hs
  | succ n ih =>
    rw [pow_succ] at hn
    have hlow := ih (u/2) (by linarith) (by linarith) (by linarith)
    have hhigh := hblock b t u hu hc
    rw [hi b t u hu hc] at hhigh
    unfold closed at hlow ⊢
    rw [pr_split hu]
    exact combine hk (by linarith [twice_le hu hc]) hu hA (by dsimp [A]; linarith) hlow hhigh

/-- Capping leaves the parent's weight unchanged: on even nodes the cap
is automatic, and on odd nodes the affected arguments lie in `[1,3]`. -/
private lemma capped_weight (hl : Harm.Law f g) {b : Bool} {t : ℝ} {z : ℕ}
    (h : Live b t z) :
    hg f g b (t / min (log z) (cap b t)) / t^2 = lawW f g b t z := by
  unfold lawW
  rcases le_total (log z) (cap b t) with hc|hc
  · rw [min_eq_left hc]
  cases b with
  | true => rw [min_eq_left (by simp [cap]; linarith [h.he rfl])]
  | false =>
    rw [min_eq_right hc]
    change g (t / (t/3)) / t^2 = g (t/log z) / t^2
    have ht := h.pos
    simp [cap] at hc
    have hg := hl.g3 (t/log z) ((one_le_div h.log_pos).mpr h.hu)
      ((div_le_iff₀ h.log_pos).mpr (by linarith))
    rw [show t/(t/3) = 3 by field_simp, hl.g3 3 (by norm_num) le_rfl, hg]

/-- The only possible discrepancy between the capped prime range and
`kids` is the strict endpoint `z` itself. -/
private lemma kids_eq {b : Bool} {t : ℝ} {z : ℕ} (h : Live b t z) :
    kids b t z = (pr 0 (exp (min (log z) (cap b t)))).erase z := by
  have hz : 0 < (z:ℝ) := Nat.cast_pos.mpr (by have := h.hz; omega)
  ext p
  rw [mem_kids, mem_erase, mem_pr]
  constructor
  · rintro ⟨hpz, hpr, hb⟩
    have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
    have hl : log p ≤ log z := log_le_log hp (Nat.cast_le.mpr hpz.le)
    refine ⟨hpz.ne, hpr, hp, (log_le_iff_le_exp hp).mp (le_min hl ?_)⟩
    cases b with
    | true => simp [cap]; linarith [h.he rfl]
    | false => simp [cap] at hb ⊢; linarith
  · rintro ⟨hpz, hpr, hp, he⟩
    have hl := (log_le_iff_le_exp hp).mpr he
    have hlz := hl.trans (min_le_left _ _)
    have hlc := hl.trans (min_le_right _ _)
    have hpz' : p ≤ z := Nat.cast_le.mp ((log_le_log_iff hp hz).mp hlz)
    refine ⟨lt_of_le_of_ne hpz' hpz, hpr, ?_⟩
    cases b with
    | true => exact .inl rfl
    | false => right; simp [cap] at hlc; linarith

private lemma erase_error {k : ℕ} {D : ℝ} (hD : 0 < D) (hd : Decays f g k D)
    {b : Bool} {t : ℝ} {z : ℕ} (h : Live b t z) :
    |up (lawW f g) b t z - closed f g b t (min (log z) (cap b t))| ≤
      D * 2^(k+3) * scale k t (log z) := by
  unfold up closed
  rw [kids_eq h]
  by_cases hp : z ∈ pr 0 (exp (min (log z) (cap b t)))
  · obtain ⟨-, hz, he⟩ := mem_pr.mp hp
    have hc := ((log_le_iff_le_exp hz).mpr he).trans (min_le_right _ _)
    rw [← sum_erase_add _ _ hp, sub_add_cancel_left, abs_neg]
    exact endpoint hD hd h.log_pos hc (log_le_self hz.le)
  · rw [erase_eq_of_notMem hp, sub_self, abs_zero]
    have hs := scale_nonneg k h.pos h.log_pos
    positivity

end ApproxAux
open ApproxAux

/-- The continuum law gives an approximately harmonic weight on the tree.
The bound is uniform even for very small `log z / t`. -/
theorem approx {f g : ℝ → ℝ} (hl : E970.Harm.Law f g) (hi : BlockInt f g)
    (ha : BlockApprox f g) : Approx f g := by
  intro k hk
  obtain ⟨D, hD, hd⟩ := decays hl k
  obtain ⟨A, hA, hclosed⟩ := closed_approx hi ha hk hD hd
  refine ⟨D * 2^(k+3) + A, hA.trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro b t z h _
  let u := min (log z) (cap b t)
  have ht := h.pos
  have hc : 0 < cap b t := by cases b <;> simp [cap] <;> positivity
  have hu : 0 < u := lt_min h.log_pos hc
  have hb := hclosed b t u hu (min_le_right _ _)
  have hw : hg f g b (t/u) / t^2 = lawW f g b t z := capped_weight hl h
  rw [hw] at hb
  -- Enlarging the capped cutoff back to log z only increases the error bound.
  have hs : scale k t u ≤ scale k t (log z) := by
    have huz : u ≤ log z := min_le_left _ _
    unfold scale
    gcongr
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hs (by linarith))
  refine (abs_sub_le _ (closed f g b t u) _).trans ?_
  refine (add_le_add (erase_error hD hd h) hb').trans_eq ?_
  unfold scale powW
  ring

end E970.Tree
