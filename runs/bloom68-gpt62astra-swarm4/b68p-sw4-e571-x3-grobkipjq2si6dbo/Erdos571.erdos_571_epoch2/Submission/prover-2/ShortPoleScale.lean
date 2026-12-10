import FormalConjecturesUtil

/-!
# Degree and mass scales for short-pole routing

The combinatorial input can use only natural numbers. `exists_nat_mass_scale`
turns an ordinary extremal upper bound into its strict mass hypothesis, uniformly
for every `m ≤ width * d` (including zero). `regular_of_nat_mass` takes a finite
route theorem with that hypothesis and supplies the real almost-regular bound
used by `Regularization.extremal_isBigO_of_almostRegular`. Its conclusion `P G`
can be `Nonempty (RLRoute H side L G)` or containment of a target graph.
-/

namespace Erdos571.ShortPoleScale

open Filter SimpleGraph

/-- The new degree exponent, not the edge exponent. -/
noncomputable abbrev sigma (L : ℕ) (β : ℝ) : ℝ := 1 / ((L : ℝ) + 1 - β)

theorem sigma_pos (L : ℕ) {β : ℝ} (hβ : β < 1) : 0 < sigma L β := by
  apply one_div_pos.mpr
  linarith [Nat.cast_nonneg (α := ℝ) L]

/-- No monotonicity of `e`, nor any condition on `e 0`. The finite exceptional
prefix is absorbed by `bound_of_isBigO_nat_atTop`; zero is handled separately. -/
theorem exists_uniform_bound {e : ℕ → ℕ} {p : ℝ}
    (he : Asymptotics.IsBigO atTop (fun m : ℕ => (e m : ℝ)) (fun m : ℕ => (m : ℝ) ^ p)) :
    ∃ B > (0 : ℝ), ∀ m : ℕ, (e m : ℝ) ≤ B * ((max m 1 : ℕ) : ℝ) ^ p := by
  obtain ⟨b, hb, h⟩ := Asymptotics.bound_of_isBigO_nat_atTop he
  refine ⟨max b (e 0 : ℝ), hb.trans_le (le_max_left ..), ?_⟩
  rintro (_ | m)
  · simp
  · have hm : (0 : ℝ) < m.succ := Nat.cast_pos.mpr (Nat.succ_pos m)
    have h' := h (x := m.succ) (Real.rpow_pos_of_pos hm p).ne'
    simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)] at h'
    rw [max_eq_left (Nat.succ_le_succ (Nat.zero_le m))]
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hm.le _))

/-- Quantitative core. `A` and `width` are arbitrary fixed natural multipliers;
`d₀` can include any finite degree cutoffs of the combinatorial theorem. -/
theorem exists_nat_mass_scale_of_bound {e : ℕ → ℕ} {β B : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hB : 0 ≤ B)
    (he : ∀ m : ℕ, (e m : ℝ) ≤ B * ((max m 1 : ℕ) : ℝ) ^ (1 + β))
    (L width A d₀ : ℕ) :
    ∃ C > (0 : ℝ), ∀ {n d : ℕ}, 0 < n → C * (n : ℝ) ^ sigma L β ≤ d →
      d₀ ≤ d ∧ ∀ m ≤ width * d, n * A * e m < d ^ (L + 2) := by
  let p := 1 + β
  let q := (L : ℝ) + 1 - β
  let w := max width 1
  let F := (A : ℝ) * B * (w : ℝ) ^ p
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let C := (d₀ : ℝ) + 1 + (F + 1) ^ q⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n d hn hd
  change C * (n : ℝ) ^ (1 / q) ≤ (d : ℝ) at hd
  rw [one_div] at hd
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 := Real.one_le_rpow (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n) (inv_nonneg.mpr hq.le)
  have hdC := (le_mul_of_one_le_right hC.le hn1).trans hd
  have hdlarge : (d₀ : ℝ) + 1 ≤ d :=
    (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity : 0 ≤ F + 1) _)).trans hdC
  have hd₁ : 1 ≤ d := Nat.one_le_cast.mp (by linarith [Nat.cast_nonneg (α := ℝ) d₀] : (1 : ℝ) ≤ d)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd₁
  have hscale : (F + 1) * (n : ℝ) ≤ (d : ℝ) ^ q := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hq).mp
    rw [Real.mul_rpow (by positivity) hn'.le]
    exact (mul_le_mul_of_nonneg_right
      (show (F + 1) ^ q⁻¹ ≤ C from le_add_of_nonneg_left (by positivity)) (by positivity)).trans hd
  refine ⟨by exact_mod_cast (show (d₀ : ℝ) ≤ d by linarith), fun m hm => ?_⟩
  have hwd : max m 1 ≤ w * d := max_le
    (hm.trans (Nat.mul_le_mul_right d (le_max_left ..)))
    (hd₁.trans (le_mul_of_one_le_left (Nat.zero_le d) (le_max_right ..)))
  have hmreal : ((max m 1 : ℕ) : ℝ) ^ p ≤ ((w : ℝ) * d) ^ p :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hwd) hp
  have he' : (e m : ℝ) ≤ B * (w : ℝ) ^ p * (d : ℝ) ^ p := calc
    (e m : ℝ) ≤ B * ((max m 1 : ℕ) : ℝ) ^ p := he m
    _ ≤ B * ((w : ℝ) * d) ^ p := mul_le_mul_of_nonneg_left hmreal hB
    _ = _ := by rw [Real.mul_rpow (by positivity) hdpos.le, mul_assoc]
  have hstrict : (n : ℝ) * F < (d : ℝ) ^ q := by linarith only [hn', hscale]
  have hsum : q + p = ((L + 2 : ℕ) : ℝ) := by dsimp [q, p]; push_cast; ring
  have H : (n : ℝ) * A * (e m : ℝ) < (d : ℝ) ^ (L + 2 : ℕ) := calc
    (n : ℝ) * A * (e m : ℝ) ≤ (n : ℝ) * A * (B * (w : ℝ) ^ p * (d : ℝ) ^ p) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = ((n : ℝ) * F) * (d : ℝ) ^ p := by dsimp [F]; ring
    _ < (d : ℝ) ^ q * (d : ℝ) ^ p := mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hdpos p)
    _ = _ := by rw [← Real.rpow_add hdpos, hsum, Real.rpow_natCast]
  exact_mod_cast H

/-- Take `e m := extremalNumber m H` and `width := 2 * K` in the route application. -/
theorem exists_nat_mass_scale {e : ℕ → ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (he : Asymptotics.IsBigO atTop (fun m : ℕ => (e m : ℝ)) (fun m : ℕ => (m : ℝ) ^ (1 + β)))
    (L width A d₀ : ℕ) :
    ∃ C > (0 : ℝ), ∀ {n d : ℕ}, 0 < n → C * (n : ℝ) ^ sigma L β ≤ d →
      d₀ ≤ d ∧ ∀ m ≤ width * d, n * A * e m < d ^ (L + 2) := by
  obtain ⟨B, hB, h⟩ := exists_uniform_bound he
  exact exists_nat_mass_scale_of_bound hβ₀ hβ₁ hB.le h L width A d₀

/-- The uncancelled finite mass condition is equivalent on every nonempty host. -/
theorem square_mass_iff {n A x M : ℕ} (hn : 0 < n) :
    n ^ 2 * A * x < n * M ↔ n * A * x < M := by
  rw [sq, mul_assoc n n A, mul_assoc n (n * A) x, Nat.mul_lt_mul_left hn]

/-- With a clean-mass lower bound `n*M ≤ den*S`, absorb its denominator in `A*den`.
This infers the strict comparison against `S` without dividing any naturals. -/
theorem square_mass_lt_of_lower {n A den x M S : ℕ} (hn : 0 < n)
    (hm : n * (A * den) * x < M) (hlower : n * M ≤ den * S) : n ^ 2 * A * x < S := by
  have ht : den * (n ^ 2 * A * x) < den * S := calc
    den * (n ^ 2 * A * x) = n * (n * (A * den) * x) := by ring
    _ < n * M := Nat.mul_lt_mul_of_pos_left hm hn
    _ ≤ den * S := hlower
  by_contra! h
  exact ht.not_ge (Nat.mul_le_mul_left den h)

/-- Variant for a *literal* natural quotient by `den > 0`. Merely clearing a
strict inequality is not valid for `Nat.div`; doubling and `d ≥ den` leave room
for truncation even when `e m = 0`. -/
theorem exists_nat_mass_scale_div {e : ℕ → ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (he : Asymptotics.IsBigO atTop (fun m : ℕ => (e m : ℝ)) (fun m : ℕ => (m : ℝ) ^ (1 + β)))
    (L width A d₀ den : ℕ) (hden : 0 < den) :
    ∃ C > (0 : ℝ), ∀ {n d : ℕ}, 0 < n → C * (n : ℝ) ^ sigma L β ≤ d →
      d₀ ≤ d ∧ ∀ m ≤ width * d, n * A * e m < d ^ (L + 2) / den := by
  obtain ⟨C, hC, h⟩ := exists_nat_mass_scale hβ₀ hβ₁ he L width (2 * A * den) (max d₀ den)
  refine ⟨C, hC, ?_⟩
  intro n d hn hd
  obtain ⟨hd', hm⟩ := h hn hd
  refine ⟨(le_max_left ..).trans hd', fun m hmw => ?_⟩
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hden]
  by_cases hx : n * A * e m = 0
  · simpa [hx] using (le_max_right d₀ den).trans (hd'.trans (Nat.le_self_pow (by omega : L + 2 ≠ 0) d))
  · calc (n * A * e m + 1) * den ≤ (n * A * e m + n * A * e m) * den :=
           Nat.mul_le_mul_right den (Nat.add_le_add_left (Nat.pos_of_ne_zero hx) _)
         _ = n * (2 * A * den) * e m := by ring
         _ ≤ _ := (hm m hmw).le

/-- Lift *any* natural scale implication to a real degree, using `⌊d⌋₊ ≥ d/2`.
In particular this works unchanged with the divided mass conclusion. -/
theorem floor_scale {P : ℕ → ℕ → Prop} {s : ℝ} (hs : 0 ≤ s)
    (hP : ∃ C > (0 : ℝ), ∀ {n d : ℕ}, 0 < n → C * (n : ℝ) ^ s ≤ d → P n d) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {d : ℝ}, 0 < n → C * (n : ℝ) ^ s ≤ d →
      1 ≤ d ∧ d / 2 ≤ (⌊d⌋₊ : ℝ) ∧ P n ⌊d⌋₊ := by
  obtain ⟨C, hC, h⟩ := hP
  refine ⟨2 * (C + 1), by positivity, ?_⟩
  intro n d hn hd
  have hn1 := Real.one_le_rpow (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n) hs
  have hd₁ : 1 ≤ d := by
    have := (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (C + 1)) hn1).trans hd
    linarith
  have hhalf := (Nat.div_two_lt_floor hd₁).le
  have hd' : C * (n : ℝ) ^ s ≤ (⌊d⌋₊ : ℝ) := calc
    _ ≤ (C + 1) * (n : ℝ) ^ s := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ d / 2 := by linarith only [hd]
    _ ≤ _ := hhalf
  exact ⟨hd₁, hhalf, h hn hd'⟩

/-- Real almost-regular cutoff with the strict natural mass conclusion at the floor. -/
theorem exists_floor_mass_scale {e : ℕ → ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (he : Asymptotics.IsBigO atTop (fun m : ℕ => (e m : ℝ)) (fun m : ℕ => (m : ℝ) ^ (1 + β)))
    (L width A d₀ : ℕ) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {d : ℝ}, 0 < n → C * (n : ℝ) ^ sigma L β ≤ d →
      1 ≤ d ∧ d / 2 ≤ (⌊d⌋₊ : ℝ) ∧ d₀ ≤ ⌊d⌋₊ ∧
        ∀ m ≤ width * ⌊d⌋₊, n * A * e m < ⌊d⌋₊ ^ (L + 2) :=
  floor_scale (sigma_pos L hβ₁).le (exists_nat_mass_scale hβ₀ hβ₁ he L width A d₀)

/-- A single natural degree in the real interval lies in the rounded natural interval. -/
theorem floor_degree_bounds {K d : ℝ} {k : ℕ} (hK : 0 ≤ K) (hd : 1 ≤ d)
    (hlo : d ≤ k) (hhi : (k : ℝ) ≤ K * d) : ⌊d⌋₊ ≤ k ∧ k ≤ ⌈2 * K⌉₊ * ⌊d⌋₊ := by
  refine ⟨Nat.floor_le_of_le hlo, (Nat.cast_le (α := ℝ)).mp ?_⟩
  rw [Nat.cast_mul]
  calc (k : ℝ) ≤ K * d := hhi
       _ ≤ K * (2 * (⌊d⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (by linarith [Nat.div_two_lt_floor hd]) hK
       _ = (2 * K) * (⌊d⌋₊ : ℝ) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

universe u

/-- From a finite dichotomy to a real almost-regular host theorem. `P` is opaque
so no representation of the desired route or graph copy is needed. Choose `A`
after `K`; fixed path-count factors or cleared denominators can all be folded into it.
For a finite theorem stated in cancelled form, use `(square_mass_iff hn).mp`. -/
theorem regular_of_nat_mass {e : ℕ → ℕ} {β : ℝ} {L : ℕ} {P : {V : Type u} → SimpleGraph V → Prop}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (he : Asymptotics.IsBigO atTop (fun m : ℕ => (e m : ℝ)) (fun m : ℕ => (m : ℝ) ^ (1 + β)))
    (finite : ∀ K : ℕ, 1 ≤ K → ∃ A d₀ : ℕ,
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        0 < Fintype.card V → d₀ ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K * d) →
        (∀ m ≤ 2 * K * d, Fintype.card V ^ 2 * A * e m < Fintype.card V * d ^ (L + 2)) → P G) :
    ∀ K : ℝ, 0 < K → ∃ C > (0 : ℝ),
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ),
        C * (Fintype.card V : ℝ) ^ sigma L β ≤ d →
        (∀ v, d ≤ G.degree v ∧ (G.degree v : ℝ) ≤ K * d) → P G := by
  intro K hK
  obtain ⟨A, d₀, hf⟩ := finite ⌈2 * K⌉₊ (Nat.one_le_ceil_iff.mpr (by positivity))
  obtain ⟨C, hC, h⟩ := exists_floor_mass_scale hβ₀ hβ₁ he L (2 * ⌈2 * K⌉₊) A d₀
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ d hd hv
  obtain ⟨hd₁, _, hfloor, hm⟩ := h Fintype.card_pos hd
  have hdeg v := floor_degree_bounds hK.le hd₁ (hv v).1 (hv v).2
  exact hf G Fintype.card_pos hfloor (fun v => (hdeg v).1) (fun v => (hdeg v).2)
    (fun m hmw => (square_mass_iff Fintype.card_pos).mpr (hm m hmw))

end Erdos571.ShortPoleScale
