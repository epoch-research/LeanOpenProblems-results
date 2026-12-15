import Submission.Speed

/-! Local control of the meter, the lower cutoff, and the clock increments. -/
namespace Erdos66.Clock
open Filter Finset Real
noncomputable section

variable {H : ℕ → ℝ} {m : ℝ → ℕ} {D : ℕ → ℕ} {q : Params} {a b : ℕ}

private lemma term_le_lower (m : ℝ → ℕ) (hab : a ≤ b) :
    (a : ℝ) / m a ≤ lower m b :=
  le_sup' (f := fun j : ℕ ↦ (j : ℝ) / m j) (mem_range.mpr (Nat.lt_succ_of_le hab))

private lemma lower_le {x : ℝ} (h : ∀ j ≤ b, (j : ℝ) / m j ≤ x) : lower m b ≤ x := by
  apply sup'_le
  exact fun j hj ↦ h j (Nat.le_of_lt_succ (mem_range.mp hj))

/-- Taking the running maximum preserves the upper bound of one on the slope. -/
private lemma lower_lip (hm : Meter m H) (hab : a ≤ b) :
    lower m a ≤ lower m b ∧ lower m b - lower m a ≤ b - (a : ℝ) := by
  refine ⟨lower_le fun j hj ↦ term_le_lower m (hj.trans hab), sub_le_iff_le_add.mpr ?_⟩
  apply lower_le
  intro j hj
  have hba : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  rcases le_total j a with hja | haj
  · exact (term_le_lower m hja).trans (le_add_of_nonneg_left hba)
  have hm1 : (1 : ℝ) ≤ m a := by exact_mod_cast hm.2.1 a
  have hmon : (m a : ℝ) ≤ m j := Nat.cast_le.mpr (hm.1 (Nat.cast_le.mpr haj))
  calc
    (j : ℝ) / m j ≤ (b : ℝ) / m a :=
      div_le_div₀ (Nat.cast_nonneg b) (Nat.cast_le.mpr hj) (zero_lt_one.trans_le hm1) hmon
    _ = ((b : ℝ) - a) / m a + (a : ℝ) / m a := by rw [sub_div, sub_add_cancel]
    _ ≤ (b : ℝ) - a + lower m a := add_le_add (div_le_self hba hm1) (term_le_lower m le_rfl)

private lemma size_bounds {u : ℕ} (hq : Shape q.toScale u)
    (hu : (10 : ℝ)^9 ≤ u) (hb : (u : ℝ)^4 ≤ b) :
    100 ≤ q.c * b ∧ 2 * (u : ℝ) ≤ 9/10 * q.β * b := by
  have hu0 : 0 < (u : ℝ) := lt_of_lt_of_le (by norm_num) hu
  have hbu : ((10 : ℝ)^9)^2 * (u : ℝ)^2 ≤ b := by
    calc
      _ ≤ (u : ℝ)^2 * (u : ℝ)^2 := by gcongr
      _ = (u : ℝ)^4 := by ring
      _ ≤ _ := hb
  constructor
  · rw [Params.c, hq.2, width]
    push_cast
    field_simp
    linarith only [hbu]
  · rw [hq.1]
    field_simp
    linarith only [hbu, sq_nonneg (u : ℝ)]

/-- Both the level and its reciprocal are nearly constant down to the
lower end of the range where the clock is sampled. -/
private def Stable (m : ℝ → ℕ) (q : Params) (b : ℕ) : Prop :=
  ∀ x : ℝ, 9/10 * q.β * b ≤ x → x ≤ b →
    m b ≤ m x + 1 ∧ m x ≤ m b ∧ q.β ≤ 1 / (m x : ℝ) ∧ 1 / (m x : ℝ) ≤ 1001/1000 * q.β

private lemma meter_stable (hm : Meter m H) (hq : Shape q.toScale (m b))
    (hu : (10 : ℝ)^9 ≤ m b) (hstart : 2 * (m b : ℝ) ≤ 9/10 * q.β * b)
    (hsq : ∀ x : ℝ, (m b : ℝ) ≤ x → m (x*x) ≤ m x + 1) : Stable m q b := by
  intro x hlo hhi
  have hu0 : 0 < (m b : ℝ) := Nat.cast_pos.mpr (hm.2.1 b)
  have hux := hstart.trans hlo
  have hbxx : (b : ℝ) ≤ x * x := by
    calc
      _ ≤ 2 * (m b : ℝ) * x := by
        rw [hq.1] at hlo
        field_simp at hlo
        linarith only [hlo, Nat.cast_nonneg (α := ℝ) b]
      _ ≤ _ := mul_le_mul_of_nonneg_right hux (by linarith only [hu0, hux])
  have hmx : m b ≤ m x + 1 := (hm.1 hbxx).trans (hsq x (by linarith only [hu0, hux]))
  have hmb := hm.1 hhi
  have hx0 : 0 < (m x : ℝ) := Nat.cast_pos.mpr (hm.2.1 x)
  refine ⟨hmx, hmb, ?_, ?_⟩
  · rw [hq.1]
    exact one_div_le_one_div_of_le hx0 (Nat.cast_le.mpr hmb)
  · have hmx' : (m b : ℝ) ≤ m x + (1 : ℝ) := by exact_mod_cast hmx
    rw [hq.1]
    field_simp
    linarith only [hu, hmx']

private lemma lower_bounds (hm : Meter m H) (h : Stable m q b) (ha : q.Close a b) :
    999/1000 * q.β * b ≤ lower m a ∧ lower m a ≤ 1001/1000 * q.β * b ∧
      m b ≤ m a + 1 ∧ m a ≤ m b := by
  have hβ := q.hb
  have hb := Nat.cast_nonneg (α := ℝ) b
  have hsmall := mul_le_mul_of_nonneg_right q.hb' hb
  have ha' : 999/1000 * (b : ℝ) ≤ a := by
    have hc := ha.2
    unfold Params.α at hc
    linarith only [hc, hsmall, hb]
  have halo : 9/10 * q.β * b ≤ a := by linarith only [ha', hsmall, hb]
  obtain ⟨h1, h2, hlo, -⟩ := h a halo (Nat.cast_le.mpr ha.1)
  refine ⟨?_, ?_, h1, h2⟩
  · calc
      _ = 999/1000 * (b : ℝ) * q.β := by ring
      _ ≤ (a : ℝ) * (1 / (m a : ℝ)) := by gcongr
      _ = (a : ℝ) / m a := mul_one_div ..
      _ ≤ lower m a := term_le_lower m le_rfl
  · apply lower_le
    intro j hj
    have hjb : (j : ℝ) ≤ b := Nat.cast_le.mpr (hj.trans ha.1)
    rcases le_total (9/10 * q.β * b) (j : ℝ) with hbig | hsmall
    · have hhi := (h j hbig hjb).2.2.2
      calc
        _ = 1 / (m j : ℝ) * j := by rw [mul_comm, mul_one_div]
        _ ≤ 1001/1000 * q.β * b := by gcongr
    · have hm1 : (1 : ℝ) ≤ m j := by exact_mod_cast hm.2.1 j
      refine (div_le_self (Nat.cast_nonneg j) hm1).trans (hsmall.trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hβ.le) hb

/-- In the stable range, the two growth estimates translate to the chosen scale. -/
private lemma step_bounds (hq : Shape q.toScale (m b)) (h : Stable m q b) {i : ℕ}
    (hlo : 9/10 * q.β * b ≤ clock D i) (hhi : clock D i ≤ b)
    (hg : clock D i / (10^12 * (freq m D i : ℝ)) ≤ log (D i) ∧
      log (D i) ≤ clock D i / (10^8 * (freq m D i : ℝ))) :
    m b ≤ freq m D i + 1 ∧ freq m D i ≤ m b ∧
      100 * q.c * b ≤ log (D i) ∧ log (D i) ≤ q.α * b / 1000 := by
  have hβ := q.hb
  obtain ⟨h1, h2, h3, h4⟩ := h _ hlo hhi
  change q.β ≤ 1 / (freq m D i : ℝ) at h3
  change 1 / (freq m D i : ℝ) ≤ 1001/1000 * q.β at h4
  refine ⟨h1, h2, ?_, ?_⟩
  · have hc : q.c = q.β^2 / 10^16 := by
      rw [Params.c, hq.1, hq.2, width, div_pow, one_pow, div_div]
      push_cast
      ring
    calc
      _ ≤ (9/10 * q.β * b) * q.β / 10^12 := by
        rw [hc]
        linarith only [mul_nonneg (sq_nonneg q.β) (Nat.cast_nonneg (α := ℝ) b)]
      _ ≤ clock D i * (1 / (freq m D i : ℝ)) / 10^12 := by
        have : 0 ≤ clock D i := le_trans (by positivity) hlo
        gcongr
      _ = clock D i / (10^12 * (freq m D i : ℝ)) := by
        rw [mul_one_div, div_div, mul_comm (10^12 : ℝ)]
      _ ≤ log (D i) := hg.1
  · calc
      _ ≤ clock D i / (10^8 * (freq m D i : ℝ)) := hg.2
      _ = clock D i * (1 / (freq m D i : ℝ)) / 10^8 := by
        rw [mul_one_div, div_div, mul_comm (10^8 : ℝ)]
      _ ≤ (b : ℝ) * (1001/1000 * q.β) / 10^8 := by gcongr
      _ ≤ q.α * b / 1000 := by
        unfold Params.α
        linarith only [mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) b)]

/-- Even outside the stable range, late clock steps cannot increase the
clock by more than a tenth of its value. -/
private lemma small_step (hm : Meter m H) (hg : Growth m D) :
    ∀ᶠ i : ℕ in atTop, clock D (i+1) ≤ 11/10 * clock D i := by
  filter_upwards [hg.grow] with i hi
  have hpos (j : ℕ) : 0 < D j := lt_trans (by norm_num) (hg.odd j)
  have hp : 0 < ∏ j ∈ range i, D j := prod_pos fun j _ ↦ hpos j
  have hc : 0 ≤ clock D i := log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hp)
  have hs : clock D (i+1) = clock D i + log (D i) := by
    have := hpos i
    rw [clock, prod_range_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), clock]
  have hf : (1 : ℝ) ≤ freq m D i := by exact_mod_cast hm.2.1 (clock D i)
  have hstep : log (D i) ≤ clock D i / 10 :=
    hi.2.trans (div_le_div_of_nonneg_left hc (by norm_num) (by linarith only [hf]))
  rw [hs]
  linarith only [hstep]

theorem has_speed : HasSpeed := by
  intro H m D hm hg
  obtain ⟨T, hT⟩ := eventually_atTop.mp hm.2.2.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.grow.and (small_step hm hg))
  obtain ⟨C, hC⟩ := ((Iic N).image (clock D)).exists_le
  have ht : Tendsto (fun b : ℕ ↦ (m b : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hm.2.2.1.comp tendsto_natCast_atTop_atTop)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hm.2.2.2,
    ht.eventually (eventually_ge_atTop (10^9 : ℝ)), ht.eventually (eventually_ge_atTop T),
    ht.eventually (eventually_gt_atTop C)] with b hb hu ht' hc
  intro q hq
  obtain ⟨hhuge, hstart⟩ := size_bounds hq hu hb.2.1
  have h := meter_stable hm hq hu hstart (fun x hx ↦ (hT x (ht'.trans hx)).2.2)
  -- The entire initial clock segment is below the stable range, uniformly in q.
  have hearly (i : ℕ) (hi : i ≤ N) : clock D i < 9/10 * q.β * b := by
    have hpre := hC _ (mem_image_of_mem (clock D) (mem_Iic.mpr hi))
    linarith only [hpre, hc, hstart, Nat.cast_nonneg (α := ℝ) (m b)]
  refine ⟨hq, hhuge, fun _ ha ↦ lower_bounds hm h ha, fun _ ha ↦ lower_lip hm ha.1, ?_, ?_⟩
  · intro i hlo hhi
    have hi : N ≤ i := le_of_not_gt fun hi ↦ (hearly i hi.le).not_ge hlo
    exact step_bounds hq h hlo hhi (hN i hi).1
  · intro i hi
    rcases lt_or_ge i N with hlt | hge
    · linarith only [hearly (i+1) hlt, mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]
    · linarith only [hi, (hN i hge).2]

end
end Erdos66.Clock
