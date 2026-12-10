import Submission.E66Time

/-! # Calendar arithmetic for the physical far-tail split

On a target dyad `[2^k,2^(k+1))`, discard the small physical prefix up to
`quarter k`. This file does **not** count pairs in that prefix or establish any
monitor probability. It shows when the prefix fits in a new x half, and sums the
per-old-era key counts divided by supplied monitor denominators at the correct
uniform exponential scale for the remaining sites. -/

set_option autoImplicit false
namespace E66TimeFar
open E66Time Finset Filter
open scoped Topology

def quarter (k : ℕ) : ℕ := 2^(k/4)
def lastSite (k : ℕ) : ℕ := 2^(k+1)-1
def oldEras (C : Calendar) (k : ℕ) := Icc (C.era (quarter k)) (C.era (lastSite k))
/-- A binary exponent; in a natural-exponential bound use `saving * log 2`. -/
def saving (level : ℕ → ℕ) (k : ℕ) := k / (80 * pieces level k.log2)
def keys (C : Calendar) (tags : ℕ → ℕ) (e : ℕ) := tags (E66Time.round C.N e) * (C.macros e).card

private theorem quarter_tendsto : Tendsto quarter atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (Nat.tendsto_div_const_atTop (by decide : 4≠0))
private theorem last_tendsto : Tendsto lastSite atTop atTop := tendsto_atTop_mono
  (fun k => show k ≤ 2^(k+1)-1 by have := Nat.lt_pow_self (n := k+1) (a := 2) (by decide); omega) tendsto_id
private theorem log_tendsto : Tendsto Nat.log2 atTop atTop := tendsto_atTop.mpr fun m =>
  (eventually_ge_atTop (2^m)).mono fun n hn => (Nat.le_log2 ((pow_pos (by decide) m).trans_le hn).ne').mpr hn

variable {C : Calendar} {level : ℕ → ℕ}

theorem mem_oldEras {a k : ℕ} (ha : quarter k ≤ a) (hb : a < 2^(k+1)) : C.era a ∈ oldEras C k :=
  mem_Icc.mpr ⟨C.era_mono ha,C.era_mono (show a ≤ 2^(k+1)-1 by omega)⟩

/-- Any polynomial multiplier and round-level cost at `log₂ k` are negligible
compared to the new far tilt exponent. -/
theorem cost_le_saving (hd : PolyBound (pieces level)) {f : ℕ → ℕ} (hf : PolyBound f) (m : ℕ) :
    ∀ᶠ k in atTop, m*f k.log2 ≤ saving level k := by
  have H := (((PolyBound.const (80*m)).mul hd).mul hf).eventually_lt_pow_div (by decide : 0 < 1)
  filter_upwards [log_tendsto.eventually H,eventually_ge_atTop 1] with k hk hk₁
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 80) (pieces_pos level k.log2))).mpr
  calc m*f k.log2*(80*pieces level k.log2) = 80*m*pieces level k.log2*f k.log2 := by ring
       _ ≤ 2^k.log2 := by simpa using hk.le
       _ ≤ k := Nat.log2_self_le (by omega)

theorem saving_tendsto (hd : PolyBound (pieces level)) : Tendsto (saving level) atTop atTop :=
  tendsto_atTop.mpr fun m => by simpa using cost_le_saving hd (PolyBound.const 1) m

/-- All possible right summands `b≥2^(k-1)` have large enough half in bits for
`a≤2^(k/4)`. Uniform in `b`, not only at one end of the dyad. -/
theorem prefix_fits (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n) (hg : Tendsto level atTop atTop)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L) :
    ∀ᶠ k in atTop, ∀ b, 2^(k-1) ≤ b → quarter k ≤ 2^(C.half (C.era b)) := by
  have hdg : Tendsto (pieces level) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hg
  have H : ∀ᶠ b in atTop, b.log2 ≤ 3*C.half (C.era b) := by
    filter_upwards [h.eventually_scale hj hd hN hL,(hdg.comp h.round_era_tendsto).eventually_ge_atTop 5] with b hb hp
    let n := E66Time.round C.N (C.era b)
    have hn := hb.2.2; rw [Calendar.log2_age] at hn
    have hx := (Nat.mul_le_mul_right (width level n) hp).trans (pieces_mul_width hj n).le
    have hy := (h.half_band (C.era b)).1; change 2^n ≤ _ at hy; change _ < 5*width level n at hn; omega
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop (b₀+2)] with k hk b hb
  have hpos := (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le hb
  have hk' := (Nat.le_log2 hpos.ne').mpr hb
  have hx : b₀ ≤ b := (show b₀ ≤ k-1 by omega).trans ((Nat.lt_pow_self (n := k-1) (by decide)).le.trans hb)
  have := hb₀ b hx
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- All OLD eras occurring above the prefix, not just the era of the new summand.
Their number is at most the round-prefix count (polynomial in `log₂ k`). -/
theorem old_window (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n) (hm : Monotone level)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L) :
    ∀ᶠ k in atTop, (oldEras C k).card ≤ first C.N (k.log2+1) ∧
      ∀ e ∈ oldEras C k, let w := width level (E66Time.round C.N e)
        k ≤ 40*pieces level k.log2*w ∧ 2*saving level k ≤ w := by
  have hs := h.eventually_scale hj hd hN hL
  filter_upwards [quarter_tendsto.eventually hs,last_tendsto.eventually hs,eventually_ge_atTop 1] with k hq ht hk
  let lo := E66Time.round C.N (C.era (quarter k)); let hi := E66Time.round C.N (C.era (lastSite k))
  have hlo := hq.2.1; change (2^(k/4) : ℕ).log2 ≤ 9*2^lo at hlo; rw [Nat.log2_two_pow] at hlo
  have hhi := ht.1; change 2*2^hi ≤ (lastSite k).log2 at hhi
  have hp := Nat.one_le_two_pow (n := k+1)
  have hlast : (lastSite k).log2 < k+1 := (Nat.log2_lt (by unfold lastSite; rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega)).mpr (by unfold lastSite; omega)
  have hi' : hi ≤ k.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  constructor
  · apply le_trans (card_le_card (t := range (first C.N (k.log2+1))) ?_) (card_range _).le
    intro e he; apply mem_range.mpr
    have hx := (mem_Icc.mp he).2
    exact hx.trans_lt ((round_bounds C.N_pos _).2.trans_le ((first_strictMono C.N_pos).monotone (Nat.add_le_add_right hi' 1)))
  · intro e he
    let r := E66Time.round C.N e; let d := pieces level k.log2
    have h₀ : lo ≤ r := round_mono _ (mem_Icc.mp he).1
    have h₁ : r ≤ k.log2 := (round_mono _ (mem_Icc.mp he).2).trans hi'
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) h₀
    have hscale : k ≤ 40*2^r := by have := Nat.one_le_two_pow (n := r); omega
    have hdim : pieces level r ≤ d := Nat.pow_le_pow_right (by decide) (hm h₁)
    have hbound := (Nat.mul_le_mul_right (width level r) hdim); rw [pieces_mul_width hj] at hbound
    have hsav : (80*d)*saving level k ≤ k := Nat.mul_div_le ..
    refine ⟨by rw [Nat.mul_assoc]; exact hscale.trans (Nat.mul_le_mul_left _ hbound),?_⟩
    apply Nat.le_of_mul_le_mul_left (c := 40*d) _ (Nat.mul_pos (by decide : 0 < 40) (pieces_pos level k.log2))
    calc 40*d*(2*saving level k) = 80*d*saving level k := by ring
         _ ≤ k := hsav
         _ ≤ 40*(d*width level r) := hscale.trans (Nat.mul_le_mul_left _ hbound)
         _ = _ := by ring

/-- One monitor-denominator estimate *per era*. Allow any subset of the old eras
(e.g. the many-promoted ones). The probabilities themselves are supplied by the
caller; the size of the era menu and the conversion to a single exponential
bound are proved, not assumed. -/
theorem far_sum (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n) (hm : Monotone level)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L)
    {tags : ℕ → ℕ} (ht : PolyBound tags) :
    ∀ᶠ k in atTop, ∀ I ⊆ oldEras C k, ∀ D : ℕ → ℕ,
      (∀ e ∈ I, 2^(6*width level (E66Time.round C.N e)) ≤ D e) →
      ∑ e ∈ I, (keys C tags e:ℝ)/D e ≤ 1/(2:ℝ)^(saving level k) := by
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp (h.round_exposure hj hd hN hL ht)
  filter_upwards [old_window h hj hm hd hN hL,(h.round_era_tendsto.comp quarter_tendsto).eventually_ge_atTop r₀,
    cost_le_saving hd hN.prefix_succ 1] with k hk hr hcard
  intro I hI D hD
  let U := saving level k
  have hnum : I.card ≤ 2^U := ((card_le_card hI).trans hk.1).trans <| le_trans
    (by simpa only [first,one_mul] using hcard) (Nat.lt_pow_self (by decide)).le
  have hterm e (he : e∈I) : (keys C tags e:ℝ)/D e ≤ 1/(2:ℝ)^(2*U) := by
    let r := E66Time.round C.N e
    have hw := (hk.2 e (hI he)).2
    have hr' : r₀ ≤ r := hr.trans (round_mono _ (mem_Icc.mp (hI he)).1)
    have hslot := slot_lt C.N_pos e
    have hsingle : (C.macros e).card ≤ ∑ u ∈ range (C.N r), (C.macros (flat C.N r u)).card := by
      simpa only [r, flat_round_slot C.N_pos e] using (single_le_sum (f := fun u => (C.macros (flat C.N r u)).card)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hslot))
    have hx : keys C tags e * 2^(2*U) ≤ D e :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsingle) (Nat.pow_le_pow_right (by decide) hw)).trans ((hr₀ r hr').trans (hD e he))
    have hpos : 0 < D e := (pow_pos (by decide) _).trans_le (hD e he)
    apply (div_le_div_iff₀ (by exact_mod_cast hpos) (by positivity)).mpr; rw [one_mul]; exact_mod_cast hx
  calc ∑ e ∈ I, (keys C tags e:ℝ)/D e ≤ ∑ _e ∈ I, 1/(2:ℝ)^(2*U) := sum_le_sum hterm
       _ = I.card * (1/(2:ℝ)^(2*U)) := by simp
       _ ≤ 2^U * (1/(2:ℝ)^(2*U)) := by gcongr; exact_mod_cast hnum
       _ = _ := by rw [two_mul,pow_add]; field_simp; rfl

/-- The raw tail input `B/u → 0` follows whenever the cap is bounded by a
polynomial in `log₂ k`. Dividing the denominator by a fixed positive constant
(or using natural instead of binary exponents) does not change this limit. -/
theorem cost_div_saving (hd : PolyBound (pieces level)) {f : ℕ → ℕ} (hf : PolyBound f) :
    Tendsto (fun k => (f k.log2:ℝ)/saving level k) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [cost_le_saving hd hf (m+1),(saving_tendsto hd).eventually_ge_atTop 1] with k hk hk₁
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ((div_le_div_iff₀ (by exact_mod_cast hk₁ : 0 < (saving level k:ℝ)) (by positivity)).mpr ?_) hm
  rw [one_mul,mul_comm]; exact_mod_cast hk

/-- Natural exponential form. Score counts and monitor means remain separate
inputs: this is a deterministic upper bound for *their sum* across the old eras. -/
theorem far_exp (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n) (hm : Monotone level)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L)
    {tags : ℕ → ℕ} (ht : PolyBound tags) :
    ∀ᶠ k in atTop, ∀ I ⊆ oldEras C k, ∀ D : ℕ → ℕ,
      (∀ e ∈ I, 2^(6*width level (E66Time.round C.N e)) ≤ D e) → ∀ B : ℝ, 0 ≤ B →
      ∀ μ : ℕ → ℝ, (∀ e ∈ I, μ e ≤ B*((keys C tags e:ℝ)/D e)) →
      ∑ e ∈ I, μ e ≤ B*Real.exp (-(saving level k*Real.log 2)) := by
  filter_upwards [far_sum h hj hm hd hN hL ht] with k hk I hI D hD B hB μ hμ
  calc ∑ e ∈ I, μ e ≤ ∑ e ∈ I, B*((keys C tags e:ℝ)/D e) := sum_le_sum hμ
       _ = B*∑ e ∈ I, (keys C tags e:ℝ)/D e := (mul_sum ..).symm
       _ ≤ B*(1/(2:ℝ)^(saving level k)) := mul_le_mul_of_nonneg_left (hk I hI D hD) hB
       _ = _ := by rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div]

/-- Use the same two right-era charts for *all* targets in a dyad and all their
larger summands, including those with a tiny or initial-era partner. -/
theorem right_menu (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n) (hg : Tendsto level atTop atTop)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L)
    (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n) :
    ∀ᶠ k in atTop, ∀ n, 2^k ≤ n → n < 2^(k+1) → ∀ b, n/2 ≤ b → b ≤ n →
      (C.era b = C.era (nearStart k) ∨ C.era b = C.era (nearStart k)+1) ∧ quarter k ≤ 2^C.half (C.era b) := by
  filter_upwards [h.eventually_near_dyads hj hd hN hL hspace,prefix_fits h hj hg hd hN hL,eventually_ge_atTop 1]
    with k hm hp hk n hn hhi b hb hbn
  have h₀ : 2^(k-1) ≤ b := le_trans ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (by rw [← pow_succ, Nat.sub_add_cancel hk]; exact hn)) hb
  have hdepth : 1 ≤ depth k := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have hnear : nearStart k ≤ b := (Nat.pow_le_pow_right (by decide) (show k-depth k ≤ k-1 by omega)).trans h₀
  exact ⟨(hm b hnear (hbn.trans_lt hhi)).1,hp b h₀⟩

end E66TimeFar
