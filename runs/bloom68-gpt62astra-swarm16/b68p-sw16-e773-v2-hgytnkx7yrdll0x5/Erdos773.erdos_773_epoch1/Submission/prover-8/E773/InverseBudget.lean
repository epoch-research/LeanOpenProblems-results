import Submission.E773.Base

/-! # Passing from polynomial-price finite inverses to power-saving chart estimates

All the costs here are ordinary nat-valued functions. This lets different
finite combinatorial modules use their own powers and rounding conventions.
Only a cofinal filter of heights, not a prime number theorem, is needed. -/
noncomputable section

namespace E773.InverseBudget
open Filter

/-- A natural-number cost eventually dominated by some power of its input. -/
def Poly (f : ℕ → ℕ) : Prop := ∃ a : ℕ, ∀ᶠ k : ℕ in atTop, f k ≤ k^a

namespace Poly

theorem mono {f g : ℕ → ℕ} (hf : Poly f) (h : ∀ᶠ k in atTop, g k ≤ f k) : Poly g := by
  obtain ⟨a,ha⟩ := hf; exact ⟨a, h.mp (ha.mono fun _ hk hf => hf.trans hk)⟩

theorem id : Poly id := ⟨1, .of_forall (by simp)⟩

theorem const (a : ℕ) : Poly (fun _ => a) :=
  ⟨1, (eventually_ge_atTop a).mono (by simp)⟩

theorem mul {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun k => f k * g k) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, ?_⟩; filter_upwards [ha,hb] with k hf hg
  simpa [pow_add] using Nat.mul_le_mul hf hg

theorem pow {f : ℕ → ℕ} (hf : Poly f) (n : ℕ) : Poly (fun k => f k ^ n) := by
  obtain ⟨a,ha⟩ := hf; refine ⟨a*n, ha.mono fun k hk => ?_⟩
  simpa [pow_mul] using Nat.pow_le_pow_left hk n

theorem max {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun k => max (f k) (g k)) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  refine ⟨a ⊔ b,?_⟩; filter_upwards [ha,hb,eventually_ge_atTop 1] with k hf hg hk
  exact max_le (hf.trans <| Nat.pow_le_pow_right hk <| le_max_left _ _)
    (hg.trans <| Nat.pow_le_pow_right hk <| le_max_right _ _)

theorem add {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun k => f k+g k) := by
  apply ((const 2).mul (hf.max hg)).mono
  exact .of_forall (by intro k; omega)

theorem comp {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun k => f (g k)) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨m,hm⟩ := eventually_atTop.1 ha
  let cap := (Finset.range m).sup f
  apply ((const cap).max (hg.pow a)).mono; apply Eventually.of_forall; intro k
  by_cases h : m ≤ g k
  · exact le_max_of_le_right (hm _ h)
  · exact le_max_of_le_left (Finset.le_sup (f:=f) (Finset.mem_range.2 (by omega)))

end Poly

/-- Integral inverse density at a prescribed positive power. -/
def atPower (s : ℝ) (Y : ℕ) : ℕ := ⌈(Y:ℝ)^s⌉₊

theorem le_atPower (s : ℝ) (Y : ℕ) : (Y:ℝ)^s ≤ (atPower s Y : ℝ) := Nat.le_ceil _

theorem atPower_tendsto {s : ℝ} (hs : 0<s) : Tendsto (atPower s) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  have hp : Tendsto (fun Y : ℕ => (Y:ℝ)^s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually (eventually_ge_atTop (n:ℝ))] with Y hY
  exact_mod_cast hY.trans (le_atPower s Y)

theorem atPower_le_sq {s : ℝ} (hs : 0<s) :
    ∀ᶠ Y : ℕ in atTop, (atPower s Y : ℝ) ≤ (Y:ℝ)^(s+s) := by
  have hp : Tendsto (fun Y : ℕ => (Y:ℝ)^s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hp.eventually (eventually_ge_atTop (2:ℝ))] with Y hY hu
  have hY' : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  rw [Real.rpow_add hY']; exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith)

/-- A subpower side condition: it holds along the diagonal `K=ceil(Y^s)` for every s>0. -/
def Admissible (l : Filter ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ᶠ Y : ℕ in l, P Y (atPower s Y)

theorem admissible_and {l : Filter ℕ} {P Q : ℕ → ℕ → Prop}
    (hP : Admissible l P) (hQ : Admissible l Q) : Admissible l (fun Y K => P Y K ∧ Q Y K) :=
  fun s hs => (hP s hs).and (hQ s hs)

theorem admissible_eventually {l : Filter ℕ} {P : ℕ → Prop} (hP : ∀ᶠ Y in l, P Y) :
    Admissible l (fun Y _ => P Y) := fun _ _ => hP

theorem admissible_subpower {l : Filter ℕ} {f : ℕ → ℕ}
    (h : ∀ s : ℝ, 0<s → ∀ᶠ Y in l, (f Y : ℝ) ≤ (Y:ℝ)^s) :
    Admissible l (fun Y K => f Y ≤ K) := by
  intro s hs; filter_upwards [h s hs] with Y hY; exact_mod_cast hY.trans (le_atPower s Y)

theorem admissible_ge {l : Filter ℕ} (hl : l ≤ atTop) (a : ℕ) :
    Admissible l (fun _ K => a ≤ K) := fun _ hs =>
  ((atPower_tendsto hs).eventually (eventually_ge_atTop a)).filter_mono hl

theorem admissible_palette {l : Filter ℕ} (hl : l ≤ atTop)
    (hr : ∀ᶠ Y : ℕ in l, (Y:ℝ) ≤ 64 * Real.log Y * (palette Y).card) :
    Admissible l (fun Y K => Y ≤ K * (palette Y).card) := by
  intro s hs
  have ha := ((isLittleO_log_rpow_atTop hs).bound (show 0 < (64:ℝ)⁻¹ by norm_num)).natCast_atTop
  filter_upwards [hr, ha.filter_mono hl] with Y hr ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at ha
  have hb : 64 * Real.log Y ≤ (atPower s Y : ℝ) := by
    have hle := le_abs_self (Real.log (Y:ℝ)); have hk := le_atPower s Y; linarith
  exact_mod_cast hr.trans (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (palette Y).card))

/-- One positive exponent for both the required height and the cost in the returned correlation. -/
theorem choose_scale {height cost : ℕ → ℕ} (hh : Poly height) (hc : Poly cost) {b : ℝ} (hb : 0<b) :
    ∃ s : ℝ, 0<s ∧ ∀ᶠ Y : ℕ in atTop,
      height (atPower s Y) ≤ Y ∧ (cost (atPower s Y) : ℝ) < (Y:ℝ)^b := by
  obtain ⟨a,ha⟩ := hh.max hc
  let s := min 1 b / (4 * (a+1:ℝ))
  have hs : 0<s := by dsimp [s]; positivity
  have hst : (s+s)*(a:ℝ) < min 1 b := by
    have hx : s*(4*((a:ℝ)+1)) = min 1 b := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) a)]
  have hs1 := hst.trans_le (min_le_left _ _)
  have hsb := hst.trans_le (min_le_right _ _)
  use s, hs
  filter_upwards [atPower_le_sq hs,(atPower_tendsto hs).eventually ha,eventually_ge_atTop 2] with Y hK hmax hY
  have hY' : 1 < (Y:ℝ) := by exact_mod_cast (by omega : 1 < Y)
  have hY0 : 0 ≤ (Y:ℝ) := by positivity
  have hpow : (atPower s Y : ℝ)^a ≤ (Y:ℝ)^((s+s)*(a:ℝ)) := by
    rw [Real.rpow_mul hY0, Real.rpow_natCast]; gcongr
  have h1 := (max_le_iff.1 hmax).1
  have h2 := (max_le_iff.1 hmax).2
  have hpow1 := (hpow.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hY' hs1)).le
  rw [Real.rpow_one] at hpow1
  have hpow2 := hpow.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hY' hsb)
  exact ⟨h1.trans (by exact_mod_cast hpow1), (by exact_mod_cast h2 : (cost _ : ℝ) ≤ (atPower s Y : ℝ)^a).trans_lt hpow2⟩

/-- The sole finite inverse required by the power bridge. Arbitrary subpower side
conditions can be carried in `Good`. `cost` and `height` need not be monotone. -/
def FinInv (height cost : ℕ → ℕ) (Good : ℕ → ℕ → Prop) (Y : ℕ) : Prop :=
  ∀ K : ℕ, Good Y K → height K ≤ Y → ∀ f g h k : Wave,
    Supported Y f → Supported Y g → Supported Y h → Supported Y k → massSq Y f ≤ 1 →
    UnitBound g → UnitBound h → UnitBound k → 1/(K:ℝ) ≤ ‖tradeForm Y f g h k‖ →
    ∃ α β : ℝ, 1/(cost K:ℝ) ≤ ‖corr Y f α β‖

/-- For richFilter, this is literally the remaining input of
`HeavyBridge10.heavyPower_of_firstSlot`. No degree bound is required on K at small heights. -/
theorem firstSlotPower {l : Filter ℕ} (hl : l ≤ atTop) {height cost : ℕ → ℕ}
    {Good : ℕ → ℕ → Prop} (hh : Poly height) (hc : Poly cost)
    (hp : ∀ᶠ K : ℕ in atTop, 0 < cost K) (hg : Admissible l Good)
    (hi : ∀ᶠ Y : ℕ in l, FinInv height cost Good Y) :
    ∀ b : ℝ, 0 < b → ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ Y : ℕ in l, ∀ f g h k : Wave, Supported Y f → Supported Y g →
      Supported Y h → Supported Y k → massSq Y f ≤ 1 → UnitBound g → UnitBound h → UnitBound k →
      Flat Y f ((Y:ℝ)^(-b)) → ‖tradeForm Y f g h k‖ ≤ C * (Y:ℝ)^(-s) := by
  intro b hb; obtain ⟨s, hs, hsc⟩ := choose_scale hh hc hb
  refine ⟨s, hs, 1, zero_le_one,?_⟩
  filter_upwards [hi,hg s hs,hsc.filter_mono hl,((atPower_tendsto hs).eventually hp).filter_mono hl,
    (eventually_ge_atTop (1:ℕ)).filter_mono hl] with Y hInv hgood hscale hcost hY
  intro f g h k hf hg hh hk hmf hbg hbh hbk hflat
  have hY0 : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hcost' : 0 < (cost (atPower s Y) : ℝ) := by exact_mod_cast hcost
  rw [one_mul, Real.rpow_neg hY0.le s, ← one_div]
  by_contra! hresp
  have hrec : 1/(atPower s Y : ℝ) ≤ 1/(Y:ℝ)^s := one_div_le_one_div_of_le (by positivity) (le_atPower _ _)
  obtain ⟨α,β,hhit⟩ := hInv _ hgood hscale.1 _ _ _ _ hf hg hh hk hmf hbg hbh hbk (hrec.trans hresp.le)
  have hup := hhit.trans (hflat α β)
  rw [Real.rpow_neg hY0.le b, ← one_div] at hup
  exact (not_lt_of_ge hup) (one_div_lt_one_div_of_lt hcost' hscale.2)

end E773.InverseBudget
