import Submission.LocalSupply31
import Submission.APWindow
import Submission.TileData

/-! # External tile supply with raw size selected before the entropy tolerance -/

open Filter Finset
namespace Erdos66.LocalSupply
open PrimePalette Roll

/-- The algebraic separation input used for each ordered pair of parameters. -/
def RadiusFree {F T : Type*} [Field F] (c : F → T) (u v : F) : Prop :=
  ∀ x d : F, d ≠ 0 → c (x+d) = c (x-d) → c (x+u/v*d) ≠ c (x-u/v*d)

/-- The bounded-height form of the ABBA theorem. The numerator and denominator
are natural numbers fixed *before* passing to the prime field. -/
def PrimeHashSupply : Prop := ∀ (M : ℕ) (ξ : ℝ), 0 < ξ →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ h : ℕ, ∃ c : ZMod p → Fin h,
      Real.log (h+1 : ℕ) ≤ ξ * Real.log p ∧
      ∀ a ∈ Icc 1 M, ∀ b ∈ Icc 1 M, a ≠ b → RadiusFree c (a : ZMod p) (b : ZMod p)

/-- Field-to-tile construction. For a fixed even `k` and guard `s` the prime
need only exceed a cutoff independent of the hash size. -/
def PerPrimeAtlas (C : ℝ) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → Even k → ∀ (s : ℕ), 2 ≤ s →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ b m : ℕ, Good k b m p →
      ∀ (h : ℕ) (c : ZMod p → Fin h),
        (∀ u ∈ palette k b m p, ∀ v ∈ palette k b m p, u ≠ v → RadiusFree c u v) →
        ∃ t : Tile, t.p = p ∧ t.s = s ∧ t.K ≤ k+k^2 ∧ t.H ≤ (k+k^2)*h ∧
          t.Good (C / Real.sqrt k)

private lemma radius_on_palette {k b m p h : ℕ} [Fact p.Prime] (hb : 0 < b) (c : ZMod p → Fin h)
    (hχ : ∀ a ∈ Icc 1 (b+m*k), ∀ b' ∈ Icc 1 (b+m*k), a ≠ b' →
      RadiusFree c (a : ZMod p) (b' : ZMod p)) :
    ∀ u ∈ palette k b m p, ∀ v ∈ palette k b m p, u ≠ v → RadiusFree c u v := by
  have hi (i : Fin k) : term b m i ∈ Icc 1 (b+m*k) := by
    exact mem_Icc.mpr ⟨by dsimp [term]; omega,
      Nat.add_le_add_left (Nat.mul_le_mul_left _ i.isLt.le) _⟩
  intro u hu v hv huv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := mem_image.mp hv
  exact hχ _ (hi i) _ (hi j) (fun h ↦ huv (congrArg (fun n : ℕ ↦ (n : ZMod p)) h))

private lemma choose_even (C η : ℝ) (hη : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ C / Real.sqrt k ≤ η := by
  obtain ⟨a : ℕ,ha⟩ := exists_nat_ge (max 1 (C/η))
  have hA : 1 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha
  have hC : C ≤ η * (a:ℝ) := by linarith [(div_le_iff₀ hη).mp ((le_max_right _ _).trans ha)]
  refine ⟨(a+a)^2, by nlinarith, ⟨2*a^2, by ring⟩, ?_⟩
  push_cast
  rw [Real.sqrt_sq (by positivity : 0 ≤ (a:ℝ)+a)]
  apply (div_le_iff₀ (by positivity : 0 < (a:ℝ)+a)).2
  nlinarith [(by positivity : (0:ℝ) ≤ η * (a:ℝ))]

private lemma good_mono {t : Tile} {ε η : ℝ} (h : t.Good ε) (hε : ε ≤ η) : t.Good η := by
  have H : ε*t.mean ≤ η*t.mean := mul_le_mul_of_nonneg_right hε (by unfold Tile.mean; positivity)
  exact ⟨h.card_ge, fun n ↦ (h.flat n).trans H, fun n ↦ (h.heavy n).trans H,
    h.rawRoots, h.lightRoots, h.sectionY⟩

/-- Fixed overhead of encoding the cell and the hash simultaneously. -/
theorem log_labels_le {H K h : ℕ} (hH : H ≤ K*h) :
    Real.log (H+1 : ℕ) ≤ Real.log (K+1 : ℕ) + Real.log (h+1 : ℕ) := by
  have he : H + 1 ≤ (K + 1) * (h + 1) := by nlinarith
  calc Real.log (H+1 : ℕ) ≤ Real.log (((K+1)*(h+1) : ℕ) : ℝ) :=
         Real.log_le_log (by positivity) (by exact_mod_cast he)
    _ = _ := by push_cast; rw [Real.log_mul (by positivity) (by positivity)]

/-- The output proposition is definitionally the strengthened `Roll.FixedRawSupply`:
the same bound `Kcap` works at all later entropy tolerances. -/
theorem fixedRawSupply {C : ℝ} (hHash : PrimeHashSupply) (hAtlas : PerPrimeAtlas C) :
    ∀ err : ℝ, 0 < err → ∀ s : ℕ, 2 ≤ s → ∃ Kcap : ℕ,
      ∀ entropy : ℝ, 0 < entropy → ∃ W : ℝ, ∀ w : ℝ, W ≤ w →
        ∃ t : Tile, t.s = s ∧ t.K ≤ Kcap ∧ w ≤ Real.log t.p ∧ Real.log t.p ≤ 10*w ∧
          Real.log (t.H+1 : ℕ) ≤ entropy*w ∧ t.Good err := by
  intro err herr s hs
  obtain ⟨k,hk,hEven,hsmall⟩ := choose_even C err herr
  let K := k+k^2
  refine ⟨K, ?_⟩
  obtain ⟨b,m,hb,hm,hpr⟩ := exists_coeff_eventually
    (@APWindow.eventually_prime_between_self_and_pow_eight) k
  intro entropy hE
  let ξ := entropy / 16
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  let R (p : ℕ) := ∃ h : ℕ, Real.log (h+1 : ℕ) ≤ ξ * Real.log p ∧
    ∃ t : Tile, t.p = p ∧ t.s = s ∧ t.K ≤ K ∧ t.H ≤ K*h ∧ t.Good err
  have hevt : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good k b m p → R p := by
    filter_upwards [hAtlas k hk hEven s hs, hHash (b+m*k) ξ hξ] with p hP hQ hp hg
    obtain ⟨h,c,hh,hχ⟩ := @hQ hp
    obtain ⟨t,h1,h2,h3,h4,h5⟩ := @hP hp b m hg h c (radius_on_palette hb c hχ)
    exact ⟨h,hh,t,h1,h2,h3,h4,good_mono h5 hsmall⟩
  apply eventually_atTop.mp
  filter_upwards [hpr R hevt, eventually_ge_atTop (0:ℝ),
      eventually_ge_atTop (2*Real.log (K+1 : ℕ) / entropy)] with w hw hz hwK
  obtain ⟨p,hp,hw',hw8,hpg,h,hh,t,h1,h2,h3,h4,h5⟩ := hw
  refine ⟨t,h2,h3,h1.symm ▸ hw',h1.symm ▸ (by linarith : Real.log p ≤ 10*w),?_,h5⟩
  have ho := (div_le_iff₀ hE).mp hwK
  have hbound := mul_le_mul_of_nonneg_left hw8 hξ.le
  dsimp [ξ] at hbound hh
  linarith [log_labels_le h4]

/-- Backwards-compatible output if only the weaker supply interface from `TileData`
is requested. -/
theorem localSupply {C : ℝ} (hHash : PrimeHashSupply) (hAtlas : PerPrimeAtlas C) : Roll.LocalSupply := by
  intro err entropy herr he s hs
  obtain ⟨K,hK⟩ := fixedRawSupply hHash hAtlas err herr s hs
  exact ⟨K, hK entropy he⟩

end Erdos66.LocalSupply
