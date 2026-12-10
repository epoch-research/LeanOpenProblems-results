import Submission.NearProfile
import Submission.GlobalRaw

/-!
# A finite dyadic net of target profiles with sublinear log size

The bounds are slotwise, so they continue to hold on windows crossing a change of stage.
-/

namespace Erdos66.ProfileEntropy
open Window Layer TagPort DigitProfile NearProfile Finset Filter
open scoped Topology
noncomputable section

/-- For `n ≤ M` the cost of recording the high quotient is no more than
`log 2 + log M - log U`. Includes the possible last (unfinished) high tile. -/
lemma high_quotient {U M : ℕ} (h₁ : 0 < U) (h₂ : U ≤ M) :
    Real.log ((M/U+1:ℕ):ℝ) ≤ Real.log 2 + Real.log M - Real.log U := by
  have hU : 0 < (U:ℝ) := by exact_mod_cast h₁
  have hM : 0 < (M:ℝ) := by exact_mod_cast h₁.trans_le h₂
  have h₃ : (((M/U+1:ℕ):ℝ)) ≤ 2*M/(U:ℝ) := by
    apply (le_div_iff₀ hU).mpr
    have h := (show (((M/U:ℕ):ℝ))*U ≤ (M:ℝ) by exact_mod_cast Nat.div_mul_le_self M U)
    have hh := (show (U:ℝ) ≤ M by exact_mod_cast h₂)
    push_cast
    nlinarith
  simpa [Real.log_div (by positivity : (2:ℝ)*M ≠ 0) hU.ne',Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hM.ne'] using
    Real.log_le_log (by positivity) h₃

lemma width_le_end (b : Radix) {L U : ℕ} (h : L ≤ U) : b.width L (U-L) ≤ b.period U := by
  calc b.width L (U-L) ≤ b.period L * b.width L (U-L) := Nat.le_mul_of_pos_left _ (b.width_pos ..)
  _ = b.period U := by rw [← b.period_add, Nat.add_sub_of_le h]

/-- Conditions needed only on the core chosen for this slab, not on all older digits. -/
structure Budget (b : Radix) (D : ℕ → Family) (L U M : ℕ) (a β δ : ℝ) : Prop where
  ordered : L ≤ U
  ends : b.period U ≤ M
  charge_nonneg : 0 ≤ δ
  total_nonneg : 0 ≤ a + β + δ
  low : Real.log (b.period L) ≤ a*Real.log M
  high : (1-β)*Real.log M ≤ Real.log (b.period U)
  slot : ∀ j, L≤j → j<U → 64*((D j).t:ℝ)*Real.log (((D j).K:ℝ)^2+1) ≤ δ*Real.log (b.base j)

lemma Budget.bound {b : Radix} {D : ℕ → Family} {L U M : ℕ} {a β δ : ℝ}
    (h : Budget b D L U M a β δ) : Real.log (Fintype.card (Signature b D L U M)) ≤
    Real.log 2 + (a+β+δ)*Real.log M := by
  have hu := high_quotient (b.width_pos 0 U) h.ends
  have hwidth := mul_le_mul_of_nonneg_left (Real.log_le_log
    (Nat.cast_pos.mpr (b.width_pos L (U-L))) ((Nat.cast_le (α:=ℝ)).mpr ((width_le_end b h.ordered).trans h.ends))) h.charge_nonneg
  apply (log_card_signature_le b D L U M δ h.slot).trans
  linarith [h.low,h.high]

/-- Local palette estimate in the convenient scale `t_j log(2 K_j) / log p_j`.
The left expression is the *whole cost* of a per-chunk profile, including option tags. -/
lemma slot_charge (D : Family) (δ : ℝ) (h : 64*(D.t:ℝ)*Real.log (2*D.K) ≤ δ*Real.log D.p) :
    64*(D.t:ℝ)*Real.log (((D.K:ℝ)^2+1)) ≤ δ*Real.log ((D.p^2:ℕ):ℝ) := by
  have h₁ : 1 ≤ (D.K:ℝ) := by exact_mod_cast D.hK
  have h₂ : 0 < 2*(D.K:ℝ) := by positivity
  have he : Real.log (((D.K:ℝ)^2+1)) ≤ 2*Real.log (2*D.K) := by
    rw [show 2*Real.log (2*(D.K:ℝ))=Real.log ((2*D.K)^2) by simp [Real.log_pow]]
    apply Real.log_le_log (by positivity)
    nlinarith [sq_nonneg ((D.K:ℝ)-1)]
  rw [Nat.cast_pow,Real.log_pow, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left he (show 0≤64*(D.t:ℝ) by positivity)]

/-- A full dyadic band, using its genuine natural targets. -/
def slab (j : ℕ) : Finset ℕ := Ico (2^j) (2^(j+1))

lemma mem_slab {j n : ℕ} : n ∈ slab j ↔ 2^j ≤ n ∧ n < 2^(j+1) := mem_Ico

lemma slab_nonempty (j : ℕ) : (slab j).Nonempty := by
  exact ⟨_, mem_slab.mpr ⟨le_rfl,by rw [pow_succ]; have := Nat.pow_pos (n:=j) (by decide : (0:ℕ)<2); omega⟩⟩

/-- One representative per profile occurring in the slab. -/
def reps (b : Radix) (D : ℕ → Family) (P : ℕ → Port) (L U j : ℕ) : Finset ℕ :=
  (WindowProfile.representative_net (slab j) (signature b D P L U (2^(j+1)))).choose

lemma reps_spec (b : Radix) (D : ℕ → Family) (P : ℕ → Port) (L U j : ℕ) :
    reps b D P L U j ⊆ slab j ∧ (reps b D P L U j).card ≤ Fintype.card (Signature b D L U (2^(j+1))) ∧
    ∀ n ∈ slab j, ∃ m ∈ reps b D P L U j,
      signature b D P L U (2^(j+1)) m = signature b D P L U (2^(j+1)) n :=
  (WindowProfile.representative_net ..).choose_spec

/-- Profile entropy is little-o of the dyadic index under the uniform relative core/slot
budgets. All geometric assumptions need hold only on sufficiently large slabs. -/
theorem reps_sublinear (b : Radix) (D : ℕ → Family) (P : ℕ → Port) (L U : ℕ → ℕ) (a β δ : ℕ → ℝ)
    (hlim : Tendsto (fun j ↦ a j + β j + δ j) atTop (𝓝 0))
    (hb : ∀ᶠ j in atTop, Budget b D (L j) (U j) (2^(j+1)) (a j) (β j) (δ j)) :
    Tendsto (fun j ↦ Real.log ((reps b D P (L j) (U j) j).card)/j) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun j : ℕ ↦ Real.log 2 / j + (a j + β j + δ j)*(2*Real.log 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add (hlim.mul_const (2*Real.log 2))
  refine squeeze_zero' (.of_forall (fun j ↦ by positivity)) ?_ hUpper
  filter_upwards [hb,eventually_ge_atTop 1] with j hB hj
  have hjpos : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨_,hcard,hnet⟩ := reps_spec b D P (L j) (U j) j
  obtain ⟨n,hn⟩ := slab_nonempty j
  obtain ⟨m,hm,_⟩ := hnet n hn
  have hle := (Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨m,hm⟩)) ((Nat.cast_le (α:=ℝ)).mpr hcard)).trans hB.bound
  apply (div_le_iff₀ hjpos).mpr
  rw [add_mul,div_mul_cancel₀ _ hjpos.ne']
  push_cast at hle
  rw [Real.log_pow] at hle
  push_cast at hle
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hz := hB.total_nonneg
  have hlog : 0 ≤ Real.log 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ 2*j by linarith)
    (mul_nonneg hz hlog)]

/-- The exact `NoEntropy` shape used by a dyadic union bound. -/
lemma noEntropy_of_sublinear {V : ℕ → ℝ}
    (h : Tendsto (fun j : ℕ ↦ V j / j) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, V j ≤ ε*j := by
  intro ε hε
  filter_upwards [(tendsto_order.mp h).2 ε hε,eventually_ge_atTop 1] with j hj hj₁
  exact le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hj₁)).mp hj)

/-- Uniform small-budget formulation, avoiding a chosen rate of approach to zero. -/
lemma noEntropy_uniform (b : Radix) (D : ℕ → Family) (P : ℕ → Port) (L U : ℕ → ℕ)
    (hb : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j : ℕ in atTop,
        Budget b D (L j) (U j) (2^(j+1)) ζ ζ ζ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      Real.log ((reps b D P (L j) (U j) j).card) ≤ ε*j := by
  intro ε hε
  let ζ := ε / (20*Real.log 2)
  have hℓ : 0 < Real.log 2 := by positivity
  have hζ : 0 < ζ := div_pos hε (by positivity)
  have eqζ : ζ*(20*Real.log 2) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hb ζ hζ,(tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))).2 (ε/2) (by positivity),eventually_ge_atTop 1] with j hB hz hj
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hh : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  obtain ⟨_,hc,hn⟩ := reps_spec b D P (L j) (U j) j
  obtain ⟨n,hₙ⟩ := slab_nonempty j
  obtain ⟨_,hm,_⟩ := hn n hₙ
  have he := (Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hm⟩)) (Nat.cast_le.mpr hc)).trans hB.bound
  push_cast at he
  rw [Real.log_pow] at he
  push_cast at he
  have hx : 6*(ζ*Real.log 2) ≤ ε/2 := by nlinarith [mul_nonneg (le_of_lt hζ) hℓ.le]
  have hz' := (div_lt_iff₀ hj').mp hz
  nlinarith [mul_le_mul_of_nonneg_right hx hj'.le,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ 3*(ζ*Real.log 2) by positivity)]

end
end Erdos66.ProfileEntropy
