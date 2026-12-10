import Submission.HeavyTagPeak713
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Peak-to-square transfer under the literal universal power law

No extremal upper bound is used. The hypothesis is a proposition, not a
reference to either declaration in `Submission`. -/
namespace HeavyTag713
open SimpleGraph Filter Asymptotics
open scoped Classical Topology

/-- The literal universal proposition (including the nondegeneracy condition). -/
abbrev UniversalPowerLaw : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α)

/-- Apply the Fin-indexed assertion to the actual heavy tester. -/
theorem tester_power_law (h : UniversalPowerLaw) (s : ℕ) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n (H s) : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) := by
  let J := (H s).overFin rfl
  let e : H s ≃g J := (H s).overFinIso rfl
  obtain ⟨a,c,ha,hc,he⟩ := h _ J (Colorable.of_hom e.symm.toHom (bipartite _))
    (by rw [← e.card_edgeFinset_eq]; exact two_le_edges _)
  refine ⟨a,c,ha,hc,?_⟩
  simpa only [extremalNumber_congr_right e] using he

private noncomputable def ratio (s q : ℕ) : ℝ :=
  (extremalNumber (s*q^2) (H s) : ℝ) / (q:ℝ)^3

/-- An honest lower envelope along the binary peaks, allowing for the Nat floor. -/
private theorem peak_floor (s k : ℕ) (hk : 0 < k) :
    (s:ℝ)^2 * (1 - (((2:ℝ)^k)⁻¹)^2 - (((2:ℝ)^k)⁻¹)^3) / 2 ≤ ratio s (2^k) := by
  let p := (2:ℕ)^k
  have trunc : p^3 ≤ 2*((p^3-p)/2)+p+1 := by omega
  have hi : s^2*p^3 ≤ 2*extremalNumber (s*p^2) (H s) + s^2*(p+1) := calc
    _ ≤ s^2*(2*((p^3-p)/2)+p+1) := Nat.mul_le_mul_left _ trunc
    _ = 2*(s^2*((p^3-p)/2)) + s^2*(p+1) := by ring
    _ ≤ _ := by gcongr; exact exact_lower s k hk
  have h : (s:ℝ)^2*((p:ℝ)^3) ≤ 2*(extremalNumber (s*p^2) (H s):ℝ) + (s:ℝ)^2*((p:ℝ)+1) := by
    exact_mod_cast hi
  have hp : 0 < (p:ℝ) := by dsimp [p]; positivity
  rw [show (2:ℝ)^k = (p:ℝ) by simp [p]]
  change _ ≤ (extremalNumber (s*p^2) (H s):ℝ)/(p:ℝ)^3
  field_simp
  linarith only [h]

/-- Thus *any* finite limit of the square-normalized extremal numbers
is at least `s²/2`. In particular it cannot be zero for `s>0`. -/
private theorem limit_floor (s : ℕ) {L : ℝ} (h : Tendsto (ratio s) atTop (𝓝 L)) :
    (s:ℝ)^2 / 2 ≤ L := by
  have hi : Tendsto (fun k : ℕ => ((2:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lo : Tendsto (fun k : ℕ => (s:ℝ)^2 * (1-(((2:ℝ)^k)⁻¹)^2-(((2:ℝ)^k)⁻¹)^3)/2)
      atTop (𝓝 ((s:ℝ)^2/2)) := by
    convert! ((((tendsto_const_nhds (x := (1:ℝ))).sub (hi.pow 2)).sub (hi.pow 3)).const_mul
      ((s:ℝ)^2)).div_const 2 using 1; norm_num
  have hb : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  exact le_of_tendsto_of_tendsto lo (h.comp hb) ((eventually_gt_atTop 0).mono (peak_floor s ·))

private theorem eventually_ratio (s : ℕ) (hs : 0 < s) {α c : ℝ} (hc : 0 < c)
    (he : IsEquivalent atTop (fun n : ℕ => (extremalNumber n (H s):ℝ))
      (fun n : ℕ => c*(n:ℝ)^α)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, (1-δ)*(s:ℝ)^2/2 ≤ ratio s q := by
  have sp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hq : Tendsto (fun q : ℕ => s*q^2) atTop atTop := tendsto_atTop_mono
    (fun q => Nat.le_mul_of_pos_left (q^2) hs) (tendsto_pow_atTop (by decide : 2 ≠ 0))
  let K := c*(s:ℝ)^α
  have hK : 0 < K := mul_pos hc (Real.rpow_pos_of_pos sp _)
  have den : (fun q : ℕ => (q:ℝ)^3) ~[atTop] (fun q : ℕ => (q:ℝ)^3) := .refl
  have hr : ratio s ~[atTop] (fun q : ℕ => K*(q:ℝ)^(2*α-3)) := by
    refine ((he.comp_tendsto hq).div den).congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with q hpos
    have qp : 0 < (q:ℝ) := by exact_mod_cast hpos
    simp only [K,Function.comp_apply,Pi.div_apply,Nat.cast_mul,Nat.cast_pow]
    rw [Real.mul_rpow sp.le (sq_nonneg _),Real.rpow_sub qp,Real.rpow_mul qp.le,
      Real.rpow_ofNat,Real.rpow_ofNat]
    ring
  rcases lt_trichotomy (2*α-3) 0 with neg | zero | pos
  · have hh := (tendsto_rpow_neg_atTop (neg_pos.mpr neg)).comp tendsto_natCast_atTop_atTop
    have hz : Tendsto (ratio s) atTop (𝓝 0) := hr.symm.tendsto_nhds (by
      simpa only [Function.comp_def,neg_neg,mul_zero] using hh.const_mul K)
    have bad := limit_floor s hz
    nlinarith only [bad,sq_pos_of_pos sp]
  · have hlim : Tendsto (ratio s) atTop (𝓝 K) := hr.symm.tendsto_nhds (by simp [zero])
    have hf := limit_floor s hlim
    exact (hlim.eventually_const_lt (by nlinarith only [hf,mul_pos hδ (sq_pos_of_pos sp)] :
      (1-δ)*(s:ℝ)^2/2 < K)).mono fun _ h => h.le
  · exact (hr.symm.tendsto_atTop (Tendsto.const_mul_atTop hK
      ((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop))).eventually_ge_atTop _

/-- Strong form: all sufficiently large integer square scales work. The
forbidden graph and the extremal witness are both ordinary mathlib graphs. -/
theorem eventually_dense_squares (h : UniversalPowerLaw) (s : ℕ) (hs : 0 < s)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ q : ℕ in atTop,
    ∃ G : SimpleGraph (Fin (s*q^2)), (H s).Free G ∧
      (1-δ)*(s*q^2:ℕ)*(s*q:ℕ) ≤ 2*(G.edgeFinset.card:ℝ) := by
  obtain ⟨α,c,_,hc,he⟩ := tester_power_law h s
  have hn : H s ≠ ⊥ := by
    intro hb
    have ha : (H s).Adj (.tag (.center (.inl .p1)) .root) (.tag (.center (.inl .p1)) .helper) :=
      Or.inl (.spine _)
    rw [hb] at ha
    exact ha
  filter_upwards [eventually_ratio s hs hc he δ hδ,eventually_gt_atTop 0] with q hl hq
  obtain ⟨G,d,hG⟩ := exists_isExtremal_free (V := Fin (s*q^2)) hn
  obtain ⟨hF,hE⟩ := isExtremal_free_iff.mp hG
  refine ⟨G,hF,?_⟩
  simp only [edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_fin] at hE ⊢
  rw [hE]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hl' := (le_div_iff₀ (pow_pos hq' 3)).mp hl
  push_cast
  linarith only [hl']

/-- Entry wrapper at the trough sequence. `s` is fixed before taking the eventual in `k`. -/
theorem eventually_dense_trough (h : UniversalPowerLaw) (s : ℕ) (hs : 0 < s)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop,
    let q := 3*2^k
    let n := s*q^2
    ∃ G : SimpleGraph (Fin n), (H s).Free G ∧
      (1-δ)*(n:ℝ)*(s*q:ℕ) ≤ 2*(G.edgeFinset.card:ℝ) := by
  have hb : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h3 := tendsto_atTop_mono (g := fun k : ℕ => 3*2^k) (fun k => by omega) hb
  exact h3.eventually (eventually_dense_squares h s hs δ hδ)

end HeavyTag713
