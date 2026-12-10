import Submission.E101.Process.CoreSlab

/-! # A stationary whole wire cannot carry a private finite origin

One pin uses only one cell. Conversely several different wires may put their
pins in the very same cell. Count nonempty cells; no second moments or lower
separation of the pins are then needed.
-/
namespace E101.Process.Pin
open Finset MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
abbrev Address := Flag → Option Cell

/-- There is no observation on an unused flag. -/
def Hit (x : Code) (a : Address) (p : Cell) : Prop := ∃ i, x.live i.1 = true ∧ a i = some p

def score (x : Code) (a : Address) (p : Cell) : ℝ := if Hit x a p then 1 else 0

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code} {a : Ω → Address}

theorem measurable_hit (mX : Measurable X) (ma : ∀ i p, MeasurableSet {z | a z i = some p}) (p : Cell) :
    MeasurableSet {z | Hit (X z) (a z) p} := by
  have h : {z | Hit (X z) (a z) p} = ⋃ i : Flag, {z | (X z).live i.1 = true} ∩ {z | a z i = some p} := by
    ext; simp [Hit]
  rw [h]; apply MeasurableSet.iUnion; intro i
  exact (measurableSet_eq_fun ((Code.continuous_live i.1).measurable.comp mX) measurable_const).inter
    (ma i p)

theorem integrable_score {μ : Measure Ω} [IsFiniteMeasure μ] (mX : Measurable X)
    (ma : ∀ i p, MeasurableSet {z | a z i = some p}) (p : Cell) : Integrable (fun z => score (X z) (a z) p) μ := by
  have h : (fun z => score (X z) (a z) p) = {z | Hit (X z) (a z) p}.indicator (fun _ : Ω => (1:ℝ)) := by
    ext; rfl
  rw [h]; exact (integrable_const 1).indicator (measurable_hit mX ma p)

theorem count_le {x : Code} (h : NameLaw x) {n : ℕ} {u : Address}
    (name : ∀ i j, x.same i j = true → u i = u j)
    (loc : ∀ i : Rep x, ∀ p ∈ Core.square n, u i = some p → ∃ t : ℝ, |t| ≤ n ∧ |x.off i+x.vel i*t| ≤ n) :
    (((Core.square n).filter (Hit x u)).card : ℝ≥0∞) ≤ Core.crossingCount n x := by
  let W (p : Cell) (i : Flag) : ℝ≥0∞ := if u i = some p then 1 else 0
  have one (p : Cell) (hp : Hit x u p) : 1 ≤ wireSum x (W p) := by
    obtain ⟨i,hi,hp⟩ := hp
    let j : Rep x := ⟨repOf x i,h.isRep_repOf hi⟩
    have e : u j = some p := (name i j (h.same_repOf hi)).symm.trans hp
    calc 1 = W p j := (if_pos e).symm
         _ ≤ _ := ENNReal.le_tsum j
  rw [← Finset.sum_boole]
  refine (Finset.sum_le_sum (fun p (_ : p ∈ Core.square n) => show (if Hit x u p then (1:ℝ≥0∞) else 0) ≤ wireSum x (W p) by
    split_ifs with hp; exacts [one p hp, bot_le])).trans ?_
  rw [← wireSum_finsetSum,Core.crossingCount_eq]
  apply wireSum_mono; intro i
  cases e : u i with
  | none => simp [W,e]
  | some q =>
    simp only [W,e,Option.some.injEq,Finset.sum_ite_eq]
    split_ifs with hq ht ht
    · exact le_rfl
    · exact False.elim (ht (loc i q hq e))
    all_goals exact bot_le

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ}

/-- `addr` is transported only on live flags; there is no demand on padding.
The growth assumption `loc` is checked on *the pinned wire*, not on the flag's
witness site, which can be arbitrarily far from the pin. -/
theorem no_address (D : IsDrawing μ gap X) (ma : ∀ i p, MeasurableSet {z | a z i = some p})
    (name : ∀ᵐ z ∂μ, ∀ i j, (X z).same i j = true → a z i = a z j)
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ i : Flag, (X (g +ᵥ z)).live i.1 = true → ∀ p : Cell,
      (a (g +ᵥ z) i = some p ↔ a z (Code.moveFlag g i) = some (g+p)))
    (loc : ∀ᵐ z ∂μ, ∀ (n : ℕ) (i : Rep (X z)), ∀ p ∈ Core.square n, a z i = some p →
      ∃ t : ℝ, |t| ≤ n ∧ |(X z).off i + (X z).vel i*t| ≤ n) :
    ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = true → a z i = none := by
  let scoreAt (p : Cell) (z : Ω) := score (X z) (a z) p
  have shiftH (g : Cell) : ∀ᵐ z ∂μ, Hit (X (g +ᵥ z)) (a (g +ᵥ z)) 0 ↔ Hit (X z) (a z) g := by
    filter_upwards [D.equivariant g, cov g] with z he hc
    have live (i : Flag) : (X (g +ᵥ z)).live i.1 = (X z).live (Code.moveFlag g i).1 := by rw [he]; rfl
    constructor
    · rintro ⟨i,hi,hpin⟩; exact ⟨_,(live i).symm.trans hi,by simpa only [add_zero] using (hc i hi 0).1 hpin⟩
    · rintro ⟨j,hj,hpin⟩
      let i := Code.moveFlag (-g) j
      have e : Code.moveFlag g i = j := by simp [i,← Code.moveFlag_add]
      have hi : (X (g +ᵥ z)).live i.1 = true := by rwa [live,e]
      exact ⟨i,hi,(hc i hi 0).2 (by simpa only [e,add_zero] using hpin)⟩
  let _ := (Stationary.pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  let I := ∫ z, scoreAt 0 z ∂μ
  have hi (p) : Integrable (scoreAt p) μ := integrable_score D.measurable ma p
  have constI (p : Cell) : (∫ z, scoreAt p z ∂μ) = I := by
    dsimp only [I]
    rw [← (measurePreserving_vadd p μ).integral_comp (MeasurableEquiv.vadd p).measurableEmbedding (scoreAt 0)]
    exact integral_congr_ae ((shiftH p).mono fun z h => by simp only [scoreAt,score,h])
  obtain ⟨K,_,hb⟩ := Core.exists_crossing_budget D
  have bound (n : ℕ) (hn : 1 ≤ n) : (2*(n:ℝ))^2 * I ≤ K*n := by
    have hs : (∫ z, ∑ p ∈ Core.square n, scoreAt p z ∂μ) ≤ ∫ z, (Core.crossingCount n (X z)).toReal ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun p _ => hi p)) (Core.integrable_crossingCount D n)
      filter_upwards [D.valid,name,loc,Core.crossingCount_finite D n] with z hz he hl hf
      simpa only [scoreAt,score,sum_boole,ENNReal.toReal_natCast] using
        ENNReal.toReal_mono hf.ne (count_le hz.nameLaw (he · ·) (hl n))
    rw [integral_finsetSum _ (fun p _ => hi p)] at hs
    simp only [constI,sum_const,Core.card_square,nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hs
    exact hs.trans (hb n hn)
  have I0 : I = 0 := by
    apply le_antisymm _ (integral_nonneg (fun z => by simp only [scoreAt,score]; split <;> norm_num))
    by_contra! hp
    obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (K/I))
    have hn' : (1 : ℝ) < n := (le_max_left ..).trans_lt hn
    have h₁ := (div_lt_iff₀ hp).mp ((le_max_right ..).trans_lt hn)
    have h₂ := bound n (by exact_mod_cast hn'.le)
    nlinarith [mul_lt_mul_of_pos_right h₁ (lt_trans zero_lt_one hn'), mul_nonneg (sq_nonneg (n:ℝ)) hp.le]
  have noneAt (p : Cell) : ∀ᵐ z ∂μ, ¬ Hit (X z) (a z) p := by
    have e := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
      (fun z => show 0 ≤ scoreAt p z by simp only [scoreAt,score]; split <;> norm_num)) (hi p)).1 ((constI p).trans I0)
    filter_upwards [e] with z hz hh
    simp only [scoreAt,score,hh,if_true,Pi.zero_apply,one_ne_zero] at hz
  filter_upwards [ae_all_iff.mpr noneAt] with z hz i hi
  cases e : a z i with
  | none => rfl
  | some p => exact (hz p ⟨i,hi,e⟩).elim

end
end E101.Process.Pin
