import Submission.Explore.SquareMax
import Submission.CutInterlock19

/-! High-probability arithmetic comparison roots obtained by transference of the
lattice maximal inequality on the *single* bad-site weighted cost field. -/
namespace E101SuperRoot
noncomputable section
open MeasureTheory Erdos101.SquareMax Erdos101.StripMix E101GoodReduction Set Finset Filter
open scoped ENNReal Topology
variable {Ω : Type*}

def roots (T : Site → Ω → Ω) (F : Ω → ℝ≥0∞) (a : ℝ) : Set Ω :=
  {x | ∀ r : ℕ, orb T F r x ≤ ENNReal.ofReal a * (sq 0 r).card}

def cost (w : Ω → ℝ≥0∞) (Bad : Set Ω) : Ω → ℝ≥0∞ := Bad.indicator (fun x ↦ 1 + w x)

theorem measurableSet_roots [MeasurableSpace Ω] {T : Site → Ω → Ω} (hT : ∀ z, Measurable (T z))
    {F : Ω → ℝ≥0∞} (hF : Measurable F) (a : ℝ) : MeasurableSet (roots T F a) := by
  simp only [roots,ofPred_forall]
  exact MeasurableSet.iInter fun r : ℕ ↦ measurableSet_le ((sq 0 r).measurable_sum fun z _ ↦ hF.comp (hT z)) measurable_const

theorem maximal_failure [MeasurableSpace Ω] {μ : Measure Ω} {T : Site → Ω → Ω}
    (act : ∀ z t x, T z (T t x) = T (z+t) x) (hT : ∀ z, MeasurePreserving (T z) μ μ)
    {w : Ω → ℝ≥0∞} (hw : Measurable w) {Bad : Set Ω} (hb : MeasurableSet Bad) (a : ℝ) :
    ENNReal.ofReal a * μ (roots T (cost w Bad) a)ᶜ ≤ 16 * ∫⁻ x in Bad, 1 + w x ∂μ := by
  have hc : Measurable (cost w Bad) := (measurable_const.add hw).indicator hb
  have e : (roots T (cost w Bad) a)ᶜ = {x | ∃ r, ENNReal.ofReal a*(sq 0 r).card < orb T (cost w Bad) r x} := by
    ext x; change (¬∀r, _ ≤ _) ↔ _; push Not; rfl
  rw [e]; simpa only [cost,lintegral_indicator hb] using stationary_max T act hT hc (ENNReal.ofReal a)

theorem box_sum {T : Site → Ω → Ω} (act : ∀ z t x, T z (T t x) = T (z+t) x)
    {F : Ω → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) {ω : Ω} {e : Site} (he : T e ω ∈ roots T F a)
    (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) (dom : ∀ x, ENNReal.ofReal (f x) ≤ F (T x ω)) (r : ℕ) :
    ∑ x ∈ Crit14.box e r, f x ≤ a*Crit14.area r := by
  have heq : ((sq (0:Site) r).card:ℝ) = Crit14.area r := by simp [Crit14.area,card_sq]
  have hn : 0 ≤ a*Crit14.area r := by unfold Crit14.area; positivity
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hf x),ENNReal.ofReal_mul ha,←heq,ENNReal.ofReal_natCast]
  calc ∑ x ∈ Crit14.box e r, ENNReal.ofReal (f x) ≤ ∑ x ∈ sq e r, F (T x ω) := sum_le_sum fun _ _ ↦ dom _
       _ = orb T F r (T e ω) := by rw [sum_sq (c:=e)];simp only [orb,act]
       _ ≤ _ := he r

theorem super_of_root {α β : Type*} {T : Site → Ω → Ω} (h0 : ∀ ω, T 0 ω = ω)
    (act : ∀ z t x, T z (T t x) = T (z+t) x) {w : Ω → ℝ≥0∞} {Bad : Set Ω} {l : ℕ} (hl : 0<l)
    (A : Roster α l) (B : Roster β l) (H a τ κ : ℝ) (hk : 0≤κ) (kbad : κ≤1/100) (kτ : κ≤τ)
    (ω : Ω) (width : ∀ x, w (T x ω) = ENNReal.ofReal (A.count x*B.count x/(l:ℝ)^2))
    (half : ∀ x, T x ω ∉ Bad → a/4*l ≤ ((A.half x).card:ℝ))
    (e : Site) (root : T e ω ∈ roots T (cost w Bad) κ) :
    Super A B {x | T x ω ∈ Bad} H a τ e := by
  classical
  have hbad : T e ω ∉ Bad := by
    intro he
    have test := root 0
    have hc : (cost w Bad) (T e ω) ≤ ENNReal.ofReal κ := by
      simpa [orb,Erdos101.SquareMax.sq,show (0,0) = (0:Site) from rfl,h0] using test
    rw [cost,indicator_of_mem he] at hc
    have h' := (le_add_right (le_refl (1:ℝ≥0∞))).trans hc
    exact (show ENNReal.ofReal κ < 1 by rw [←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hk]; linarith only [kbad]).not_ge h'
  apply (super_iff_box_sums A B _ H a τ e).mpr
  refine ⟨hbad,half e hbad,?_,?_⟩
  · intro r _
    let f x : ℝ := if T x ω ∈ Bad then 1 else 0
    have dom x : ENNReal.ofReal (f x) ≤ cost w Bad (T x ω) := by by_cases he : T x ω ∈ Bad <;> simp [cost,f,he]
    exact (box_sum act hk root f (fun x ↦ by dsimp [f]; split <;> positivity) dom r).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right kbad (show 0 ≤ Crit14.area r by unfold Crit14.area; positivity)])
  · intro r _
    let f x : ℝ := if T x ω ∈ Bad then A.count x * B.count x else 0
    have hp x : 0≤f x := by dsimp [f,Roster.count]; split <;> positivity
    have l2 : 0<(l:ℝ)^2 := by positivity
    have dom x : ENNReal.ofReal (f x / (l:ℝ)^2) ≤ cost w Bad (T x ω) := by
      by_cases he : T x ω ∈ Bad <;> simp [cost,f,he,width]
    have e := box_sum act hk root (fun x ↦ f x/(l:ℝ)^2) (fun x ↦ div_nonneg (hp x) l2.le) dom r
    rw [←sum_div] at e
    change ∑ x ∈ Crit14.box _ r, f x ≤ _
    exact ((div_le_iff₀ l2).mp e).trans (by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kτ (show 0 ≤ Crit14.area r by unfold Crit14.area; positivity)) l2.le
      linarith only [this])

end
end E101SuperRoot
