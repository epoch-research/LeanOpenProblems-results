import Submission.E101.Bridge.RunFinite
import Submission.E101.Bridge.RunOften
import Submission.E101.Weld.ArithmeticSequence

/-! # Fixing one sample and one actual arithmetic word on unbounded sides

The first exceptional set and *all* infinite places precede the second
tolerances. The finite trimming of the second list and its sublists precedes
the common menu; none of these objects grows with the crop radius. -/
namespace E101.Bridge.Run
open E101.Bridge.Local Camera Process Weld Weld.Arithmetic MeasureTheory Filter Finset
open scoped Classical NumberField
noncomputable section

/-- Pass from cofinally many radii to cofinally many *physical sides*, then
apply the finite-word pigeonhole. Both the code and its positive density
constant remain the same throughout. -/
theorem common_word {K : Type*} [Zero K] (menu : Finset K) {s : ℕ} (hs : 0 < s) {P : ℕ → Word K → Prop}
    (run : ∃ᶠ R in atTop, ∃ w : Word K, (∀ j l, w j l ∈ menu) ∧ P (side s R) w) :
    ∃ w : Word K, (∀ j l, w j l ∈ menu) ∧ ∃ᶠ n in atTop, P n w := by
  let pass n := ∃ w : Word K, (∀ j l, w j l ∈ menu) ∧ P n w
  have often : ∃ᶠ n in atTop, pass n := frequently_atTop.mpr fun n => by
    obtain ⟨R,le,h⟩ := frequently_atTop.mp run n
    exact ⟨side s R,le.trans ((show R ≤ 2*R+1 by omega).trans (Nat.le_mul_of_pos_right _ hs)),h⟩
  let pick n := if h : pass n then h.choose else 0
  have correct n (hn : pass n) : (∀ j l, pick n j l ∈ menu) ∧ P n (pick n) := by
    simpa only [pick,dif_pos hn] using hn.choose_spec
  obtain ⟨w,hm,hit⟩ := frequent_word menu often pick (fun n hn => (correct n hn).1)
  exact ⟨w,hm,hit.mono fun n h => h.2 ▸ (correct n h.1).2⟩

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B loss ε β : ℝ} {s t : ℕ} {f : FirstRates m gap a B loss} {d : Data L A a B f.ε f.β s}
  {d₂ : Data L A a B ε β t} [NeZero m]

/-- Expected-bill client with explicit numerical margins. No probabilistic
input about intersections, K-valued frames, or choices of blocks is needed. -/
theorem from_bills (F : Descent d.cat) {σ J : Type*} (C₂ : Catalogue σ J F.K m)
    (broad : C₂.Broad d₂.b) (resolve : Resolves F.K.val.toRingHom d₂.cat C₂) (hg : 0 < gap)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hl : 0 < loss) (hl' : loss < 1) {γ ξ : ℝ}
    (hγ : 0 < γ) (hβ : 0 ≤ β) (hξ : 0 < ξ) (chance : loss+β/γ+ξ < 1)
    (cheap : 25*(γ+(Trial.placeCount F:ℝ)*ε) < (1-loss)*a) :
    ∃ menu : Finset F.K, 0 ∉ menu ∧ ∃ δ > (0:ℝ), ∃ z, Valid gap (X z) ∧ PatchLiftable (X z) ∧
      ∃ word : Word F.K, (∀ j l, word j l ∈ menu) ∧ ∃ᶠ n : ℕ in atTop,
        Nonempty (Crop (X z) δ B n (fun j l => ((F.K.val (word j l) : k):ℝ))) := by
  obtain ⟨menu,nz,δ,pos,finite⟩ := finite_crops F C₂ broad resolve hg ha hl' cheap
  obtain ⟨z,⟨valid,lift⟩,often⟩ := often_on_one (L.drawing.valid.and L.drawing.liftable) (sub_pos.mpr chance)
    (simultaneous_event f d d₂ hg ha hB hl (Trial.placeCount F) hγ hβ hξ)
  refine ⟨menu,nz,δ,pos,z,valid,lift,?_⟩
  exact common_word menu d.hs (often.mono fun _ pass => finite pass.some)

end
end E101.Bridge.Run
