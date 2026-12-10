import Submission.E101.Bridge.Local

/-! # Simultaneously paid first and second physical grids

The first side is `s`, the second `t`, and `side s R` is the physical size
parameter. All three events are on the original base. Even the same sample
can be used cofinally often; the large-strip event is not conditioned on
any of the local tests. -/
namespace E101.Bridge.Run
open Local Camera Process Weld Weld.Arithmetic MeasureTheory Filter Finset
open scoped Classical ENNReal
noncomputable section

abbrev firstHalo (D R : ℕ) := square (0,0) (R + Patch.halo D R)
abbrev secondGrid (s R t : ℕ) := square (0,0) (coverRadius (side s R) t)

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B loss ε β : ℝ} {s t : ℕ}

/-- No lift, run, second chart or crop is sampled independently of another.
The miss and load price bounds count *all* second failures, before learning
which first-pass rows will actually be needed. -/
structure Trial (f : FirstRates m gap a B loss) (d : Data L A a B f.ε f.β s)
    (d₂ : Data L A a B ε β t) (places : ℕ) (charge : ℝ) (R : ℕ) (z : Ω) where
  first : d.At z
  second : d₂.At z
  patch : Patch Flag Cell
  full : Complete (X z) gap A s (firstHalo f.D R) patch
  run : patch.Run A s (d.cut (firstHalo f.D R) z) d.r d.N d.e f.D R f.η
  paid : patch.Paid s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η loss
  cover : (square (0,0) R).biUnion (fun u => rows s u (X z)) ⊆ d₂.miss (secondGrid s R t) z ∪
    (d₂.goodTiles (secondGrid s R t) z).biUnion (fun u => rows t u (X z))
  price : ((d₂.miss (secondGrid s R t) z).card : ℝ) + (d₂.goodTiles (secondGrid s R t) z).card *
    ((places:ℝ)*d₂.b*t) ≤ charge*(side s R:ℝ)^2
  width : ((patch.used (keptRows patch s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η)).card:ℝ) ≤ B*side s R

namespace Trial
variable {f : FirstRates m gap a B loss} {d : Data L A a B f.ε f.β s} {d₂ : Data L A a B ε β t}
  {places R : ℕ} {charge : ℝ} {z : Ω} (T : Trial f d d₂ places charge R z)

abbrev seeds := T.patch.kept s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η
abbrev sites := keptRows T.patch s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η

theorem inside : T.sites ⊆ (square (0,0) R).biUnion (fun u => rows s u (X z)) := by
  intro p hp
  obtain ⟨u,hu,site⟩ : ∃ u ∈ T.seeds, p ∈ T.patch.rows s u := by simpa only [sites,keptRows,mem_biUnion] using hp
  have halo := (Data.cut_iff u).mp (T.run.good hu)
  exact mem_biUnion.mpr ⟨u,(mem_filter.mp hu).1,(T.full.rows_eq _ halo.1) ▸ site⟩

theorem live_at {p : Cell} (hp : p ∈ T.sites) : (X z).live p = true := by
  obtain ⟨u,_,row⟩ := mem_biUnion.mp (T.inside hp); exact ((mem_rows d.hs u _ _).mp row).1

theorem address {p : Cell} (hp : p ∈ T.sites) : addr s ((X z).pos p) ∈ square (0,0) R := by
  obtain ⟨u,hu,row⟩ := mem_biUnion.mp (T.inside hp); rwa [((mem_rows d.hs u _ _).mp row).2]

theorem population (ha : 0 ≤ a) : (1-loss)*a*(side s R:ℝ)^2 ≤ T.sites.card := by
  have tile := T.run.population T.paid
  have count₀ : d.r*T.seeds.card ≤ T.sites.card := T.run.kept_rows (o := (0,0))
  have count : (d.r:ℝ)*T.seeds.card ≤ T.sites.card := by exact_mod_cast count₀
  have r : a*(s:ℝ)^2 ≤ d.r := Nat.le_ceil _
  have enough := mul_le_mul_of_nonneg_left tile (mul_nonneg ha (sq_nonneg (s:ℝ)))
  have rows := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) T.seeds.card)
  change _ ≤ a*(s:ℝ)^2*T.seeds.card at enough
  rw [card_square] at enough; simp only [side,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at enough ⊢
  linarith only [enough,rows,count]

end Trial

variable [MeasurableConstVAdd Cell Ω]

set_option maxHeartbeats 500000 in
/-- Intersect the three physical tests using only their marginals. The
positive lower bound can be used for infinitely many radii on one sample. -/
theorem simultaneous_event (f : FirstRates m gap a B loss) (d : Data L A a B f.ε f.β s)
    (d₂ : Data L A a B ε β t) (hg : 0 < gap) (ha : 0 ≤ a) (hB : 0 ≤ B) (hl : 0 < loss)
    (places : ℕ) {γ ξ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hξ : 0 < ξ) :
    ∀ᶠ R : ℕ in atTop, ∃ E : Set Ω, MeasurableSet E ∧ 1-(loss+β/γ+ξ) ≤ μ.real E ∧
      ∀ᵐ z ∂μ, z ∈ E → Nonempty (Trial f d d₂ places (25*(γ+places*ε)) R z) := by
  filter_upwards [d.central_event hξ,eventually_ge_atTop (max 1 t)] with R central large
  have big : t ≤ side s R := (le_max_right 1 t).trans (large.trans ((show R ≤ 2*R+1 by omega).trans (Nat.le_mul_of_pos_right _ d.hs)))
  obtain ⟨E₁,m₁,p₁,h₁⟩ := f.event d hg ha hB hl (0,0) (by omega : 0 < R)
  obtain ⟨E₂,m₂,p₂,h₂⟩ := d₂.second_event d.hs big places hγ hβ
  obtain ⟨E₃,m₃,p₃,h₃⟩ := central (0,0)
  let fail := (E₁ᶜ ∪ E₂ᶜ) ∪ E₃ᶜ
  have mf : MeasurableSet fail := (m₁.compl.union m₂.compl).union m₃.compl
  refine ⟨failᶜ,mf.compl,?_,?_⟩
  · have b₁ := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ
    have b₂ := measureReal_union_le (μ := μ) (E₁ᶜ ∪ E₂ᶜ) E₃ᶜ
    rw [probReal_compl_eq_one_sub m₁,probReal_compl_eq_one_sub m₂] at b₁
    rw [probReal_compl_eq_one_sub m₃] at b₂
    rw [probReal_compl_eq_one_sub mf]; dsimp only [fail]; linarith
  · filter_upwards [h₁,h₂,h₃] with z first second width pass
    have e₁ : z ∈ E₁ := of_not_not fun h => pass (Or.inl (Or.inl h))
    have e₂ : z ∈ E₂ := of_not_not fun h => pass (Or.inl (Or.inr h))
    have e₃ : z ∈ E₃ := of_not_not fun h => pass (Or.inr h)
    obtain ⟨one,P,C,run,paid⟩ := first e₁; obtain ⟨two,cover,price⟩ := second e₂
    let Z := P.kept s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η
    have eqn : Z.biUnion (P.rows s) = keptRows P s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η := by ext; simp only [keptRows,Z,mem_biUnion]
    refine ⟨⟨one,two,P,C,run,paid,cover,price,?_⟩⟩
    rw [← eqn]; exact width e₃ _ P C Z (fun _ hu => (mem_filter.mp hu).1)

end
end E101.Bridge.Run
