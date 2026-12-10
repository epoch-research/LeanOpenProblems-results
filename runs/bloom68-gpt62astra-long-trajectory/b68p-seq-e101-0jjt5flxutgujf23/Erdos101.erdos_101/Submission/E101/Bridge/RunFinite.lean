import Submission.E101.Bridge.RunSecond
import Submission.E101.Bridge.RunPhysical

/-! # The deterministic simultaneous two-pass client

The menu and the quadratic retention rate are fixed *before* the growing
radius, sample and reference. Unlike the intermediate table, the result
is stated on the actual three-coordinate physical columns. -/
namespace E101.Bridge.Run
open E101.Bridge.Local Camera Process Weld Weld.Arithmetic MeasureTheory Finset
open scoped Classical NumberField
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B loss ε β : ℝ} {s t : ℕ} {f : FirstRates m gap a B loss} {d : Data L A a B f.ε f.β s}
  {d₂ : Data L A a B ε β t} [NeZero m]

/-- Finite arithmetic plus the global row/width bookkeeping. A client may
also supply its own two fixed catalogues and deterministic paid `Trial`.
The `+1` in the denominator just avoids requiring nonemptiness of a menu
before the first concrete trial is supplied. -/
theorem finite_crops (F : Descent d.cat) {σ J : Type*} (C₂ : Catalogue σ J F.K m)
    (broad : C₂.Broad d₂.b) (resolve : Resolves F.K.val.toRingHom d₂.cat C₂) (hg : 0 < gap)
    (ha : 0 ≤ a) (hl : loss < 1) {charge : ℝ} (cheap : charge < (1-loss)*a) :
    ∃ menu : Finset F.K, 0 ∉ menu ∧ ∃ δ > (0:ℝ), ∀ {R : ℕ} {z : Ω},
      Trial f d d₂ (Trial.placeCount F) charge R z → ∃ word : Word F.K, (∀ j l, word j l ∈ menu) ∧
        Nonempty (Crop (X z) δ B (side s R) (fun j l => ((F.K.val (word j l) : k):ℝ))) := by
  obtain ⟨menu,nozero,weld⟩ := from_ambient d.cat F C₂ broad
  let surplus := (1-loss)*a - charge
  let denom := (menu.card:ℝ)^4+1
  have den : 0 < denom := by dsimp only [denom]; positivity
  refine ⟨menu,nozero,surplus/denom,div_pos (sub_pos.mpr cheap) den,?_⟩
  intro R z T
  obtain ⟨_,_,w,_,Q,finish⟩ := weld (T.first.atlas T.full) T.run d.broad (le_rfl : m*d.b ≤ d.e) hl T.paid
    (fun w _ => T.first.marked T.full w (fun _ hp => T.live_at hp))
  obtain ⟨V,price⟩ := T.second_pass F Q resolve hg
  have pop := T.population ha
  have nPos : 0 < (side s R:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) d.hs)
  have paid : V.bill (badPrimes F.cat) d₂.b < T.sites.card := Nat.cast_lt (α := ℝ) |>.mp <|
    price.trans_lt ((mul_lt_mul_of_pos_right cheap (sq_pos_of_pos nPos)).trans_le pop)
  obtain ⟨core,size,⟨fixed⟩⟩ := finish V paid
  let S := fixed.kept.image Subtype.val
  have sub : S ⊆ T.sites := by intro p hp; obtain ⟨q,_,rfl⟩ := mem_image.mp hp; exact q.property
  have same : S.card = fixed.kept.card := card_image_of_injective _ Subtype.val_injective
  have enough : surplus*(side s R:ℝ)^2 ≤ (S.card:ℝ)*denom := by
    have card₁ : (T.sites.card:ℝ) ≤ V.bill (badPrimes F.cat) d₂.b + (core.card:ℝ) := by exact_mod_cast size
    have card₂ : (core.card:ℝ) ≤ (menu.card:ℝ)^4*fixed.kept.card := by exact_mod_cast fixed.population
    rw [same]; dsimp only [surplus,denom]; linarith only [pop,price,card₁,card₂,Nat.cast_nonneg (α := ℝ) fixed.kept.card]
  refine ⟨fixed.word,fixed.member,⟨⟨S,fun _ hp => T.live_at (sub hp),?_,?_,?_,restore_lab F T.first T.full (fun _ hp => T.live_at hp) Q fixed⟩⟩⟩
  · intro p hp; simpa using within d.hs (T.address (sub hp))
  · rw [div_mul_eq_mul_div]; exact (div_le_iff₀ den).mpr enough
  · apply le_trans _ T.width; apply Nat.cast_le.mpr; apply card_le_card
    intro i hi; obtain ⟨p,hp,hslot⟩ := mem_biUnion.mp hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hslot
    simp only [Patch.used,mem_biUnion,mem_image,mem_univ,true_and]; exact ⟨p,by simpa only [Trial.sites,keptRows,mem_biUnion] using sub hp,j,T.full.slot ..⟩

end
end E101.Bridge.Run
