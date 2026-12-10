import Submission.OrbitDrawing104
import Submission.PersistentDrawing104

/-!
# Fixed pins on an original-time physical drawing

One actual retained active site suffices for nonemptiness. The windows count
true primaries, not strands; the sites of the diagram are named by their
physical centers. The seed of the little-o estimate is also the field of the
diagram. Recurrence is pointwise on the surviving clocks; it is not assumed to
follow from the aggregate error estimate.
-/
noncomputable section

namespace Erdos104.OrbitDrawing
open ParallelDrift OrbitWindow OrbitShell RadiusGeom RealLens ShellSeed Filter
open scoped Asymptotics

variable {active : Cell → Prop} {e : Equiv.Perm (V active)} {M : Set Cell} {a : ℝ}

/-- A nonempty surviving clock means exactly that some retained site is active. -/
theorem nonempty_live_iff (e : Equiv.Perm (V active)) (M : Set Cell) :
    Nonempty (live e M) ↔ ∃ x ∈ M, active x := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨k,hk⟩ := c.property
    exact ⟨_,hk,(clock e c.val k).property⟩
  · rintro ⟨x,hM,hx⟩
    let t : V active := ⟨(x,0),hx⟩
    exact ⟨⟨orbitOf e t,orbitOf_mem_live e t hM⟩⟩

namespace Physical
variable (P : Physical e)

/-- No nonempty-label axiom: the label type is the range on the live clocks. -/
theorem nonempty_truePrimary_iff (M : Set Cell) :
    Nonempty (P.TruePrimary M) ↔ ∃ x ∈ M, active x := by
  rw [← nonempty_live_iff e M]
  exact ⟨fun ⟨v⟩ => ⟨v.property.choose⟩, fun ⟨c⟩ => ⟨P.label M c⟩⟩

section Drawing
variable (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s)

theorem drawing_moving (hch : P.SiteChords M) : (P.drawing hf H s hs).Moving :=
  fun z hm => P.moving_spokes hf H s hs hch z.1 z.2 hm

open scoped Classical in
/-- Occurrences across *all fresh owners* have cap one in this drawing. This
is geometry of the patch, not the finite (paired or unpaired) static estimate. -/
theorem annulus_occCap_one (b : Budget a) (κ : ℝ) (n : ℕ) :
    TwinTransfer.OccCap 1 ((P.drawing hf H s hs).annulus (finiteBalls hf H s hs) b κ n) :=
  (P.drawing hf H s hs).annulus_occCap_one (finiteBalls hf H s hs) b κ n

/-- Static-independent entry point, in particular for the paired shell. Use
its literal fixed-seed cofull bound; nothing about the origin of that bound
enters the construction of rows. -/
theorem exists_fixed_pin_diagram_of_cofull (b : Budget a) {w0 η B : ℝ}
    (hw0 : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1) (hsite : ∃ x ∈ M, active x)
    (hch : P.SiteChords M) (hrec : (geometry e hf H s hs).Recurrent w0 η)
    (growth : ∀ᶠ R : ℝ in atTop, (((geometry e hf H s hs).ballStrands (finiteBalls hf H s hs) R).card : ℝ) ≤ B*R)
    (cofull : let D := P.drawing hf H s hs
      let S (n : ℕ) := D.trueBall (finiteBalls hf H s hs) (Clocks.ratio b ^ n)
      ∃ n₀ : ℕ, (fun n => ((off (seedField D.p (S n₀)) D.p (S n)).card : ℝ)) =o[atTop]
        (fun n : ℕ => Clocks.ratio b ^ n)) :
    let D := P.drawing hf H s hs
    let S (n : ℕ) := D.trueBall (finiteBalls hf H s hs) (Clocks.ratio b ^ n)
    ∃ n₀ : ℕ, let F := seedField D.p (S n₀)
      ((fun n => ((off F D.p (S n)).card : ℝ)) =o[atTop] (fun n : ℕ => Clocks.ratio b ^ n)) ∧
        Nonempty (CofullPins.Diagram F (Pt Hyperreal) ℕ atTop) := by
  let _ : Nonempty (P.TruePrimary M) := (P.nonempty_truePrimary_iff M).mpr hsite
  let D := P.drawing hf H s hs
  let hb := finiteBalls hf H s hs
  have hm : D.Moving := P.drawing_moving hf H s hs hch
  have hlim := tendsto_pow_atTop_atTop_of_one_lt (Clocks.ratio_gt_one b)
  apply D.extract_based_rows_of_cofull hb b (D.windows hb b hm) (fun _ => rfl) Set.univ Set.univ_nonempty
    (fun _ => Set.subset_univ _) id (D.planarWindows hb b hm) (B := B) (show 0 < η/8 by positivity) _ _ cofull
  · filter_upwards [hlim.eventually growth] with n hn
    exact (Nat.cast_le.mpr (D.trueBall_card_le_ballStrands hb _)).trans hn
  · exact fun v _ => hlim.eventually (D.rowSites_persistent hb hw0 hη hη' hrec v)

end Drawing

section Area
open MeasureTheory
variable {Ω ι : Type*} [MeasurableSpace Ω] {τ : Cell → Ω → Ω} {A : Set Ω}
  {π : Measure (Ω × Fin 3)} {T : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)}
  {φ : ι → Ω × Fin 3 → ℝ} {w : Ω × Fin 3 → ℝ} {ω : Ω}
variable (ctl : AreaControl τ A π T φ w ω) (hw : ∀ u, 0 ≤ w u)
  (hA : ∀ x, active x → τ x ω ∈ A) (hjump : ∀ t : V active, 1 + (jump e t : ℝ) ≤ w (rooted τ ω t))
  (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s) {w0 η : ℝ}
  (hreg : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ L : ℝ,
    ∀ c k, rooted τ ω (clock e c.val k) ∈ MarkClock.regularSet π T φ ε B →
      (geometry e hf H s hs).Regular c k w0 η δ L)
include ctl hw hA hjump hreg

/-- One fixed finite true window generates a cofull field with a persistent
pin diagram over it. Both the growth and error hypotheses of the static step
come from `estimates_of_areaControl` on this very sample. -/
theorem exists_fixed_pin_diagram_of_areaControl (b : Budget a)
    (hw0 : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1) (hsite : ∃ x ∈ M, active x)
    (hch : P.SiteChords M) (hrec : (geometry e hf H s hs).Recurrent w0 η)
    (static : TwinTransfer.RealStatic) :
    let D := P.drawing hf H s hs
    let S (n : ℕ) := D.trueBall (finiteBalls hf H s hs) (Clocks.ratio b ^ n)
    ∃ n₀ : ℕ, let F := seedField D.p (S n₀)
      ((fun n => ((off F D.p (S n)).card : ℝ)) =o[atTop] (fun n : ℕ => Clocks.ratio b ^ n)) ∧
        Nonempty (CofullPins.Diagram F (Pt Hyperreal) ℕ atTop) := by
  let _ : Nonempty (P.TruePrimary M) := (P.nonempty_truePrimary_iff M).mpr hsite
  obtain ⟨⟨W,_,growth⟩,herr⟩ := estimates_of_areaControl ctl hw hA hjump hf H s hs hreg b
  exact (P.drawing hf H s hs).exists_fixed_pin_diagram (finiteBalls hf H s hs) b
    (P.drawing_moving hf H s hs hch) hw0 hη hη' hrec herr growth static

end Area
end Physical
end Erdos104.OrbitDrawing
