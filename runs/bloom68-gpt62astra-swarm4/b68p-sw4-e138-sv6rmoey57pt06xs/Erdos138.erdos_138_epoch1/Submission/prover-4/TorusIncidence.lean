import Submission.TorusVectorCatalog
import Submission.TorusCatalogArith

/-! # Counting compressed event words through one local table key

Mathematically distinct arithmetic progressions can induce the same ordered word in the
coloring tables. Count their different words, not their indices. In particular a flat word
can be decoded into a word of fine keys and first-stage color bits without increasing
the number through a fine key.
-/

namespace Torus138

noncomputable section

/-- The (distinct) decoded words with at least one occurrence satisfying `hit`. -/
def incidenceWords {ι T X Y : Type*} (S : Finset ι) (w : ι → T → X) (f : X → Y)
    (hit : Y → Prop) : Finset (T → Y) := by
  classical
  exact (S.image (fun a t => f (w a t))).filter fun v => ∃ t, hit (v t)

/-- Bounding a through-key catalog does not require injectivity of the decoder, or disjointness
of the progressions represented by two different words. -/
theorem card_incidenceWords_le {ι T X Y : Type*} (S : Finset ι) (w : ι → T → X) (f : X → Y)
    (hit : Y → Prop) (c : Finset (T → X))
    (hc : ∀ a ∈ S, (∃ t, hit (f (w a t))) → w a ∈ c) :
    (incidenceWords S w f hit).card ≤ c.card := by
  classical
  refine (Finset.card_le_card (t := c.image (fun v t => f (v t))) ?_).trans Finset.card_image_le
  intro v hv
  obtain ⟨hv, ht⟩ := Finset.mem_filter.mp hv
  obtain ⟨a, hS, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨w a, hc a hS ht, rfl⟩

/-- Coarse table key. -/
abbrev CoarseKey (D : ℕ) (L : Type*) := (Fin D → ℤ) × (Fin D → L)

/-- The time word fed to the coarse table. -/
def coarseTrack {D : ℕ} {L : Type*} (k Q q : ℕ) (σ : ℝ → L) (u β : Fin D → ℝ) (t : Fin k) :
    CoarseKey D L := (mword k Q u β t, sword k q σ u β t)

/-- The time word carrying everything needed to look up both keys. -/
def fullTrack {D : ℕ} {L : Type*} (k Q q : ℕ) (σ : ℝ → L) (u β : Fin D → ℝ) (v : Fin k → ℤ)
    (t : Fin k) : CoarseKey D L × ℤ := (coarseTrack k Q q σ u β t, v t)

variable {I J L Y : Type*} [Fintype J] {D k Q q G : ℕ}

/-- Unrestricted slopes, through any predicate implying a visit to the anchor cell. -/
theorem card_anyWords {z : J → ℝ} {σ : ℝ → L} (hσ : ThresholdDetermines z σ)
    (hQ : 0 < Q) (S : Finset I) (u β : I → Fin D → ℝ) (m : Fin D → ℤ)
    (f : CoarseKey D L → Y) (hit : Y → Prop) (fixes : ∀ x, hit (f x) → x.1 = m) :
    (incidenceWords S (fun a => coarseTrack k Q q σ (u a) (β a)) f hit).card ≤
      k * (Q * (k+2)^6)^D * (k * Fintype.card J + 1)^(6*D) := by
  apply le_trans _ (card_catAny k Q m hσ hQ)
  apply card_incidenceWords_le
  rintro a _ ⟨t, h⟩
  exact mem_catAny hσ q ⟨t, fixes _ h⟩

/-- The same count with short-denominator approximation of all slopes in `S`. -/
theorem card_repeatWords {z : J → ℝ} {σ : ℝ → L} (hσ : ThresholdDetermines z σ)
    (S : Finset I) (u β : I → Fin D → ℝ) (hnear : ∀ a ∈ S, CatalogSlope k Q (β a))
    (m : Fin D → ℤ) (f : CoarseKey D L → Y) (hit : Y → Prop) (fixes : ∀ x, hit (f x) → x.1 = m) :
    (incidenceWords S (fun a => coarseTrack k Q q σ (u a) (β a)) f hit).card ≤
      k * (k+2)^(8*D) * (k * Fintype.card J + 1)^(6*D) := by
  apply le_trans _ (card_catRepeat k Q m hσ)
  apply card_incidenceWords_le
  rintro a ha ⟨t, h⟩
  exact mem_catRepeat hσ q ⟨t, fixes _ h⟩ (hnear _ ha)

/-- Bound for compressed joint words. For instance decode `((m,s),v)` as `((m,v),B (m,s))`
after fixing a table `B`. Occurrence of the specified fine key still determines `m`. -/
theorem card_flatWords {z : J → ℝ} {σ : ℝ → L} (hσ : ThresholdDetermines z σ)
    (S : Finset I) (u β : I → Fin D → ℝ) (v : I → Fin k → ℤ)
    (hnear : ∀ a ∈ S, CatalogSlope k Q (β a)) (hflat : ∀ a ∈ S, v a ∈ quadraticCatalog k G)
    (m : Fin D → ℤ) (f : CoarseKey D L × ℤ → Y) (hit : Y → Prop)
    (fixes : ∀ x, hit (f x) → x.1.1 = m) :
    (incidenceWords S (fun a => fullTrack k Q q σ (u a) (β a) (v a)) f hit).card ≤
      k * (k+2)^(8*D) * (k * Fintype.card J + 1)^(6*D) * (k * (G+2)+1)^3 := by
  apply le_trans _ (card_catFlat k Q G m hσ)
  apply card_incidenceWords_le
  rintro a ha ⟨t, h⟩
  exact mem_catFlat hσ q ⟨t, fixes _ h⟩ (hnear _ ha) (hflat _ ha)

section Poly

variable {dG R : ℕ} {z : J → ℝ} {σ : ℝ → L}

/-- Parameter-ready version of the unrestricted coarse incidence bound. -/
theorem card_anyWords_poly (hσ : ThresholdDetermines z σ) (hQ : 0 < Q)
    (hA : CatalogArithBounds dG D k) (hJ : Fintype.card J ≤ catMeshSize dG D k)
    (S : Finset I) (u β : I → Fin D → ℝ) (m : Fin D → ℤ)
    (f : CoarseKey D L → Y) (hit : Y → Prop) (fixes : ∀ x, hit (f x) → x.1 = m) :
    (incidenceWords S (fun a => coarseTrack k Q q σ (u a) (β a)) f hit).card ≤
      Q^D * k^catExponent D := by
  apply (card_anyWords hσ hQ S u β m f hit fixes).trans
  apply le_trans _ (hA.any_le Q)
  gcongr

/-- Parameter-ready version for all easy tracks with short-denominator certificates. -/
theorem card_repeatWords_poly (hσ : ThresholdDetermines z σ)
    (hA : CatalogArithBounds dG D k) (hJ : Fintype.card J ≤ catMeshSize dG D k)
    (S : Finset I) (u β : I → Fin D → ℝ) (hnear : ∀ a ∈ S, CatalogSlope k Q (β a))
    (m : Fin D → ℤ) (f : CoarseKey D L → Y) (hit : Y → Prop) (fixes : ∀ x, hit (f x) → x.1 = m) :
    (incidenceWords S (fun a => coarseTrack k Q q σ (u a) (β a)) f hit).card ≤ k^catExponent D := by
  apply (card_repeatWords hσ S u β hnear m f hit fixes).trans
  apply le_trans _ hA.repeat_le
  unfold catRepeatCost; gcongr

/-- Parameter-ready version for all flat tracks. -/
theorem card_flatWords_poly (hσ : ThresholdDetermines z σ)
    (hA : CatalogArithBounds dG D k) (hJ : Fintype.card J ≤ catMeshSize dG D k) (hR : 2 ≤ R)
    (S : Finset I) (u β : I → Fin D → ℝ) (v : I → Fin k → ℤ)
    (hnear : ∀ a ∈ S, CatalogSlope k Q (β a)) (hflat : ∀ a ∈ S, v a ∈ quadraticCatalog k (32*D*R^2*k^4))
    (m : Fin D → ℤ) (f : CoarseKey D L × ℤ → Y) (hit : Y → Prop) (fixes : ∀ x, hit (f x) → x.1.1 = m) :
    (incidenceWords S (fun a => fullTrack k Q q σ (u a) (β a) (v a)) f hit).card ≤
      R^6 * k^catFineExponent D := by
  apply (card_flatWords hσ S u β v hnear hflat m f hit fixes).trans
  apply le_trans _ (hA.flat_le R hR)
  unfold catRepeatCost; gcongr

end Poly

end

end Torus138
