import Submission.E101.Linear.MotionFlags
import Submission.E101.Linear.GramVisibleLab
import Submission.E101.Process.WireRep

/-!
# Passing a single finite core bound to full-parent restrictions

The finite core, its four witnesses at each site, and the sublist are supplied
by the caller. Restrict the *parent's* full motions, factor through the one
core kernel, and only then take the sublist. No extension of an arbitrary
kernel vector of the peeled core back to the parent is asserted or needed.
-/

namespace E101.Motion

open Module LinearMap Matrix

noncomputable section

variable {J X C K T : Type*}

/-- Abstract factorization, with aliases: tested slots need only agree on full
motions with their selected core columns. -/
theorem restrictionRank_le_nullity [Fintype C] (R : System J X) (A : Matrix K C ℝ)
    (core : C → X) (slots : T → X) (pick : T → C)
    (hcore : ∀ w : full R, restrictSlots R core w ∈ ker A.mulVecLin)
    (hsame : ∀ (w : full R) i, w.val (core (pick i)) = w.val (slots i)) :
    restrictionRank R slots ≤ Gram.nullity A := by
  let sample := (funLeft ℝ ℝ pick).comp (ker A.mulVecLin).subtype
  have hr : range (restrictSlots R slots) ≤ range sample := by
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨_, hcore w⟩, ?_⟩
    funext i
    change restrictSlots R core w (pick i) = restrictSlots R slots w i
    simpa only [restrictSlots_apply] using hsame w i
  exact (Submodule.finrank_mono hr).trans sample.finrank_range_le

variable {σ ι S I : Type*}

/-- Map both lab slots along a wire labelling. -/
abbrev wireSlot (f : ι → I) (c : ι × Fin 2) := (f c.1, c.2)

/-- Ordinary common-wire presentation: the finite rows are pulled back from
actual parent sites, with all four witnesses in the same core. -/
theorem parentCore_restrictionRank_le_nullity [Fintype ι]
    (P : S → Fin 4 ↪ I) (v : I → ℝ) (t : S → ℝ)
    (L : σ → Fin 4 ↪ ι) (site : σ → S) (wire : ι → I)
    (hrole : ∀ s j, wire (L s j) = P (site s) j) (pick : T → ι × Fin 2) :
    restrictionRank (siteRows P v t) (wireSlot wire ∘ pick) ≤
      Gram.nullity (Gram.fourJacobian L (v ∘ wire) (t ∘ site)) := by
  apply restrictionRank_le_nullity _ _ (wireSlot wire) _ pick _ (fun _ _ => rfl)
  intro w
  change Gram.fourJacobian L _ _ *ᵥ _ = 0
  funext ⟨s,o⟩
  rw [Gram.fourJacobian_mulVec]
  have hw := (mem_full_iff ..).mp w.property (site s,o)
  rw [siteRows, pairing_siteRow] at hw
  simpa only [Function.comp_def, restrictSlots_apply, wireSlot, hrole, Pi.zero_apply] using hw

open Process

/-- Occurrences of names in one finite four-witness table. These are just
indices and live/equality bits, not a spatial core extraction theorem. -/
structure FlagCore (x : Code) (L : σ → Fin 4 ↪ ι) where
  cell : σ → Cell
  wire : ι → Flag
  live : ∀ s, x.live (cell s) = true
  same : ∀ s j, x.same (cell s,j) (wire (L s j)) = true

namespace FlagCore

variable {x : Code} {L : σ → Fin 4 ↪ ι} (D : FlagCore x L)

abbrev speed (i : ι) := x.vel (D.wire i)
abbrev offset (i : ι) := x.off (D.wire i)
abbrev time (s : σ) := (x.pos (D.cell s)).1
abbrev height (s : σ) := (x.pos (D.cell s)).2

private theorem profile_same (w : full (flagRows x)) {i j : Flag} (h : x.same i j = true)
    (c : Fin 2) : w.val (i,c) = w.val (j,c) := by
  simpa [flagRows, h, sub_eq_zero] using (mem_full_iff ..).mp w.property (.inr (.inl ((i,j),c)))

/-- Restriction to the chosen finite names lands in this particular labelled
Jacobian kernel. Site flags need not themselves be name representatives. -/
theorem restrict_mem_ker [Fintype ι] (N : NameLaw x) (w : full (flagRows x)) :
    restrictSlots (flagRows x) (wireSlot D.wire) w ∈ ker (Gram.fourJacobian L D.speed D.time).mulVecLin := by
  change Gram.fourJacobian L _ _ *ᵥ _ = 0
  funext ⟨s,o⟩
  rw [Gram.fourJacobian_mulVec]
  have hw := (mem_full_iff ..).mp w.property (.inl (D.cell s,o))
  have hv (j) : D.speed (L s j) = x.vel (D.cell s,j) := (N.same_data (D.same s j)).2.2.1.symm
  have hs (j c) : w.val (D.wire (L s j),c) = w.val ((D.cell s,j),c) :=
    (profile_same w (D.same s j) c).symm
  simpa only [flagRows, D.live, if_true, pairing_siteRow, Function.comp_def, restrictSlots_apply,
    wireSlot, hv, hs, time, Pi.zero_apply] using hw

/-- Test arbitrary occurrences of core names (not just the chosen `wire` flags).
Only one finite Gram nullity appears on the right. -/
theorem restrictionRank_le [Fintype ι] (N : NameLaw x) (slots : T → FlagSlot)
    (pick : T → ι) (hsame : ∀ i, x.same (slots i).1 (D.wire (pick i)) = true) :
    restrictionRank (flagRows x) slots ≤ Gram.nullity (Gram.fourJacobian L D.speed D.time) := by
  apply restrictionRank_le_nullity _ _ (wireSlot D.wire) _ (fun i => (pick i,(slots i).2))
    (D.restrict_mem_ker N)
  intro w i
  exact (profile_same w (hsame i) (slots i).2).symm

/-- In particular, any list of actual retained witness slots has this bound.
The list may mix sites, both scalar components, and repeated witnesses. -/
theorem witnessRank_le [Fintype ι] (N : NameLaw x) (s : T → σ) (j : T → Role) (c : T → Fin 2) :
    restrictionRank (flagRows x) (fun i => ((D.cell (s i),j i),c i)) ≤
      Gram.nullity (Gram.fourJacobian L D.speed D.time) :=
  D.restrictionRank_le N _ (fun i => L (s i) (j i)) fun i => D.same (s i) (j i)

/-- Full parent, physical lab coordinates. The quantitative hypotheses are
only about the supplied peeled core; name consistency supplies its true
incidences. The event on the left is a measurable base rank test for each
specified finite list (see `measurable_flagRestrictionRank`). -/
theorem visible_witnessRank [Fintype σ] [Fintype ι] (N : NameLaw x)
    (s : T → σ) (j : T → Role) (c : T → Fin 2) {B θ R s₀ Δ V t₀ : ℝ}
    (hR : 0 < R) (h8 : 8 ≤ θ * R) (hs₀ : 0 < s₀) (hΔ : 0 < Δ) (hV : 0 ≤ V)
    (hn : (Fintype.card ι : ℝ) ≤ B * R) (ht : ∀ p, |D.time p - t₀| ≤ R)
    (hv : ∀ i, |D.speed i| ≤ V)
    (hport : ∀ p a b, a ≠ b → Δ ≤ |D.speed (L p a) - D.speed (L p b)|)
    (hdeg : ∀ i, θ * R ≤ ((Gram.marks L i).card : ℝ))
    (hsites : ∀ p q, p ≠ q → s₀ ^ 2 ≤ (D.time q - D.time p) ^ 2 + (D.height q - D.height p) ^ 2) :
    (restrictionRank (flagRows x) (fun i => ((D.cell (s i),j i),c i)) : ℝ) ≤
      (2 * B * (2 * (2 * V) ^ 2) / (Δ ^ 2 * θ ^ 3 * (s₀ / Real.sqrt (1 + V ^ 2)) ^ 2 / 512)) ^ 2 := by
  apply (Nat.cast_le.mpr (D.witnessRank_le N s j c)).trans
  apply Gram.visible_lab_nullity L D.speed D.offset D.time D.height hR h8 hs₀ hΔ hV hn ht hv _
    hport hdeg hsites
  intro p a
  obtain ⟨_, _, hvel, hoff⟩ := N.same_data (D.same p a)
  change _ = x.off _ + x.vel _ * _
  rw [← hoff, ← hvel, Code.off]; ring

end FlagCore

end

end E101.Motion
