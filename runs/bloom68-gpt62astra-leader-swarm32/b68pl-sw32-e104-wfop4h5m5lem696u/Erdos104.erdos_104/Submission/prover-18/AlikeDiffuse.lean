import Submission.FixedScores
import Submission.FixedSiteChord
import Submission.SiteChordPeak

/-! # A positive-density affine chart on the original heterogeneous site rosters

Use the *actual coordinate pairs* as the site roster of the hereditary
cut. Thus neither disjoint ambient types nor disjoint extensions of unused
labels are needed, including for a family selected inside an affine frame.
-/

namespace Erdos104.AlikeQuota

open Finset FixedSpokes PolarScores
attribute [local instance] Classical.propDecidable Classical.decEq

variable {E A B C I J : Type*}

/-- Relabeling by maps injective just on the participating factors preserves
all ordered-pair multiplicity bounds. -/
theorem cap_comp_on {S : Finset E} {b : E → B} {c : E → C} {d : ℕ}
    (h : Cap S b c d) (f : B → I) (g : C → J)
    (hf : Set.InjOn f (S.image b)) (hg : Set.InjOn g (S.image c)) :
    Cap S (f ∘ b) (g ∘ c) d := by
  classical
  intro i j
  let M := S.filter (fun e ↦ (f ∘ b) e = i ∧ (g ∘ c) e = j)
  change M.card ≤ d
  rcases M.eq_empty_or_nonempty with hm | ⟨o, ho⟩
  · simp [hm]
  obtain ⟨hos, hbo, hco⟩ := mem_filter.mp ho
  refine (card_le_card ?_).trans (h (b o) (c o))
  intro e he
  obtain ⟨hes, hbe, hce⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hes, hf (mem_image_of_mem _ hes) (mem_image_of_mem _ hos) (hbe.trans hbo.symm),
    hg (mem_image_of_mem _ hes) (mem_image_of_mem _ hos) (hce.trans hco.symm)⟩

/-- Monotonicity of the maximum of the three participating roster sizes. -/
theorem width_mono {S M : Finset E} (h : M ⊆ S) (b : E → B) (c : E → C) (a : E → A) :
    width M b c a ≤ width S b c a := max_le_max (card_le_card (image_subset_image h))
      (max_le_max (card_le_card (image_subset_image h)) (card_le_card (image_subset_image h)))

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- Genuine first-difference chart of the two common-profile roles. Only the
control-level dilution and the starting density set the density of its crossing
marks. The roster and any actual affine scores on it have unrelated universes. -/
theorem separated_cut (v : Valuation F Γ) (M : Finset E) (a : E → A) (b : E → B) (c : E → C)
    (x : A → F × F) (y : B → F × F) (z : C → F × F) (q : E → F × F)
    (χ : Residue v × Residue v) {n j d : ℕ}
    (wn : width M b c a ≤ n) (rich : n^2 ≤ j*M.card)
    (bc : Cap M b c d) (ca : Cap M c a d) (ba : Cap M b a d)
    (iy : Set.InjOn y (M.image b)) (iz : Set.InjOn z (M.image c))
    (norm : ∀ e ∈ M, Normalized v (x (a e)) (y (b e)) (z (c e)) (q e))
    (hc : ∀ e ∈ M, v (z (c e)).1 ≤ 1)
    (sites : ∀ e ∈ M, point v (y (b e)) = χ ∧ point v (z (c e)) = χ)
    (big : SiteChordPeak.dilution j d ≤ n)
    (thin : ∀ s, SiteChordPeak.dilution j d * ((M.image a).filter (fun i ↦ red v (x i).1 = s)).card ≤ n) :
    ∃ N ⊆ M, n^2 ≤ 8*j*(SiteChordPeak.dilution j d)^2*N.card ∧
      ∃ u : B → Residue v × Residue v, ∃ w : C → Residue v × Residue v,
      ∀ e ∈ N, let t := SiteChord.direction χ.1 (red v (x (a e)).1)
        SiteChord.score (u (b e)) t = SiteChord.score (w (c e)) t ∧ u (b e) ≠ w (c e) := by
  classical
  let f := y ∘ b
  let g := z ∘ c
  let α i := red v (x i).1
  let L := SiteChordPeak.dilution j d
  let R := (M.image f) ∪ (M.image g)
  have roles (e : E) (he : e ∈ M) : f e ∈ R ∧ g e ∈ R :=
    ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_image_of_mem _ he)⟩
  have rwid : R.card ≤ 2*n := by
    have fy : (M.image f).card ≤ (M.image b).card := by rw [← Finset.image_image]; exact card_image_le
    have gz : (M.image g).card ≤ (M.image c).card := by rw [← Finset.image_image]; exact card_image_le
    have wb := (max_le_iff.mp wn).1
    have wc := (max_le_iff.mp (max_le_iff.mp wn).2).1
    exact (card_union_le ..).trans (by omega)
  have hid : Set.InjOn (id : A → A) (M.image a) := Function.injective_id.injOn
  have bc' := cap_comp_on bc y z iy iz
  have ab' := cap_comp_on (FixedScores.cap_reverse ba) id y hid iy
  have ac' := cap_comp_on (FixedScores.cap_reverse ca) id z hid iz
  have hL : 0<L := SiteChordPeak.dilution_pos ..
  have dup (s : Residue v) : ((M.image a).filter (fun i ↦ α i=s)).card ≤ n/L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    rw [Nat.mul_comm]; exact thin s
  have ch : SiteChord.Chords v M f g (fun e ↦ SiteChord.direction χ.1 (α (a e))) Prod.fst Prod.snd := by
    apply SiteChord.chords_of_same_profile v M (x ∘ a) f g id q χ.1
    · exact norm
    · exact hc
    · exact fun e he ↦ congrArg Prod.fst (sites e he).1
    · exact fun e he ↦ congrArg Prod.fst (sites e he).2
  obtain ⟨U, _, _, Z, hd⟩ := SiteChordPeak.site_peak (v := v) M R a f g Prod.fst Prod.snd α χ.1
    roles rwid rich bc' ab' ac' dup big (Nat.mul_div_le n L)
    (fun T _ ht ↦ SiteChord.cut ch T ht (by exact fun _ _ _ _ eq ↦ eq))
  refine ⟨Z.crossing, fun _ he ↦ (Z.crossed he).1, hd, Z.box.pos ∘ y, Z.box.pos ∘ z, fun e he ↦ ?_⟩
  obtain ⟨_, _, _, neq, hit, _⟩ := Z.crossed he
  exact ⟨hit, fun eq ↦ neq (congrArg SiteChord.score eq)⟩

end Erdos104.AlikeQuota
