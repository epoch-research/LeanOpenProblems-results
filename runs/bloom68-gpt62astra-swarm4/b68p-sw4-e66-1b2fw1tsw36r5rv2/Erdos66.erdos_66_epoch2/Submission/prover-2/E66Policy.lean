import Submission.E66NativeInput

/-! Seam activation and raw halos shared by both endpoints in neighboring physical layouts. -/
set_option autoImplicit false
noncomputable section
open E66Layout Finset
namespace E66Policy
variable (L : ℕ → Layout) (mon : ℕ → Finset Link) (span : ℕ → ℕ)

def changed (t : ℕ) : Finset Link := ((L t).links \ (L (t-1)).links) ∪ ((L t).links \ (L (t+1)).links)
def active (t : ℕ) := mon t ∪ changed L t
def halo (t : ℕ) := active L mon (t-1) ∪ active L mon t ∪ active L mon (t+1)
def rawLinks (t : ℕ) := (L t).links ∩ halo L mon t
/-- With the period, the top slab reads `b/Q_old` when its lower edge is below the old period. -/
def topSlot (t : ℕ) : Slot := ⟨2*(L t).half - span t, 2*(L t).half-(2*(L t).half-span t)⟩
def extra (t : ℕ) : Finset Slot := insert (topSlot L span t)
  ((rawLinks L mon t).image Link.xs ∪ (rawLinks L mon t).image Link.ys)

def install (P : SitePlan) : SitePlan :=
  { P with active := active P.layout mon, extra := extra P.layout mon span }

theorem mon_sub (t : ℕ) : mon t ⊆ active L mon t := subset_union_left
theorem changed_sub (t : ℕ) : changed L t ⊆ active L mon t := subset_union_right
theorem top_mem (t : ℕ) : topSlot L span t ∈ extra L mon span t := mem_insert_self ..

theorem mem_of_unchanged {t u : ℕ} {e : Link} (ht : t ≤ u+1) (hu : u ≤ t+1)
    (he : e ∈ (L t).links) (hn : e ∉ changed L t) : e ∈ (L u).links := by
  by_contra hx
  rcases (show u=t-1 ∨ u=t ∨ u=t+1 by omega) with h|h|h
  · exact hn (mem_union_left _ (mem_sdiff.mpr ⟨he,h ▸ hx⟩))
  · exact hx (h ▸ he)
  · exact hn (mem_union_right _ (mem_sdiff.mpr ⟨he,h ▸ hx⟩))

theorem keep {t u : ℕ} (ht : t ≤ u+1) (hu : u ≤ t+1) : (L t).links \ active L mon t ⊆ (L u).links :=
  fun _ he ↦ mem_of_unchanged L ht hu (mem_sdiff.mp he).1 (fun h ↦ (mem_sdiff.mp he).2 (changed_sub L mon t h))

theorem covered (P : SitePlan) {s t : ℕ} (hs : s ≤ t+1) (ht : t ≤ s+1) :
    E66NativeInput.Covered (install mon span P) s t := by
  dsimp only [E66NativeInput.Covered, E66NativeInput.inactive, install]
  split
  · exact ⟨keep P.layout mon hs ht,sdiff_subset⟩
  · exact ⟨sdiff_subset,keep P.layout mon ht hs⟩

theorem raw_values {t : ℕ} {e : Link} (h : e ∈ rawLinks L mon t) :
    e.xs ∈ extra L mon span t ∧ e.ys ∈ extra L mon span t :=
  ⟨mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ h)),
   mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h))⟩

theorem near_fields {t u : ℕ} {e : Link} (ht : t ≤ u+1) (hu : u ≤ t+1) (he : e ∈ (L t).links) :
    (e.xs ∈ extra L mon span t ∧ e.ys ∈ extra L mon span t) ∨
    (e ∉ active L mon t ∧ e ∈ (L u).links ∧ e ∉ active L mon u) := by
  by_cases hr : e ∈ rawLinks L mon t
  · exact .inl (raw_values L mon span hr)
  right
  have hall : e ∉ halo L mon t := fun h ↦ hr (mem_inter.mpr ⟨he,h⟩)
  have hA : e ∉ active L mon t := fun h ↦ hall (mem_union_left _ (mem_union_right _ h))
  refine ⟨hA,keep L mon ht hu (mem_sdiff.mpr ⟨he,hA⟩),?_⟩
  intro h
  rcases (show u=t-1 ∨ u=t ∨ u=t+1 by omega) with hx | hx | hx
  · exact hall (mem_union_left _ (mem_union_left _ (hx ▸ h)))
  · exact hA (hx ▸ h)
  · exact hall (mem_union_right _ (hx ▸ h))

theorem rawLinks_count (t : ℕ) {M : ℕ} (hm : ∀ u, (mon u).card ≤ M)
    (hc : ∀ u, (changed L u).card ≤ 4) : (rawLinks L mon t).card ≤ 3*(M+4) := by
  have h (s : ℕ) : (active L mon s).card ≤ M+4 := (card_union_le ..).trans (Nat.add_le_add (hm _) (hc _))
  have H := Nat.add_le_add (Nat.add_le_add (h (t-1)) (h t)) (h (t+1))
  exact ((card_le_card inter_subset_right).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))).trans (by omega : _ ≤ 3*(M+4))

theorem extra_count (t : ℕ) {M : ℕ} (hm : ∀ u, (mon u).card ≤ M) (hc : ∀ u, (changed L u).card ≤ 4) :
    (extra L mon span t).card ≤ 6*(M+4)+1 := by
  have h := rawLinks_count L mon t hm hc
  calc
    _ ≤ ((rawLinks L mon t).image Link.xs ∪ (rawLinks L mon t).image Link.ys).card + 1 := card_insert_le ..
    _ ≤ ((rawLinks L mon t).card + (rawLinks L mon t).card) + 1 := by
      gcongr; exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
    _ ≤ _ := by omega
end E66Policy
