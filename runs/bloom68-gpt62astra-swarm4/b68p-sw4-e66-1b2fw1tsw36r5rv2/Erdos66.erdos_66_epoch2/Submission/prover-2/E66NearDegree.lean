import Submission.E66NearClass

/-!
# Degree of a literal near key

No guard or good-color assumption is made here. For fixed eras and fixed own key, the
only choices we count are the two slot poses and the root on each protected link.
-/

noncomputable section
namespace E66NearKey
open E66Layout E66NearMeta E66NearRow Finset
open scoped E66NearRow

variable {P : SitePlan} {τ : Shift} {s t n k d : ℕ}

/-- The quotient reads the bits above the layout; a regular tiling and all the
physical readings recover the entire remainder, even if the layout is empty. -/
private theorem DegreeAux.site_ext {a c : ℕ} (hR : (P.layout s).Regular)
    (hidx : P.idx s a = P.idx s c) (he : ∀ e ∈ (P.layout s).links,
      e.xs.value a = e.xs.value c ∧ e.ys.value a = e.ys.value c) : a = c := by
  let L := P.layout s
  have cover : CoveredBy L.slots ⟨0, 2 * L.half⟩ := by
    intro j hj
    have hj' : j < 2 * L.half := by simpa [Slot.stop] using hj.2
    by_cases h : j < L.half
    · obtain ⟨u, ⟨hu, hit⟩, _⟩ := hR.xpos.2 j (Nat.zero_le _) h
      exact ⟨u, mem_union_left _ hu, hit⟩
    · obtain ⟨u, ⟨hu, hit⟩, _⟩ := hR.ypos.2 j (le_of_not_gt h) hj'
      exact ⟨u, mem_union_right _ hu, hit⟩
  have reads (u : Slot) (hu : u ∈ L.slots) : u.value a = u.value c := by
    rcases mem_union.mp hu with hx | hy
    · obtain ⟨e, h, rfl⟩ := mem_image.mp hx; exact (he e h).1
    · obtain ⟨e, h, rfl⟩ := mem_image.mp hy; exact (he e h).2
  have remEq : a % L.period = c % L.period := by
    simpa only [Slot.value, Slot.radix, pow_zero, Nat.div_one, Layout.period]
      using value_eq_of_covered cover reads
  change a / L.period = c / L.period at hidx
  rw [← Nat.mod_add_div a L.period, ← Nat.mod_add_div c L.period, remEq, hidx]

/-- The union over **poses**, not over all field targets. The wrappers belong
only to the first endpoint; the other endpoint's macro is not an argument. -/
private def possibleValues (P : SitePlan) (e : Link) (n i j : ℕ) (wx wy : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (univ : Finset (Pose × Pose)).biUnion fun q ↦
    (row P e i j n q.1 q.2).image (valuesOfRoot P e i wx wy)

private theorem card_possibleValues (e : Link) (i j : ℕ) (wx wy : ℕ × ℕ)
    (hi : slope P e i ≠ 0) (hj : slope P e j ≠ 0) (hij : slope P e i + slope P e j ≠ 0) :
    (possibleValues P e n i j wx wy).card ≤ 32 := by
  calc
    _ ≤ (univ : Finset (Pose × Pose)).card * 2 :=
      card_biUnion_le_card_mul _ _ _ (fun q _ ↦ card_values_le_two P e i j n q.1 q.2 wx wy hi hj hij)
    _ = 32 := by decide

/-- An arbitrary finite set of *actual ordered pairs* of the same target, with a
fixed first key and fixed endpoint eras. Includes bad rows, ties, either orientation,
and pairs with different partner macro indices. No site-count hypotheses. -/
theorem card_ordered_fixed_eras {E : Finset (ℕ × ℕ)} (frame : Frame P s t)
    (pos : 0 < P.tagMod s) (sums : ∀ z ∈ E, z.1 + z.2 = n)
    (keys : ∀ z ∈ E, P.key z.1 = k) (eras : ∀ z ∈ E, P.era z.1 = s ∧ P.era z.2 = t)
    (pass : ∀ z ∈ E, z.1 ∈ P.carrier τ ∧ z.2 ∈ P.carrier τ) :
    E.card ≤ 32 ^ (protect P s).card := by
  classical
  obtain hE | ⟨r, hr⟩ := E.eq_empty_or_nonempty
  · simp [hE]
  -- Freeze observed wrappers and tags at any representative of this nonempty fiber.
  have keyAt (z) (hz : z ∈ E) : P.keyAt s z.1 = k := by
    simpa only [SitePlan.key, (eras z hz).1] using keys z hz
  let V (e : Link) := possibleValues P e n (P.tag s r.1) (P.tag t r.2)
    (wrap P e.xs r.1) (wrap P e.ys r.1)
  let code (z : ℕ × ℕ) (e : Link) (_ : e ∈ protect P s) := (e.xs.value z.1, e.ys.value z.1)
  have lands (z) (hz : z ∈ E) : code z ∈ (protect P s).pi V := by
    apply mem_pi.mpr
    intro e he
    have hk := (keyAt z hz).trans (keyAt r hr).symm
    have ownTag := (SitePlan.keyAt_info hk).2.2
    have otherTag := partner_tag_of_bottom (sums z hz) (sums r hr) hk frame.bottom.choose_spec
    have hel := (mem_protect.mp he).1
    have wx := wrap_of_keyAt_eq hk (mem_union_left _ (mem_image_of_mem Link.xs hel))
    have wy := wrap_of_keyAt_eq hk (mem_union_right _ (mem_image_of_mem Link.ys hel))
    obtain ⟨ha, hb⟩ := pass z hz
    change P.allowedAt τ (P.era z.1) z.1 at ha
    change P.allowedAt τ (P.era z.2) z.2 at hb
    rw [(eras z hz).1] at ha
    rw [(eras z hz).2] at hb
    obtain ⟨hu, hv⟩ := frame.unshifted pos he ha hb
    refine mem_biUnion.mpr ⟨(pose P e.xs z.1 z.2, pose P e.ys z.1 z.2), mem_univ _, ?_⟩
    simpa only [ownTag, otherTag, wx, wy] using values_mem_image (sums z hz) hu hv
  have inj : Set.InjOn code (E : Set (ℕ × ℕ)) := by
    intro z hz w hw heq
    have hk := (keyAt z hz).trans (keyAt w hw).symm
    have eqOwn : z.1 = w.1 := by
      apply DegreeAux.site_ext frame.regular (SitePlan.keyAt_info hk).2.1
      intro e he
      by_cases raw : Raw P s e
      · exact ⟨value_eq_of_covered raw.1 (readouts_of_keyAt_eq hk).extra,
          value_eq_of_covered raw.2 (readouts_of_keyAt_eq hk).extra⟩
      · exact Prod.mk.inj (congrFun (congrFun heq e) (mem_protect.mpr ⟨he, raw⟩))
    have hsum := sums z hz
    have hsum' := sums w hw
    exact Prod.ext eqOwn (by omega)
  calc
    E.card ≤ ((protect P s).pi V).card := card_le_card_of_injOn code (fun _ hz ↦ lands _ hz) inj
    _ = ∏ e ∈ protect P s, (V e).card := card_pi _ _
    _ ≤ 32 ^ (protect P s).card := by
      apply prod_le_pow_card
      intro e he
      obtain ⟨hi, hj, hij⟩ := frame.actual_units pos he r.1 r.2
      exact card_possibleValues e _ _ _ _ hi hj hij

/-- Only **partner** eras are charged. In any nonempty fiber, `keyAt_info`
fixes the own era, even if the key is tied with the target on coarse reads. -/
theorem card_ordered_of_menu {E : Finset (ℕ × ℕ)} {H : Finset ℕ}
    (sums : ∀ z ∈ E, z.1 + z.2 = n) (keys : ∀ z ∈ E, P.key z.1 = k)
    (pass : ∀ z ∈ E, z.1 ∈ P.carrier τ ∧ z.2 ∈ P.carrier τ)
    (menu : ∀ z ∈ E, P.era z.2 ∈ H)
    (frame : ∀ z ∈ E, Frame P (P.era z.1) (P.era z.2))
    (pos : ∀ z ∈ E, 0 < P.tagMod (P.era z.1))
    (width : ∀ z ∈ E, (protect P (P.era z.1)).card ≤ d) :
    E.card ≤ H.card * 32 ^ d := by
  classical
  rw [Nat.mul_comm]
  apply card_le_mul_card_image_of_maps_to menu
  intro t _
  let F := E.filter (fun z ↦ P.era z.2 = t)
  change F.card ≤ _
  obtain hF | ⟨r, hr⟩ := F.eq_empty_or_nonempty
  · simp [hF]
  have mem {z : ℕ × ℕ} (hz : z ∈ F) : z ∈ E ∧ P.era z.2 = t := mem_filter.mp hz
  have hr' := (mem hr).1
  have fr : Frame P (P.era r.1) t := (mem hr).2 ▸ frame r hr'
  have cap := card_ordered_fixed_eras fr (pos r hr')
    (fun z hz ↦ sums z (mem hz).1) (fun z hz ↦ keys z (mem hz).1) (by
      intro z hz
      exact ⟨(SitePlan.keyAt_info ((keys z (mem hz).1).trans (keys r hr').symm)).1, (mem hz).2⟩)
    (fun z hz ↦ pass z (mem hz).1)
  exact cap.trans (Nat.pow_le_pow_right (by decide) (width r hr'))

/-- Geometry for a set of smaller-endpoint records. Only ordered era pairs
which actually occur (in either orientation) need frames. `H` may be the
usual two-era menu; the count holds for arbitrary finite menus. -/
structure DegreeGeometry (P : SitePlan) (n : ℕ) (S H : Finset ℕ) (d : ℕ) : Prop where
  menu : ∀ a ∈ S, P.era a ∈ H ∧ P.era (n-a) ∈ H
  frames : ∀ a ∈ S, Frame P (P.era a) (P.era (n-a)) ∧ Frame P (P.era (n-a)) (P.era a)
  positive : ∀ s ∈ H, 0 < P.tagMod s
  width : ∀ s ∈ H, (protect P s).card ≤ d

/-- In particular a bound on the total number of own links suffices for `width`. -/
theorem card_protect_le_links (P : SitePlan) (s : ℕ) :
    (protect P s).card ≤ (P.layout s).links.card :=
  card_le_card (fun _ he ↦ (mem_protect.mp he).1)

variable {S H : Finset ℕ}

theorem DegreeGeometry.mono {A : Finset ℕ} (g : DegreeGeometry P n S H d) (h : A ⊆ S) :
    DegreeGeometry P n A H d :=
  ⟨fun a ha ↦ g.menu a (h ha), fun a ha ↦ g.frames a (h ha), g.positive, g.width⟩

/-- Actual records querying coin `k`, in either role; a loop would count once. -/
abbrev incidences (P : SitePlan) (n : ℕ) (S : Finset ℕ) (k : ℕ) : Finset ℕ :=
  S.filter (fun a ↦ P.key a = k ∨ P.key (n-a) = k)

private theorem from_pool {a : ℕ} (ha : a ∈ (P.host τ).pool n) :
    a < n-a ∧ a + (n-a) = n ∧ a ∈ P.carrier τ ∧ n-a ∈ P.carrier τ := by
  classical
  obtain ⟨hr, ho, hL, hR⟩ := mem_filter.mp ha
  have := mem_range.mp hr
  exact ⟨ho, by omega, hL, hR⟩

/-- Combine both orientations *before* counting a key fiber. Returning the smaller
endpoint takes the ordered-pair fiber onto all incidences, so even the factor two
for separate endpoint roles can be omitted. -/
theorem card_incidences_le (sub : S ⊆ (P.host τ).pool n) (g : DegreeGeometry P n S H d) (k : ℕ) :
    (incidences P n S k).card ≤ H.card * 32 ^ d := by
  classical
  let pairs := S.biUnion (fun a ↦ ({(a,n-a), (n-a,a)} : Finset (ℕ × ℕ)))
  let E := pairs.filter (fun z ↦ P.key z.1 = k)
  have spec (z) (hz : z ∈ E) : z.1 + z.2 = n ∧ (z.1 ∈ P.carrier τ ∧ z.2 ∈ P.carrier τ) ∧
      (P.era z.1 ∈ H ∧ P.era z.2 ∈ H) ∧ Frame P (P.era z.1) (P.era z.2) := by
    obtain ⟨a, ha, hpair⟩ := mem_biUnion.mp (mem_filter.mp hz).1
    obtain ⟨_, hsum, hL, hR⟩ := from_pool (sub ha)
    obtain ⟨mL, mR⟩ := g.menu a ha
    obtain ⟨fL, fR⟩ := g.frames a ha
    rcases mem_insert.mp hpair with rfl | hrev
    · exact ⟨hsum, ⟨hL, hR⟩, ⟨mL, mR⟩, fL⟩
    · obtain rfl := mem_singleton.mp hrev
      exact ⟨(Nat.add_comm ..).trans hsum, ⟨hR, hL⟩, ⟨mR, mL⟩, fR⟩
  have count : E.card ≤ H.card * 32 ^ d :=
    card_ordered_of_menu (fun z hz ↦ (spec z hz).1) (fun _ hz ↦ (mem_filter.mp hz).2)
      (fun z hz ↦ (spec z hz).2.1) (fun z hz ↦ (spec z hz).2.2.1.2)
      (fun z hz ↦ (spec z hz).2.2.2) (fun z hz ↦ g.positive _ (spec z hz).2.2.1.1)
      (fun z hz ↦ g.width _ (spec z hz).2.2.1.1)
  have cover : incidences P n S k ⊆ E.image (fun z ↦ min z.1 z.2) := by
    intro a h
    obtain ⟨ha, key | key⟩ := mem_filter.mp h
    · refine mem_image.mpr ⟨(a,n-a), mem_filter.mpr ⟨?_, key⟩, min_eq_left (from_pool (sub ha)).1.le⟩
      exact mem_biUnion.mpr ⟨a, ha, mem_insert_self ..⟩
    · refine mem_image.mpr ⟨(n-a,a), mem_filter.mpr ⟨?_, key⟩, min_eq_right (from_pool (sub ha)).1.le⟩
      exact mem_biUnion.mpr ⟨a, ha, mem_insert_of_mem (mem_singleton_self _)⟩
  exact (card_le_card cover).trans (card_image_le.trans count)

/-- The literal f39 dependency neighborhood (including the queried record itself)
is covered by the incidences of its two keys. Valid also for query sites outside `S`. -/
theorem overlap_le (sub : S ⊆ (P.host τ).pool n) (g : DegreeGeometry P n S H d) (a : ℕ) :
    E66Certificate.overlap (P.host τ) n S a ≤ 2 * H.card * 32 ^ d := by
  classical
  let I := incidences P n S
  have cover : (S.filter fun b ↦ ¬Disjoint ((P.host τ).support n a) ((P.host τ).support n b)) ⊆
      I (P.key a) ∪ I (P.key (n-a)) := by
    intro b hb
    obtain ⟨hm, hnd⟩ := mem_filter.mp hb
    obtain ⟨l, hl, hl'⟩ := Finset.not_disjoint_iff.mp hnd
    change l ∈ ({P.key a, P.key (n-a)} : Finset ℕ) at hl
    change l ∈ ({P.key b, P.key (n-b)} : Finset ℕ) at hl'
    simp only [mem_insert, mem_singleton] at hl hl'
    have hit : b ∈ I l := mem_filter.mpr ⟨hm, hl'.imp Eq.symm Eq.symm⟩
    exact hl.elim (fun h ↦ mem_union_left _ (h ▸ hit)) (fun h ↦ mem_union_right _ (h ▸ hit))
  calc
    _ ≤ (I (P.key a) ∪ I (P.key (n-a))).card := card_le_card cover
    _ ≤ (I (P.key a)).card + (I (P.key (n-a))).card := card_union_le ..
    _ ≤ H.card * 32 ^ d + H.card * 32 ^ d := add_le_add (card_incidences_le sub g _) (card_incidences_le sub g _)
    _ = 2 * H.card * 32 ^ d := by rw [Nat.mul_assoc, two_mul]

/-- Pointwise certificate bound for the actual bad mask intersected with the
shifted pool. Geometry need only be checked on the represented sites. -/
theorem overlap_badClip_le (g : DegreeGeometry P n (S ∩ (P.host τ).pool n) H d) (a : ℕ) :
    E66Certificate.overlap (P.host τ) n (badClip P n S ∩ (P.host τ).pool n) a ≤
      4 * H.card * 32 ^ d := by
  have sub : badClip P n S ∩ (P.host τ).pool n ⊆ S ∩ (P.host τ).pool n := by
    intro b hb
    exact mem_inter.mpr ⟨(mem_badClip.mp (mem_inter.mp hb).1).1, (mem_inter.mp hb).2⟩
  exact (overlap_le inter_subset_right (g.mono sub) a).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))

/-- The `bounded_bad_degree` field for the near bad branch, in its band/eventual
form. The menu and link bound may be chosen separately for each represented target. -/
theorem bounded_bad_degree {S : ℕ → Finset ℕ} {D : ℕ → ℕ}
    (geom : ∀ᶠ j : ℕ in Filter.atTop, ∀ n ∈ E66Certificate.band j, ∃ (H : Finset ℕ) (d : ℕ),
      DegreeGeometry P n (S n ∩ (P.host τ).pool n) H d ∧ 4 * H.card * 32 ^ d ≤ D j) :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ n ∈ E66Certificate.band j,
      ∀ a ∈ badClip P n (S n) ∩ (P.host τ).pool n,
        E66Certificate.overlap (P.host τ) n (badClip P n (S n) ∩ (P.host τ).pool n) a ≤ D j := by
  filter_upwards [geom] with j hj n hn a _
  obtain ⟨H, d, g, bound⟩ := hj n hn
  exact (overlap_badClip_le g a).trans bound

end E66NearKey
