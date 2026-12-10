import Submission.TagGeometry

/-!
# Finite fibers of a tag frame

`fiber k M x y c` consists of the times in `Finset.range k` with tag `c`.
A frame's gap condition puts a nonempty fiber in one residue class modulo `g`;
its fill condition supplies every step between the first and last times.
-/

namespace Erdos138.Tag

variable {m : ℕ}

/-- The times strictly below `k` carrying tag `c`. -/
noncomputable def fiber (k M : ℕ) (x y : Fin m → ℝ) (c : Fin m → ℤ) : Finset ℕ :=
  (Finset.range k).filter (fun t => tag M x y t = c)

variable {k M : ℕ} {x y : Fin m → ℝ} {c : Fin m → ℤ}

@[simp] theorem mem_fiber {t : ℕ} :
    t ∈ fiber k M x y c ↔ t < k ∧ tag M x y t = c := by
  simp [fiber]

theorem fiber_nonempty_iff :
    (fiber k M x y c).Nonempty ↔ ∃ t < k, tag M x y t = c := by
  simp [Finset.Nonempty]

theorem mem_fiber_self {t : ℕ} (ht : t < k) :
    t ∈ fiber k M x y (tag M x y t) := mem_fiber.mpr ⟨ht, rfl⟩

variable (F : Frame k M x y)

theorem Frame.stride_injective (s : ℕ) : Function.Injective (fun i : ℕ => s + F.g * i) :=
  fun _ _ h => Nat.mul_left_cancel F.pos (Nat.add_left_cancel h)

theorem Frame.exists_stride_of_tag_eq {s t : ℕ} (hst : s ≤ t) (ht : t < k)
    (h : tag M x y s = tag M x y t) : ∃ i : ℕ, s + F.g * i = t := by
  obtain ⟨i, hi⟩ := F.gap hst ht h
  exact ⟨i, by omega⟩

/-- Canonical enumeration from the minimum. In particular, the maximum is the
last *actual* step of the enumeration, also for a singleton fiber. -/
theorem Frame.fiber_eq_min (c : Fin m → ℤ) (hc : (fiber k M x y c).Nonempty) :
    let S := fiber k M x y c
    S.min' hc + F.g * (S.card - 1) = S.max' hc ∧
      S = (Finset.range S.card).image (fun i => S.min' hc + F.g * i) := by
  let S := fiber k M x y c
  let a := S.min' hc
  let b := S.max' hc
  change a + F.g * (S.card - 1) = b ∧ S = (Finset.range S.card).image (fun i => a + F.g * i)
  have ha : a ∈ S := S.min'_mem hc
  have hb : b ∈ S := S.max'_mem hc
  have htag := (mem_fiber.mp ha).2.trans (mem_fiber.mp hb).2.symm
  obtain ⟨q, hend⟩ := F.exists_stride_of_tag_eq (S.min'_le b hb) (mem_fiber.mp hb).1 htag
  change a + F.g * q = b at hend
  have hk : a + F.g * q < k := hend.trans_lt (mem_fiber.mp hb).1
  have hcoll : tag M x y a = tag M x y (a + F.g * q) := hend.symm ▸ htag
  have hS : S = (Finset.range (q + 1)).image (fun i => a + F.g * i) := by
    ext t
    constructor
    · intro ht
      have htag' := (mem_fiber.mp ha).2.trans (mem_fiber.mp ht).2.symm
      obtain ⟨i, hi⟩ := F.exists_stride_of_tag_eq (S.min'_le t ht) (mem_fiber.mp ht).1 htag'
      change a + F.g * i = t at hi
      have htb : t ≤ b := S.le_max' t ht
      have hmul : F.g * i ≤ F.g * q := by omega
      have hiq := Nat.le_of_mul_le_mul_left hmul F.pos
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hiq), hi⟩
    · intro ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have hiq := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hle := Nat.add_le_add_left (Nat.mul_le_mul_left F.g hiq) a
      exact mem_fiber.mpr ⟨hle.trans_lt hk, (F.fill hk hcoll i hiq).trans (mem_fiber.mp ha).2⟩
  have hcard : S.card = q + 1 := by
    rw [hS, Finset.card_image_of_injective _ (F.stride_injective a), Finset.card_range]
  simpa only [hcard, Nat.add_sub_cancel] using And.intro hend hS

/-- Every nonempty tag fiber is exactly a stride-`g` interval of its own
cardinality, and the last point still lies in `range k`. -/
theorem Frame.fiber_eq (c : Fin m → ℤ) (hc : (fiber k M x y c).Nonempty) :
    ∃ s : ℕ, s + F.g * ((fiber k M x y c).card - 1) < k ∧ tag M x y s = c ∧
      fiber k M x y c = (Finset.range (fiber k M x y c).card).image (fun i => s + F.g * i) := by
  let S := fiber k M x y c
  obtain ⟨hend, hS⟩ := F.fiber_eq_min c hc
  exact ⟨S.min' hc, hend.trans_lt (mem_fiber.mp (S.max'_mem hc)).1,
    (mem_fiber.mp (S.min'_mem hc)).2, hS⟩

/-- Pointwise version of the canonical enumeration. -/
theorem Frame.mem_fiber_iff (c : Fin m → ℤ) (hc : (fiber k M x y c).Nonempty) {t : ℕ} :
    let S := fiber k M x y c
    t ∈ S ↔ ∃ i < S.card, S.min' hc + F.g * i = t := by
  let S := fiber k M x y c
  calc
    t ∈ S ↔ t ∈ (Finset.range S.card).image (fun i => S.min' hc + F.g * i) :=
      Iff.of_eq (congrArg (fun T : Finset ℕ => t ∈ T) (F.fiber_eq_min c hc).2)
    _ ↔ _ := by simp [S, Finset.mem_image]

/-- Along the enumerated fiber the unscaled floors advance by the frame's
common vector `v`, with no collision or range proof required from the caller. -/
theorem Frame.fiber_floor_inc (c : Fin m → ℤ) (hc : (fiber k M x y c).Nonempty)
    {i : ℕ} (hi : i < (fiber k M x y c).card) (r : Fin m) :
    let s := (fiber k M x y c).min' hc
    ⌊x r + ((s + F.g * i : ℕ) : ℝ) * y r⌋ = ⌊x r + (s : ℝ) * y r⌋ + (i : ℤ) * F.v r := by
  let S := fiber k M x y c
  have h := mem_fiber.mp ((F.mem_fiber_iff c hc).mpr ⟨i, hi, rfl⟩)
  exact F.floor_inc h.1 ((mem_fiber.mp (S.min'_mem hc)).2.trans h.2.symm) r

/-- A fiber of multiplicity at least two contains a pair separated by exactly `g`. -/
theorem Frame.exists_adjacent_of_card (c : Fin m → ℤ) (h₂ : 2 ≤ (fiber k M x y c).card) :
    ∃ s : ℕ, s + F.g < k ∧ tag M x y s = c ∧ tag M x y (s + F.g) = c := by
  let S := fiber k M x y c
  have hn : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h₂)
  have h : S.min' hn + F.g * 1 ∈ S := (F.mem_fiber_iff c hn).mpr ⟨1, h₂, rfl⟩
  have h' := mem_fiber.mp h
  rw [Nat.mul_one] at h'
  exact ⟨S.min' hn, h'.1, (mem_fiber.mp (S.min'_mem hn)).2, h'.2⟩

theorem Frame.fiber_span_lt (c : Fin m → ℤ) (hc : (fiber k M x y c).Nonempty) :
    F.g * ((fiber k M x y c).card - 1) < k := by
  obtain ⟨s, hk, _, _⟩ := F.fiber_eq c hc
  exact (Nat.le_add_left _ s).trans_lt hk

theorem Frame.fiber_drift (c : Fin m → ℤ) (hc : (fiber k M x y c).Nonempty) (r : Fin m) :
    |(M : ℝ) * ((F.g : ℝ) * y r - (F.v r : ℝ))| * (((fiber k M x y c).card - 1 : ℕ) : ℝ) < 1 := by
  let S := fiber k M x y c
  have hend := (F.fiber_eq_min c hc).1
  have htag := (mem_fiber.mp (S.min'_mem hc)).2.trans (mem_fiber.mp (S.max'_mem hc)).2.symm
  exact F.drift (hend.trans_lt (mem_fiber.mp (S.max'_mem hc)).1) (hend.symm ▸ htag) r

/-- A bound relative to the particular fiber, even if it is not maximal. -/
theorem Frame.sub_le_fiber_span {s t : ℕ} (hs : s ∈ fiber k M x y c) (ht : t ∈ fiber k M x y c) :
    t - s ≤ F.g * ((fiber k M x y c).card - 1) := by
  let S := fiber k M x y c
  have hn : S.Nonempty := ⟨s, hs⟩
  have ha : S.min' hn ≤ s := S.min'_le s hs
  have hb : t ≤ S.max' hn := S.le_max' t ht
  have he : S.min' hn + F.g * (S.card - 1) = S.max' hn := (F.fiber_eq_min c hn).1
  change t - s ≤ F.g * (S.card - 1)
  omega

/-- Largest tag multiplicity on `range k`, with value zero for the empty range. -/
noncomputable def longest (k M : ℕ) (x y : Fin m → ℝ) : ℕ :=
  ((Finset.range k).image (tag M x y)).sup (fun c => (fiber k M x y c).card)

theorem fiber_card_le_longest (c : Fin m → ℤ) :
    (fiber k M x y c).card ≤ longest k M x y := by
  rcases (fiber k M x y c).eq_empty_or_nonempty with he | hn
  · simp [he]
  · obtain ⟨t, ht, h⟩ := fiber_nonempty_iff.mp hn
    exact Finset.le_sup (f := fun d => (fiber k M x y d).card)
      (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, h⟩)

theorem longest_le_iff {L : ℕ} :
    longest k M x y ≤ L ↔ ∀ c, (fiber k M x y c).card ≤ L :=
  ⟨fun h c => (fiber_card_le_longest c).trans h, fun h => Finset.sup_le fun c _ => h c⟩

theorem longest_le_k : longest k M x y ≤ k := by
  apply longest_le_iff.mpr
  intro c
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)

/-- On a nonempty range the maximum is attained by a nonempty fiber. -/
theorem exists_fiber_card_eq_longest (hk : 0 < k) :
    ∃ c, (fiber k M x y c).Nonempty ∧ (fiber k M x y c).card = longest k M x y := by
  let T := (Finset.range k).image (tag M x y)
  have hn : T.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)⟩
  obtain ⟨c, hc, h⟩ := T.exists_mem_eq_sup hn (fun d => (fiber k M x y d).card)
  obtain ⟨t, ht, htag⟩ := Finset.mem_image.mp hc
  exact ⟨c, ⟨t, mem_fiber.mpr ⟨Finset.mem_range.mp ht, htag⟩⟩, h.symm⟩

theorem Frame.longest_span_lt (hk : 0 < k) : F.g * (longest k M x y - 1) < k := by
  obtain ⟨c, hc, h⟩ := exists_fiber_card_eq_longest (M := M) (x := x) (y := y) hk
  rw [← h]
  exact F.fiber_span_lt c hc

theorem Frame.longest_drift (hk : 0 < k) (r : Fin m) :
    |(M : ℝ) * ((F.g : ℝ) * y r - (F.v r : ℝ))| * ((longest k M x y - 1 : ℕ) : ℝ) < 1 := by
  obtain ⟨c, hc, h⟩ := exists_fiber_card_eq_longest (M := M) (x := x) (y := y) hk
  rw [← h]
  exact F.fiber_drift c hc r

theorem Frame.collision_sub_le {s t : ℕ} (hst : s ≤ t) (ht : t < k)
    (h : tag M x y s = tag M x y t) : t - s ≤ F.g * (longest k M x y - 1) := by
  have hs := mem_fiber_self (M := M) (x := x) (y := y) (hst.trans_lt ht)
  exact (F.sub_le_fiber_span hs (mem_fiber.mpr ⟨ht, h.symm⟩)).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (fiber_card_le_longest _) 1))

theorem Frame.collision_dist_le {s t : ℕ} (hs : s < k) (ht : t < k)
    (h : tag M x y s = tag M x y t) : Nat.dist s t ≤ F.g * (longest k M x y - 1) := by
  rcases le_total s t with hst | hts
  · simpa only [Nat.dist_eq_sub_of_le hst] using F.collision_sub_le hst ht h
  · simpa only [Nat.dist_eq_sub_of_le_right hts] using F.collision_sub_le hts hs h.symm

/-- The three longest-fiber consequences together, with real subtraction in the drift bound. -/
theorem Frame.longest_bounds (hL : 2 ≤ longest k M x y) :
    let L := longest k M x y
    F.g * (L - 1) < k ∧
      (∀ r, |(M : ℝ) * ((F.g : ℝ) * y r - (F.v r : ℝ))| * ((L : ℝ) - 1) < 1) ∧
      ∀ {s t : ℕ}, s < k → t < k → tag M x y s = tag M x y t → Nat.dist s t ≤ F.g * (L - 1) := by
  have hk := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 2) hL) longest_le_k
  refine ⟨F.longest_span_lt hk, ?_, fun hs ht h => F.collision_dist_le hs ht h⟩
  intro r
  simpa only [Nat.cast_sub (by omega : 1 ≤ longest k M x y), Nat.cast_one] using F.longest_drift hk r

end Erdos138.Tag
