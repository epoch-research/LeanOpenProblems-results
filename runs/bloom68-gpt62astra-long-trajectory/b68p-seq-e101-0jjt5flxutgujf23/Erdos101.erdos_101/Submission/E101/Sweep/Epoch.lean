import Submission.E101.Sweep.Phase

/-! # Cropping a tape by rank bands and boundary-hit epochs

For a fixed band, the epoch of a step is the number of earlier boundary hits
of that band, divided by `k`. Thus the hit closing an epoch is still charged
to that epoch. A crop consists of the marks in the band at its starting time
together with the entire blocks of that epoch's hits. All steps contribute to
motion, but only the specified rich steps contribute to the density estimate.
-/

namespace E101.Sweep

open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X]

/-- For an injective numbering, one quotient fiber has at most `k` elements:
within the fiber the remainder recovers the number. -/
private theorem card_div_fiber {α : Type*} (A : Finset α) (f : α → ℕ)
    (hf : Set.InjOn f A) {k : ℕ} (hk : 0 < k) (q : ℕ) :
    (A.filter (fun x => f x / k = q)).card ≤ k := by
  refine le_trans ?_ (card_range k).le
  apply card_le_card_of_injOn (fun x => f x % k)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hk)
  · intro x hx y hy hmod
    obtain ⟨hxA, hxq⟩ := mem_filter.mp hx
    obtain ⟨hyA, hyq⟩ := mem_filter.mp hy
    exact hf hxA hyA (Nat.ext_div_mod (hxq.trans hyq.symm) hmod)

private abbrev lowBand (D : Tape X) (k s t : ℕ) := (D.left t + s) / k
private abbrev highBand (D : Tape X) (k s t : ℕ) := (D.left t + 3 + s) / k
private abbrev markBand (D : Tape X) (k s t : ℕ) (x : X) := (D.rank t x + s) / k

private def marks (D : Tape X) (k s b t : ℕ) : Finset X :=
  univ.filter fun x => markBand D k s t x = b

private def hits (D : Tape X) (k s b : ℕ) : Finset ℕ :=
  (D.boundarySteps k s).filter fun t => lowBand D k s t = b ∨ highBand D k s t = b

private theorem mem_hits {D : Tape X} {k s b t : ℕ} : t ∈ hits D k s b ↔
    t < D.len ∧ lowBand D k s t ≠ highBand D k s t ∧
      (lowBand D k s t = b ∨ highBand D k s t = b) := by
  simp [hits, Tape.boundarySteps, lowBand, highBand, and_assoc]

/-- A length-four event window meets only the bands of its endpoints. -/
private theorem window_bands {k s l r : ℕ} (hk : 4 ≤ k) (hr : l ≤ r ∧ r < l + 4) :
    (r+s)/k = (l+s)/k ∨ (r+s)/k = (l+3+s)/k := by
  have h₁ : (l+s)/k ≤ (r+s)/k := Nat.div_le_div_right (by omega)
  have h₂ : (r+s)/k ≤ (l+3+s)/k := Nat.div_le_div_right (by omega)
  have h₃ : (l+3+s)/k ≤ (l+s)/k + 1 := calc
    _ ≤ (l+s+k)/k := Nat.div_le_div_right (by omega)
    _ = _ := Nat.add_div_right _ (by omega)
  omega

/-- A label seen in band `b` after a step either was there before or belongs
to the block of a hit of `b`. -/
private theorem prev_or_hit {D : Tape X} {k s b t : ℕ} {x : X} (hk : 4 ≤ k)
    (ht : t < D.len) (hnew : markBand D k s (t+1) x = b) :
    markBand D k s t x = b ∨ t ∈ hits D k s b ∧ x ∈ D.block t := by
  by_cases hx : x ∈ D.block t
  · have pre : markBand D k s t x = lowBand D k s t ∨
        markBand D k s t x = highBand D k s t := window_bands hk (D.before t ht x hx)
    have post : markBand D k s (t+1) x = lowBand D k s t ∨
        markBand D k s (t+1) x = highBand D k s t := window_bands hk (D.after t ht x hx)
    by_cases safe : lowBand D k s t = highBand D k s t
    · rw [← safe, or_self] at pre post
      exact Or.inl (pre.trans (post.symm.trans hnew))
    · refine Or.inr ⟨mem_hits.mpr ⟨ht, safe, ?_⟩, hx⟩
      exact post.elim (fun h => Or.inl (h.symm.trans hnew)) (fun h => Or.inr (h.symm.trans hnew))
  · exact Or.inl (by simpa only [markBand, D.still t ht x hx] using hnew)

private def past (H : Finset ℕ) (t : ℕ) := (H.filter (· < t)).card
private abbrev epoch (H : Finset ℕ) (k t : ℕ) := past H t / k

private theorem epoch_mono (H : Finset ℕ) (k : ℕ) : Monotone (epoch H k) := by
  intro i j hij
  apply Nat.div_le_div_right
  exact card_le_card (monotone_filter_right H fun _ _ h => lt_of_lt_of_le h hij)

private theorem past_inj (H : Finset ℕ) : Set.InjOn (past H) H := by
  suffices StrictMonoOn (past H) H from this.injOn
  intro i hi j _ hij
  apply card_lt_card
  apply (ssubset_iff_of_subset (monotone_filter_right H fun _ _ h => lt_trans h hij)).mpr
  exact ⟨i, mem_filter.mpr ⟨hi, hij⟩, by simp⟩

private def epochHits (H : Finset ℕ) (k e : ℕ) := H.filter fun t => epoch H k t = e

private def crop (D : Tape X) (k s b e a : ℕ) : Finset X :=
  marks D k s b a ∪ (epochHits (hits D k s b) k e).biUnion D.block

private theorem crop_card_le (D : Tape X) {k : ℕ} (s b e a : ℕ) (hk : 0 < k)
    (ha : a ≤ D.len) : (crop D k s b e a).card ≤ 5*k := by
  have hmarks : (marks D k s b a).card ≤ k :=
    card_div_fiber univ (fun x => D.rank a x + s)
      (fun _ _ _ _ he => D.inj a ha (Nat.add_right_cancel he)) hk b
  let H := hits D k s b
  have hcount : (epochHits H k e).card ≤ k := card_div_fiber H (past H) (past_inj H) hk e
  have hblocks := card_biUnion_le_card_mul (epochHits H k e) D.block 4
    (fun j hj => D.block_le j (mem_hits.mp (mem_filter.mp hj).1).1)
  calc
    _ ≤ (marks D k s b a).card + ((epochHits H k e).biUnion D.block).card := card_union_le ..
    _ ≤ k + k*4 := Nat.add_le_add hmarks (hblocks.trans (Nat.mul_le_mul_right 4 hcount))
    _ = 5*k := by omega

/-- Band marks remain supported from `a` through `t` if both times have the
same hit quotient. All intermediate times have that quotient by monotonicity. -/
private theorem marks_subset_crop (D : Tape X) {k s b e a t : ℕ} (hk : 4 ≤ k)
    (hat : a ≤ t) (ht : t ≤ D.len) (hae : epoch (hits D k s b) k a = e)
    (hte : epoch (hits D k s b) k t = e) : marks D k s b t ⊆ crop D k s b e a := by
  induction t, hat using Nat.le_induction with
  | base => exact subset_union_left
  | succ u hau ih =>
    have hu : u < D.len := by omega
    have hue : epoch (hits D k s b) k u = e := le_antisymm
      ((epoch_mono _ k (Nat.le_succ u)).trans hte.le) (hae.ge.trans (epoch_mono _ k hau))
    intro x hx
    rcases prev_or_hit hk hu (mem_filter.mp hx).2 with hprev | ⟨hhit, hblock⟩
    · exact ih hu.le hue (mem_filter.mpr ⟨mem_univ _, hprev⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨hhit, hue⟩, hblock⟩)

/-- Start the crop at the first of the steps to be covered. At a safe step
assigned to `b`, its old marks are in `b`; at an unsafe step its entire block
is included as a hit, even for a mark on the far side of the boundary. -/
private theorem epoch_cover (D : Tape X) {k s b e : ℕ} (hk : 4 ≤ k) (G : Finset ℕ)
    (hne : G.Nonempty) (hG : ∀ t ∈ G, t < D.len ∧ lowBand D k s t = b ∧
      epoch (hits D k s b) k t = e) :
    ∃ U : Finset X, U.card ≤ 5*k ∧ ∀ t ∈ G, D.block t ⊆ U := by
  let a := G.min' hne
  obtain ⟨ha, _, hae⟩ := hG a (G.min'_mem hne)
  refine ⟨crop D k s b e a, crop_card_le D s b e a (by omega) ha.le, ?_⟩
  intro t ht
  obtain ⟨hlen, hlow, he⟩ := hG t ht
  by_cases safe : lowBand D k s t = highBand D k s t
  · have hm := marks_subset_crop D hk (G.min'_le t ht) hlen.le hae he
    intro x hx
    apply hm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (window_bands (s := s) hk (D.before t hlen x hx)).elim
      (fun h => h.trans hlow) (fun h => h.trans (safe.symm.trans hlow))
  · have hh : t ∈ hits D k s b := mem_hits.mpr ⟨hlen, safe, Or.inl hlow⟩
    exact fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨hh, he⟩, hx⟩)

private def bandEvents (D : Tape X) (A : Finset ℕ) (k s b : ℕ) :=
  A.filter fun t => lowBand D k s t = b

private theorem band_count (D : Tape X) (A : Finset ℕ) (hA : A ⊆ D.rich) {k s F : ℕ} (hk : 4 ≤ k)
    (hlocal : ∀ U : Finset X, U.card ≤ 5*k → (A.filter (fun i => D.block i ⊆ U)).card ≤ F)
    (b : ℕ) : (bandEvents D A k s b).card ≤ ((hits D k s b).card / k + 1) * F := by
  let H := hits D k s b
  let I := range (H.card / k + 1)
  suffices (bandEvents D A k s b).card ≤ F * I.card by
    simpa only [I, H, card_range, Nat.mul_comm F] using this
  refine card_le_mul_card_image_of_maps_to (f := epoch H k) ?_ F ?_
  · intro t _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le H (· < t))))
  · intro e _
    let G := (bandEvents D A k s b).filter fun t => epoch H k t = e
    change G.card ≤ F
    by_cases hG : G.Nonempty
    · have props {t : ℕ} (ht : t ∈ G) : t ∈ A ∧ lowBand D k s t = b ∧ epoch H k t = e := by
        obtain ⟨htb, he⟩ := mem_filter.mp ht
        obtain ⟨hr, hb⟩ := mem_filter.mp htb
        exact ⟨hr, hb, he⟩
      obtain ⟨U, hsize, hblock⟩ := epoch_cover D hk G hG (fun _ ht =>
        ⟨mem_range.mp (mem_filter.mp (hA (props ht).1)).1, (props ht).2⟩)
      refine (card_le_card (t := A.filter (fun j => D.block j ⊆ U)) ?_).trans (hlocal U hsize)
      exact fun t ht => mem_filter.mpr ⟨(props ht).1, hblock t ht⟩
    · simp [not_nonempty_iff_eq_empty.mp hG]

/-- Each boundary step contributes at most once through each endpoint band.
No assumption on the left ranks of empty blocks is required. -/
private theorem sum_hits (D : Tape X) (k s : ℕ) (B : Finset ℕ) :
    ∑ b ∈ B, (hits D k s b).card ≤ 2*(D.boundarySteps k s).card := by
  let T := D.boundarySteps k s
  have fibers (f : ℕ → ℕ) : (∑ b ∈ B, (T.filter (fun t => f t = b)).card) ≤ T.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le ..
  calc
    _ ≤ ∑ b ∈ B, ((T.filter (fun t => lowBand D k s t = b)).card +
        (T.filter (fun t => highBand D k s t = b)).card) := by
      apply sum_le_sum
      intro b _
      rw [hits, filter_or]
      exact card_union_le ..
    _ ≤ T.card + T.card := by rw [sum_add_distrib]; exact Nat.add_le_add (fibers _) (fibers _)
    _ = _ := (two_mul T.card).symm

/-- Count only `A` in the band/epoch fibers. The boundary-hit budget is still
that of the entire tape, including all unselected steps. -/
private theorem crop_count (D : Tape X) (A : Finset ℕ) (hA : A ⊆ D.rich)
    (k s : ℕ) (hk : 4 ≤ k) (hkn : k ≤ Fintype.card X)
    (hs : s < k) (hphase : k*(D.boundarySteps k s).card ≤ 3*D.len) (F : ℕ)
    (hlocal : ∀ U : Finset X, U.card ≤ 5*k → (A.filter (fun i => D.block i ⊆ U)).card ≤ F) :
    k^2 * A.card ≤ 9 * (Fintype.card X)^2 * F := by
  let n := Fintype.card X
  let B := range ((n+s)/k + 1)
  let N (b : ℕ) := (hits D k s b).card / k + 1
  let E := ∑ b ∈ B, N b
  have maps : Set.MapsTo (lowBand D k s) A B := by
    intro t ht
    obtain ⟨ht', hfour⟩ := mem_filter.mp (hA ht)
    have hlen := mem_range.mp ht'
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (D.block t).card by omega)
    have hl := (D.before t hlen x hx).1.trans (D.rank_lt t hlen.le x).le
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add_right hl s)))
  have hrich : A.card ≤ E * F := calc
    _ = ∑ b ∈ B, (bandEvents D A k s b).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ b ∈ B, N b * F := sum_le_sum fun b _ => band_count D A hA hk hlocal b
    _ = E * F := (sum_mul ..).symm
  have hbase : B.card*k ≤ 3*n := by
    simp only [B, card_range, Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (n+s) k
    omega
  have hE : k*E ≤ 2*(D.boundarySteps k s).card + B.card*k := calc
    _ = ∑ b ∈ B, k * N b := mul_sum ..
    _ ≤ ∑ b ∈ B, ((hits D k s b).card + k) := by
      apply sum_le_sum
      intro b _
      simp only [N, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ k) k
    _ = (∑ b ∈ B, (hits D k s b).card) + B.card*k := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right (sum_hits D k s B) _
  have hscaled : k^2 * E ≤ 9*n^2 := calc
    _ = k * (k*E) := by ring
    _ ≤ k * (2*(D.boundarySteps k s).card + B.card*k) := Nat.mul_le_mul_left k hE
    _ = 2*(k*(D.boundarySteps k s).card) + (B.card*k)*k := by ring
    _ ≤ 2*(3*n^2) + (3*n)*n := Nat.add_le_add
      (Nat.mul_le_mul_left 2 (hphase.trans (Nat.mul_le_mul_left 3 D.len_le)))
      (Nat.mul_le_mul hbase hkn)
    _ = 9*n^2 := by ring
  calc
    k^2 * A.card ≤ k^2 * (E*F) := Nat.mul_le_mul_left _ hrich
    _ = (k^2 * E)*F := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right F hscaled

/-- Some set of at most `5*k` marks carries a dense share of the *selected*
rich steps, with each carried block included in full. -/
theorem exists_crop (D : Tape X) (A : Finset ℕ) (hA : A ⊆ D.rich) {k : ℕ}
    (hk : 4 ≤ k) (hkn : k ≤ Fintype.card X) :
    ∃ U : Finset X, U.card ≤ 5*k ∧
      k^2 * A.card ≤ 9 * (Fintype.card X)^2 * (A.filter (fun i => D.block i ⊆ U)).card := by
  let candidates := (univ : Finset (Finset X)).filter fun U => U.card ≤ 5*k
  have nonempty : candidates.Nonempty := ⟨∅, by simp [candidates]⟩
  obtain ⟨U, hU, best⟩ := candidates.exists_max_image
    (fun U => (A.filter (fun i => D.block i ⊆ U)).card) nonempty
  obtain ⟨s, hs, hphase⟩ := phase_exists D k hk
  exact ⟨U, (mem_filter.mp hU).2, crop_count D A hA k s hk hkn hs hphase _
    (fun V hV => best V (mem_filter.mpr ⟨mem_univ _, hV⟩))⟩

end
end E101.Sweep
