import Submission.E773.ScaleLocal

/-!
# Synchronized labels at a fixed shift and at every physical scale

`ScaleLocal.exists_pivot` works in `[-32 R,32 R]`. Its bins of length `L` number at
most `65 R / L`; deleting the minimum from a rich bin costs at most a factor two.
`scaleLocal_at` differences the three points against that pivot using the **same**
difference of phases. Here we package those genuine positive shifts for the seed and
multiscale steps. The physical scale `L'` need not be divisible by `height l`.
-/

namespace E773

open scoped Pointwise BigOperators

namespace LocalK

/-- Restrict the frame set, provided the new cardinal budget is sufficient. -/
theorem frames_of_subset {l K J : ℕ} {A F : Finset Ang} (hA : framesOK l K A)
    (hF : F ⊆ A) (hKJ : K ≤ J) (hcard : height l ≤ J * F.card) : framesOK l J F := by
  refine ⟨hcard, ?_⟩
  intro a ha
  obtain ⟨he, hed, hd, hu, hv, hc⟩ := hA.2 a (hF ha)
  have hu0 : 0 ≤ U a := by
    rw [U, sq_sub_sq]
    exact mul_nonneg (by omega) (by omega)
  have hd0 : 0 < a.1 := he.trans hed
  have hv0 : 0 ≤ V a := by unfold V; positivity
  have hKJ' : (K : ℤ) ≤ J := by exact_mod_cast hKJ
  exact ⟨he, hed, hd, hu.trans (mul_le_mul_of_nonneg_right hKJ' hu0),
    hv.trans (mul_le_mul_of_nonneg_right hKJ' hv0), hc⟩

/-- Numerical absorption, including the one unit needed by floor-division rounding. -/
theorem roundCost_le_pow {K : ℕ} (hK : 2 ≤ K) : 130 * K + 1 ≤ K ^ 9 := calc
  130 * K + 1 ≤ 131 * K := by omega
  _ ≤ K ^ 8 * K := Nat.mul_le_mul_right K
    ((show 131 ≤ (2 : ℕ) ^ 8 by decide).trans (Nat.pow_le_pow_left hK 8))
  _ = K ^ 9 := (pow_succ K 8).symm

/-- `A` is unchanged at every scale. `B,C` bound respectively the loss in the
per-angle count and in the count of *distinct pairs*. All counts are division-free. -/
structure Window (l P L' B C : ℕ) (A : Finset Ang) (X Y Z : Finset Plane)
    (R : Finset (Ang × ℤ)) : Prop where
  board : R ⊆ A ×ˢ pos (L' / height l)
  angles : R.image Prod.fst = A
  hits : ∀ z ∈ R, hitErr (2 / (P : ℝ)) z.1 z.2 (X - X) (Y - Y) (Z - Z)
  rich : ∀ a ∈ A, L' ≤ B * height l * (R.filter fun z => z.1 = a).card
  cap : ∀ a, (R.filter fun z => z.1 = a).card ≤ L' / height l
  mass : L' ≤ C * R.card

/-- Enlarge either loss without changing the label relation. -/
theorem Window.mono {l P L' B C B' C' : ℕ} {A : Finset Ang} {X Y Z : Finset Plane}
    {R : Finset (Ang × ℤ)} (h : Window l P L' B C A X Y Z R) (hb : B ≤ B') (hc : C ≤ C') :
    Window l P L' B' C' A X Y Z R :=
  ⟨h.board, h.angles, h.hits, fun a ha => (h.rich a ha).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)),
    h.cap, h.mass.trans (Nat.mul_le_mul_right _ hc)⟩

private theorem round_le {d B c : ℕ} (hp : 0 < d) (hc : d ≤ B * c) :
    d + 1 ≤ (B + 1) * c := by
  have := Nat.pos_of_mul_pos_left (hp.trans_le hc)
  rw [add_mul, one_mul]
  omega

/-- Count a relation by its first-coordinate fibers in a possibly nonintegral
number of height units: `floor(L'/H)+1 ≤ (B+1)*fiber.card` on each frame. -/
theorem mass_of_fibers {α β : Type*} [DecidableEq α] {H L' J B : ℕ}
    {A : Finset α} {R : Finset (α × β)} (hmap : Set.MapsTo Prod.fst (R : Set (α × β)) (A : Set α))
    (hA : H ≤ J * A.card) (hp : 0 < L' / H)
    (hcnt : ∀ a ∈ A, L' / H ≤ B * (R.filter fun z => z.1 = a).card) :
    L' ≤ J * (B + 1) * R.card := by
  have hsum : A.card * (L' / H + 1) ≤ (B + 1) * R.card := calc
    A.card * (L' / H + 1) = ∑ _a ∈ A, (L' / H + 1) := by simp
    _ ≤ ∑ a ∈ A, (B + 1) * (R.filter fun z => z.1 = a).card := by
      apply Finset.sum_le_sum
      intro a ha
      exact round_le hp (hcnt a ha)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise hmap]
  calc
    L' ≤ H * (L' / H + 1) := (Nat.lt_mul_div_succ L' (Nat.div_pos_iff.mp hp).1).le
    _ ≤ (J * A.card) * (L' / H + 1) := Nat.mul_le_mul_right _ hA
    _ = J * (A.card * (L' / H + 1)) := Nat.mul_assoc ..
    _ ≤ J * ((B + 1) * R.card) := Nat.mul_le_mul_left _ hsum
    _ = _ := (Nat.mul_assoc ..).symm

open Classical in
/-- At a fixed angle, the cardinality of the original filtered integer time set
is exactly the cardinality of its fiber in the paired label relation. -/
theorem fiber_card {A : Finset Ang} {a : Ang} (ha : a ∈ A) (L : ℕ) (ε : ℝ)
    (X Y Z : Finset Plane) :
    ((ScaleLocal.labels A L ε X Y Z).filter fun z => z.1 = a).card =
      ((pos L).filter fun k => hitErr ε a k X Y Z).card := by
  apply Finset.card_nbij' Prod.snd (Prod.mk a)
  · rintro ⟨b, k⟩ hz
    obtain ⟨hb, rfl⟩ := Finset.mem_filter.mp hz
    obtain ⟨hbk, hhit⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hbk).2, hhit⟩
  · intro k hk
    obtain ⟨hkL, hh⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hkL⟩, hh⟩, rfl⟩
  · rintro ⟨b, k⟩ hz
    exact Prod.ext (Finset.mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl

open Classical in
/-- The exact linear-cost window on *any given* `framesOK` set with the original
per-angle counts. The angle budget `J` may differ from the timing budget `K`.
The final relation is the full filtered product, not just a multiset of witnesses. -/
theorem physical_of_counts {l J K P L' : ℕ} {A : Finset Ang} {X Y Z : Finset Plane}
    (hA : framesOK l J A)
    (hcnt : ∀ a ∈ A, bigN l ≤ K * height l * ((kBox l).filter fun k => hit P a k X Y Z).card)
    (hK : 0 < K) (hlo : 130 * K ≤ L' / height l) (hhi : L' ≤ bigN l) :
    Window l P L' (130 * K + 1) (J * (130 * K + 1)) A X Y Z
      (ScaleLocal.labels A (L' / height l) (2 / (P : ℝ)) (X - X) (Y - Y) (Z - Z)) := by
  let L := L' / height l
  let R := ScaleLocal.labels A L (2 / (P : ℝ)) (X - X) (Y - Y) (Z - Z)
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hlo
  have hs : R ⊆ A ×ˢ pos L := Finset.filter_subset _ _
  have hm : Set.MapsTo Prod.fst (R : Set (Ang × ℤ)) (A : Set Ang) := fun _ hz => (Finset.mem_product.mp (hs hz)).1
  have hc (a : Ang) (ha : a ∈ A) : L ≤ 130 * K * (R.filter fun z => z.1 = a).card := by
    rw [fiber_card ha L]
    exact scaleLocal_at (hcnt a ha) hK hlo (Nat.div_le_div_right hhi)
  refine ⟨hs, Finset.Subset.antisymm ?_ ?_, fun _ hz => (Finset.mem_filter.mp hz).2,
    ?_, ?_, mass_of_fibers hm hA.1 hp hc⟩
  · exact Finset.image_subset_iff.mpr fun z hz => hm hz
  · intro a ha
    have hn := Nat.pos_of_mul_pos_left (hp.trans_le (hc a ha))
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hn
    exact Finset.mem_image.mpr ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
  · intro a ha
    calc
      L' ≤ height l * (L + 1) := (Nat.lt_mul_div_succ L' (Nat.div_pos_iff.mp hp).1).le
      _ ≤ height l * ((130 * K + 1) * (R.filter fun z => z.1 = a).card) :=
        Nat.mul_le_mul_left _ (round_le hp (hc a ha))
      _ = _ := by ac_rfl
  · intro a
    calc
      (R.filter fun z => z.1 = a).card ≤ (pos L).card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro z hz
          exact (Finset.mem_product.mp (hs (Finset.mem_filter.mp hz).1)).2
        · intro x hx y hy heq
          exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) heq
      _ = _ := show (pos L).card = L from by simp [pos, Int.card_Icc]

/-- The integer shifts at one angle. Projection on the second coordinate does not
identify any two members of the fiber. -/
def times (R : Finset (Ang × ℤ)) (a : Ang) : Finset ℤ :=
  (R.filter fun z => z.1 = a).image Prod.snd

@[simp] theorem mem_times {R : Finset (Ang × ℤ)} {a : Ang} {k : ℤ} :
    k ∈ times R a ↔ (a,k) ∈ R := by
  constructor
  · intro hk
    obtain ⟨⟨b,j⟩, hz, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hj, hba⟩ := Finset.mem_filter.mp hz
    exact (congrArg (fun i => (i,j) ∈ R) hba) ▸ hj
  · intro hz
    exact Finset.mem_image.mpr ⟨(a,k), Finset.mem_filter.mpr ⟨hz,rfl⟩,rfl⟩

@[simp] theorem card_times (R : Finset (Ang × ℤ)) (a : Ang) :
    (times R a).card = (R.filter fun z => z.1 = a).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy heq
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) heq

/-- Per-angle ABI in terms of a finite set of distinct integer shifts. The
unrounded inequality is useful with `L' = n * Lold` in a coarse-time step. -/
theorem Window.time_bounds {l P L' B C : ℕ} {A : Finset Ang} {X Y Z : Finset Plane}
    {R : Finset (Ang × ℤ)} (h : Window l P L' B C A X Y Z R) {a : Ang} (ha : a ∈ A) :
    times R a ⊆ pos (L' / height l) ∧
    L' / height l ≤ B * (times R a).card ∧ L' ≤ B * height l * (times R a).card ∧
    ∀ k ∈ times R a, hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z) := by
  have hr : L' ≤ B * height l * (times R a).card := by simpa using h.rich a ha
  exact ⟨fun _ hk => (Finset.mem_product.mp (h.board (mem_times.mp hk))).2,
    Nat.div_le_of_le_mul (hr.trans_eq (by ac_rfl)), hr, fun _ hk => h.hits _ (mem_times.mp hk)⟩

end LocalK

open Classical in
/-- Literal `[1,2L]` formulation. In fact `syncData.scaleLocal_uniform` already
works in the smaller `[1,L]` and with the original frame budget. -/
theorem syncData.localK {l K P L : ℕ} {X Y Z : Finset Plane} (h : syncData l K P X Y Z)
    (hK : 2 ≤ K) (hlo : K ^ 9 ≤ L) (hhi : L ≤ bigN l / height l) :
    ∃ A : Finset Ang, framesOK l (K ^ 9) A ∧ ∀ a ∈ A,
      L ≤ K ^ 9 * ((pos (2 * L)).filter fun k =>
        hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z)).card := by
  obtain ⟨A, hA, hc⟩ := h.scaleLocal_uniform hK
  have hcost := Nat.le_self_pow (by decide : 9 ≠ 0) K
  refine ⟨A, LocalK.frames_of_subset hA (by rfl) hcost
    (hA.1.trans (Nat.mul_le_mul_right _ hcost)), ?_⟩
  intro a ha
  apply (hc a ha L hlo hhi).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro k hk
  obtain ⟨hkI, hh⟩ := Finset.mem_filter.mp hk
  obtain ⟨hkp, hkL⟩ := Finset.mem_Icc.mp hkI
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkp, by omega⟩, hh⟩

/-- A single positive small shift, with the full frame predicate on its graph. -/
theorem syncData.fixedLocalK {l K P : ℕ} {X Y Z : Finset Plane} (h : syncData l K P X Y Z)
    (hK : 2 ≤ K) (hroom : K ^ 9 ≤ bigN l / height l) :
    ∃ k ∈ pos (K ^ 9), ∃ F : Finset Ang, framesOK l (K ^ 10) F ∧
      ∀ a ∈ F, hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z) := by
  obtain ⟨_, hA, k, hk, F, hF, hcard, hhit⟩ := h.shortEdge hK hroom
  exact ⟨k, hk, F, LocalK.frames_of_subset hA hF (Nat.le_self_pow (by decide) _) hcard, hhit⟩

/-- One original frame set, independent of the physical scale. There are at least
`L'/K^10` distinct successful labels and each frame contributes between
`L'/(K^9 * height l)` and `floor(L'/height l)` distinct positive shifts. -/
theorem syncData.localK_multiscale {l K P : ℕ} {X Y Z : Finset Plane}
    (h : syncData l K P X Y Z) (hK : 2 ≤ K) :
    ∃ A : Finset Ang, framesOK l K A ∧ ∀ L' : ℕ, K ^ 9 ≤ L' / height l → L' ≤ bigN l →
      ∃ R : Finset (Ang × ℤ), LocalK.Window l P L' (K ^ 9) (K ^ 10) A X Y Z R := by
  obtain ⟨A, hA, hcnt⟩ := h
  have hc := LocalK.roundCost_le_pow hK
  refine ⟨A, hA, ?_⟩
  intro L' hlo hhi
  have hw := LocalK.physical_of_counts hA hcnt (by omega) (by omega : 130 * K ≤ L' / height l) hhi
  exact ⟨_, hw.mono hc ((Nat.mul_le_mul_left K hc).trans_eq (pow_succ' K 9).symm)⟩

/-- If the zoom should use the *very same* graph as the small-shift seed,
keep that graph at every subsequent scale. Only the total-mass exponent changes. -/
theorem syncData.fixedLocalK_multiscale {l K P : ℕ} {X Y Z : Finset Plane}
    (h : syncData l K P X Y Z) (hK : 2 ≤ K) (hroom : K ^ 9 ≤ bigN l / height l) :
    ∃ k ∈ pos (K ^ 9), ∃ F : Finset Ang, framesOK l (K ^ 10) F ∧
      (∀ a ∈ F, hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z)) ∧
      ∀ L' : ℕ, K ^ 9 ≤ L' / height l → L' ≤ bigN l →
        ∃ R : Finset (Ang × ℤ), LocalK.Window l P L' (K ^ 9) (K ^ 19) F X Y Z R := by
  classical
  obtain ⟨A, hA, hcnt⟩ := h
  have hc := LocalK.roundCost_le_pow hK
  have hlin : 130 * K ≤ K ^ 9 := by omega
  obtain ⟨k, hk, F, hF, hcard, hhit⟩ := ScaleLocal.dense_edge
    (fun a j => hitErr (2 / (P : ℝ)) a j (X - X) (Y - Y) (Z - Z)) hA
    (Nat.pow_pos (by omega : 0 < K) : 0 < K ^ 9)
    (fun a ha => (scaleLocal_at (hcnt a ha) (by omega) hlin hroom).trans
      (Nat.mul_le_mul_right _ hlin))
  have hframe := LocalK.frames_of_subset hA hF (Nat.le_self_pow (by decide) _) hcard
  refine ⟨k, hk, F, hframe, hhit, ?_⟩
  intro L' hlo hhi
  have hw := LocalK.physical_of_counts hframe (fun a ha => hcnt a (hF ha))
    (by omega) (hlin.trans hlo) hhi
  exact ⟨_, hw.mono hc ((Nat.mul_le_mul_left (K ^ 10) hc).trans_eq (pow_add K 10 9).symm)⟩

namespace LocalK

private theorem card_pos_interval (n : ℕ) : (pos n).card = n := by simp [pos, Int.card_Icc]

/-- At least half of a finite set of positive integers are at least half its
cardinality. In particular a rich fiber cannot consist only of very short shifts. -/
theorem half_long (S : Finset ℤ) (hp : ∀ k ∈ S, 0 < k) :
    S.card ≤ 2 * (S.filter fun k => S.card ≤ 2 * k.natAbs).card := by
  let p (k : ℤ) := S.card ≤ 2 * k.natAbs
  have hs : (S.filter fun k => ¬ p k) ⊆ pos (S.card / 2) := by
    intro k hk
    obtain ⟨hkS, hk⟩ := Finset.mem_filter.mp hk
    have hkpos := hp k hkS
    have hhalf : k.natAbs ≤ S.card / 2 := by dsimp [p] at hk; omega
    exact Finset.mem_Icc.mpr ⟨hkpos, (Int.eq_natAbs_of_nonneg hkpos.le).le.trans (by exact_mod_cast hhalf)⟩
  have hsmall := (Finset.card_le_card hs).trans_eq (card_pos_interval _)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) p
  change S.card ≤ 2 * (S.filter p).card
  omega

/-- Transpose per-row density and find a popular column (no floors in the
cardinality estimate). -/
private theorem popular_column {α β : Type*} {A : Finset α} {I : Finset β} {B : ℕ}
    (r : α → β → Prop) [∀ a k, Decidable (r a k)] (hp : I.Nonempty)
    (hrows : ∀ a ∈ A, I.card ≤ B * (I.filter (r a)).card) :
    ∃ k ∈ I, A.card ≤ B * (A.filter fun a => r a k).card := by
  have heq : (∑ a ∈ A, (I.filter (r a)).card) = ∑ k ∈ I, (A.filter fun a => r a k).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  apply Finset.exists_le_of_sum_le hp
  calc
    ∑ _k ∈ I, A.card = ∑ _a ∈ A, I.card := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ A, B * (I.filter (r a)).card := Finset.sum_le_sum hrows
    _ = ∑ k ∈ I, B * (A.filter fun a => r a k).card := by simp only [← Finset.mul_sum, heq]

/-- A single common shift of order `L'/H` up to the per-angle cost. Keep only
shifts at least half the fiber cardinality before transposing to a popular column. -/
theorem Window.common_large {l P L' B C J : ℕ} {A : Finset Ang} {X Y Z : Finset Plane}
    {R : Finset (Ang × ℤ)} (h : Window l P L' B C A X Y Z R) (hA : framesOK l J A)
    (hp : 0 < L' / height l) :
    ∃ k ∈ pos (L' / height l), L' ≤ (2 * B) * height l * k.natAbs ∧
      ∃ F ⊆ A, framesOK l (J * (2 * B)) F ∧ ∀ a ∈ F, (a,k) ∈ R := by
  classical
  let L := L' / height l
  let I := pos L
  let r (a : Ang) (k : ℤ) := (a,k) ∈ R ∧ L' ≤ (2 * B) * height l * k.natAbs
  have hI : I.card = L := card_pos_interval _
  have rows (a : Ang) (ha : a ∈ A) : I.card ≤ (2 * B) * (I.filter (r a)).card := by
    obtain ⟨hs, hc, hd, _⟩ := h.time_bounds ha
    let S := times R a
    let T := S.filter fun k => S.card ≤ 2 * k.natAbs
    have hh : S.card ≤ 2 * T.card := half_long S fun _ hk => (Finset.mem_Icc.mp (hs hk)).1
    have hT : T ⊆ I.filter (r a) := by
      intro k hk
      obtain ⟨hkS, hlarge⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hs hkS, mem_times.mp hkS, ?_⟩
      exact hd.trans ((Nat.mul_le_mul_left (B * height l) hlarge).trans_eq (by ring))
    calc
      I.card = L := hI
      _ ≤ B * S.card := hc
      _ ≤ B * (2 * (I.filter (r a)).card) := Nat.mul_le_mul_left B
        (hh.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hT)))
      _ = _ := by ring
  obtain ⟨k, hk, hsize⟩ := popular_column r (Finset.card_pos.mp (hI.symm ▸ hp)) rows
  let F := A.filter fun a => r a k
  have hAp := Nat.pos_of_mul_pos_left ((Nat.div_pos_iff.mp hp).1.trans_le hA.1)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hAp.trans_le hsize))
  refine ⟨k, hk, (Finset.mem_filter.mp ha₀).2.2, F, Finset.filter_subset _ _, ?_,
    fun _ ha => (Finset.mem_filter.mp ha).2.1⟩
  apply frames_of_subset hA (Finset.filter_subset _ _)
    (Nat.le_mul_of_pos_right J (Nat.pos_of_mul_pos_right (hAp.trans_le hsize)))
  exact hA.1.trans ((Nat.mul_le_mul_left J hsize).trans_eq (Nat.mul_assoc ..).symm)

end LocalK

/-- Common-shift version at *every* physical scale. Unlike the small seed alone,
this also puts a lower bound on the common positive shift, useful for a ray zoom. -/
theorem syncData.popularLocalK_multiscale {l K P : ℕ} {X Y Z : Finset Plane}
    (h : syncData l K P X Y Z) (hK : 2 ≤ K) :
    ∃ A : Finset Ang, framesOK l K A ∧ ∀ L' : ℕ, K ^ 9 ≤ L' / height l → L' ≤ bigN l →
      ∃ k ∈ pos (L' / height l), L' ≤ K ^ 10 * height l * k.natAbs ∧
        ∃ F ⊆ A, framesOK l (K ^ 11) F ∧
          ∀ a ∈ F, hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z) := by
  obtain ⟨A, hA, hall⟩ := h.localK_multiscale hK
  refine ⟨A, hA, ?_⟩
  intro L' hlo hhi
  obtain ⟨_, hw⟩ := hall L' hlo hhi
  obtain ⟨k, hk, hb, F, hFA, hF, hhit⟩ := hw.common_large hA
    ((Nat.pow_pos (by omega : 0 < K)).trans_le hlo)
  have hc : 2 * K ^ 9 ≤ K ^ 10 := (Nat.mul_le_mul_right _ hK).trans_eq (pow_succ' K 9).symm
  have hf := (Nat.mul_le_mul_left K hc).trans_eq (pow_succ' K 10).symm
  exact ⟨k, hk, hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)), F, hFA,
    LocalK.frames_of_subset hF (by rfl) hf (hF.1.trans (Nat.mul_le_mul_right _ hf)),
    fun a ha => hw.hits (a,k) (hhit a ha)⟩

end E773
