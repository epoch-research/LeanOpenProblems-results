import Submission.StarDefs
import Submission.StarWire.RectBasic

/-!
# The eligible links of a finite rectangle

`lowLinks R A B s r u v` consists of the middle edges `(x,y)` of the eligible
paths `u-x-y-v`. Its entries have type `↥B × ↥A`, so that it can be used directly
as an `Erdos713.StarAtom.Links` without choosing enumerations of either shore.
The rank of `(u,y)` is truncated at `s`, and the rank of `(x,v)` at `r`:
the **left** fiber fixes `x` and is bounded by `r`, not `s`.

The support and load bounds below apply also to *any* subsequent pointwise
sublink. No finiteness or decidability is required of the ambient types.
-/

namespace Erdos713.WireRect

open Finset Function StarAtom
open scoped Classical

variable {X Y : Type*}

/-- Middle edges of strict low-rank, nonbacktracking three-edge arms, with both
centers fixed. The two inner vertices are listed in the order of traversal. -/
noncomputable def lowLinks (R : X → Y → Prop) (A : Finset X) (B : Finset Y) (s r : ℝ) :
    Links (↥A) (↥B) := fun u v => univ.filter fun e =>
  IsArm R u e.1 e.2 v ∧ (cd R B u e.2 : ℝ) < s ∧ (cd (tr R) A e.1 v : ℝ) < r

@[simp] theorem mem_lowLinks {R : X → Y → Prop} {A : Finset X} {B : Finset Y} {s r : ℝ}
    {u y : A} {v x : B} :
    (x,y) ∈ lowLinks R A B s r u v ↔
      IsArm R u x y v ∧ (cd R B u y : ℝ) < s ∧ (cd (tr R) A x v : ℝ) < r := by
  simp [lowLinks]

/-- Exact number of low arms, not just a lower bound up to a constant. -/
theorem sum_card_lowLinks (R : X → Y → Prop) (A : Finset X) (B : Finset Y) (s r : ℝ) :
    (∑ u : A, ∑ v : B, #(lowLinks R A B s r u v)) = lowArms R A B s r := by
  simp only [lowLinks, lowArms, countArms, card_filter, Fintype.sum_prod_type]
  rw [← sum_coe_sort A]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_coe_sort B]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_coe_sort B]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort A]

/-- Reversing the path swaps the shores, the center pair, the middle edge, and
the two rank thresholds. -/
theorem mem_lowLinks_swap {R : X → Y → Prop} {A : Finset X} {B : Finset Y} {s r : ℝ}
    {u y : A} {v x : B} :
    (y,x) ∈ lowLinks (tr R) B A r s v u ↔ (x,y) ∈ lowLinks R A B s r u v := by
  have hA : cd (tr R) A (v : Y) x = cd (tr R) A x v := by simp only [cd, and_comm]
  have hB : cd R B (y : X) u = cd R B u y := by simp only [cd, and_comm]
  simp only [mem_lowLinks]
  rw [show tr (tr R) = R from rfl, hA, hB]
  constructor <;> rintro ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, a, b⟩ <;>
    exact ⟨⟨h₂.symm, h₁.symm, h₅, h₄, h₃⟩, b, a⟩

/-- Centers capable of supplying a fixed opposite leaf. Written on abstract
shores (before specializing to subtypes), this abbreviation is definitionally
`StarAtom.leafCenters` from `StarLoad`, including the decidability instances.
Thus the module needs only `StarDefs`, and the bound below can still be applied
directly to the load API. -/
noncomputable abbrev linkLeafCenters {U V : Type*} [Fintype V] (L : Links U V) (u y : U) : Finset V :=
  univ.filter fun v => ∃ x, (x,y) ∈ L u v

theorem mem_linkLeafCenters {U V : Type*} [Fintype V] {L : Links U V} {u y : U} {v : V} :
    v ∈ linkLeafCenters L u y ↔ ∃ x, (x,y) ∈ L u v := by simp [linkLeafCenters]

section Sublinks

variable {R : X → Y → Prop} {A : Finset X} {B : Finset Y} {s r : ℝ}
    {L : Links (↥A) (↥B)}

/-- A membership-level bridge for *any* chosen implementation of the transposed
pruned links (e.g. `map Prod.swap` versus `image Prod.swap`). -/
theorem rev_sublinks_of_mem (hL : L ≤ lowLinks R A B s r) {T : Links (↥B) (↥A)}
    (hT : ∀ v u y x, (y,x) ∈ T v u → (x,y) ∈ L u v) : T ≤ lowLinks (tr R) B A r s := by
  intro v u ⟨y,x⟩ h
  exact mem_lowLinks_swap.mpr (hL u v (hT v u y x h))

/-- Transposition preserves the sublink condition, so the same load API can
be used on the reverse family. -/
theorem swap_sublinks (hL : L ≤ lowLinks R A B s r) :
    (fun v u => (L u v).image Prod.swap) ≤ lowLinks (tr R) B A r s := by
  intro v u e he
  obtain ⟨⟨x,y⟩, hx, rfl⟩ := mem_image.mp he
  exact mem_lowLinks_swap.mpr (hL u v hx)

/-- Every retained flag gives the three host incidences and avoids both same-shore
diagonals. These are statements about the original host vertices. -/
theorem lowLinks_flag (hL : L ≤ lowLinks R A B s r) {u y : A} {v x : B}
    (he : (x,y) ∈ L u v) :
    R u x ∧ R y x ∧ R y v ∧ (u : X) ≠ y ∧ (x : Y) ≠ v := by
  obtain ⟨huy, hxv, hux, hyx, hyv⟩ := (mem_lowLinks.mp (hL u v he)).1
  exact ⟨hux, hyx, hyv, huy, hxv⟩

/-- Fixing the middle vertex `x` on `B` leaves only common neighbors of `x,v`
on `A`. -/
theorem card_leftFiber_le_cd (hL : L ≤ lowLinks R A B s r) (u : A) (v x : B) :
    #(leftFiber (L u v) x) ≤ cd (tr R) A x v := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro y hy
  have h := lowLinks_flag hL (mem_leftFiber.mp hy)
  exact mem_filter.mpr ⟨y.property, h.2.1, h.2.2.1⟩

/-- Fixing the middle vertex `y` on `A` leaves only common neighbors of `u,y`
on `B`. -/
theorem card_rightFiber_le_cd (hL : L ≤ lowLinks R A B s r) (u : A) (v : B) (y : A) :
    #(rightFiber (L u v) y) ≤ cd R B u y := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  have h := lowLinks_flag hL (mem_rightFiber.mp hx)
  exact mem_filter.mpr ⟨x.property, h.1, h.2.1⟩

/-- Nonempty left fibers satisfy the strict opposite-`B`-pair cutoff. -/
theorem card_leftFiber_lt_rank (hL : L ≤ lowLinks R A B s r) {u : A} {v x : B}
    (hne : (leftFiber (L u v) x).Nonempty) : (#(leftFiber (L u v) x) : ℝ) < r := by
  obtain ⟨y, hy⟩ := hne
  exact (Nat.cast_le.mpr (card_leftFiber_le_cd hL u v x)).trans_lt
    (mem_lowLinks.mp (hL u v (mem_leftFiber.mp hy))).2.2

/-- Nonempty right fibers satisfy the strict opposite-`A`-pair cutoff. -/
theorem card_rightFiber_lt_rank (hL : L ≤ lowLinks R A B s r) {u y : A} {v : B}
    (hne : (rightFiber (L u v) y).Nonempty) : (#(rightFiber (L u v) y) : ℝ) < s := by
  obtain ⟨x, hx⟩ := hne
  exact (Nat.cast_le.mpr (card_rightFiber_le_cd hL u v y)).trans_lt
    (mem_lowLinks.mp (hL u v (mem_rightFiber.mp hx))).2.1

/-- Uniform natural cap, including empty fibers and nonpositive `r`. -/
theorem card_leftFiber_le_floor (hL : L ≤ lowLinks R A B s r) (u : A) (v x : B) :
    #(leftFiber (L u v) x) ≤ ⌊r⌋₊ := by
  rcases (leftFiber (L u v) x).eq_empty_or_nonempty with h | h
  · simp [h]
  · exact Nat.le_floor (card_leftFiber_lt_rank hL h).le

/-- Uniform natural cap, including empty fibers and nonpositive `s`. -/
theorem card_rightFiber_le_floor (hL : L ≤ lowLinks R A B s r) (u : A) (v : B) (y : A) :
    #(rightFiber (L u v) y) ≤ ⌊s⌋₊ := by
  rcases (rightFiber (L u v) y).eq_empty_or_nonempty with h | h
  · simp [h]
  · exact Nat.le_floor (card_rightFiber_lt_rank hL h).le

/-- The real-valued weak bounds for all fibers for nonnegative cutoffs. -/
theorem fiber_caps (hL : L ≤ lowLinks R A B s r) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (∀ u v x, (#(leftFiber (L u v) x) : ℝ) ≤ r) ∧
    (∀ u v y, (#(rightFiber (L u v) y) : ℝ) ≤ s) := by
  exact ⟨fun u v x => (Nat.cast_le.mpr (card_leftFiber_le_floor hL u v x)).trans (Nat.floor_le hr),
    fun u v y => (Nat.cast_le.mpr (card_rightFiber_le_floor hL u v y)).trans (Nat.floor_le hs)⟩

/-- The members of the opposite-center support are neighbors of the fixed leaf.
The finset on the left is definitionally `StarAtom.leafCenters L u y` from `StarLoad`. -/
theorem leafCenters_subset_host (hL : L ≤ lowLinks R A B s r) (u y : A) :
    linkLeafCenters L u y ⊆
      (univ.filter fun v : B => R y v) := by
  intro v hv
  obtain ⟨x, he⟩ := mem_linkLeafCenters.mp hv
  exact mem_filter.mpr ⟨mem_univ _, (lowLinks_flag hL he).2.2.1⟩

/-- Leaf-center support in the reverse orientation, this time inside `A`. -/
theorem revLeafCenters_subset_host (hL : L ≤ lowLinks R A B s r) (v x : B) :
    (univ.filter fun u : A => ∃ y, (x,y) ∈ L u v) ⊆
      (univ.filter fun u : A => R u x) := by
  intro u hu
  obtain ⟨y, he⟩ := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_univ _, (lowLinks_flag hL he).1⟩

private theorem card_subtype_nbr (Q : X → Y → Prop) (C : Finset Y) (z : X) :
    #(univ.filter fun b : C => Q z b) = deg Q C z := by
  simp only [deg, nbr, card_filter]
  rw [← sum_coe_sort C]

/-- Exact-degree version: compose on the right with any supplied maximum degree. -/
theorem card_leafCenters_le_deg (hL : L ≤ lowLinks R A B s r) (u y : A) :
    #(linkLeafCenters L u y) ≤ deg R B y :=
  (card_le_card (leafCenters_subset_host hL u y)).trans_eq (card_subtype_nbr R B y)

/-- Reverse exact-degree bound: the fixed leaf `x` belongs to `B`. -/
theorem card_revLeafCenters_le_deg (hL : L ≤ lowLinks R A B s r) (v x : B) :
    #(univ.filter fun u : A => ∃ y, (x,y) ∈ L u v) ≤ deg (tr R) A x :=
  (card_le_card (revLeafCenters_subset_host hL v x)).trans_eq (card_subtype_nbr (tr R) A x)

end Sublinks

/-- Genuine injective ordered stars with center on `A` and leaves on `B`. -/
noncomputable def hostStars (R : X → Y → Prop) (A : Finset X) (B : Finset Y) (k : ℕ) :
    Finset (State (↥A) (↥B) k) :=
  univ.filter fun S => Injective S.2 ∧ ∀ i, R S.1 (S.2 i)

@[simp] theorem mem_hostStars {R : X → Y → Prop} {A : Finset X} {B : Finset Y}
    {k : ℕ} {S : State (↥A) (↥B) k} :
    S ∈ hostStars R A B k ↔ Injective S.2 ∧ ∀ i, R S.1 (S.2 i) := by simp [hostStars]

/-- Both endpoints of any atom in a sublink are genuine host stars, not arbitrary
states. This includes slot count zero without assuming nonempty shores. -/
theorem hostStars_of_rel {R : X → Y → Prop} {A : Finset X} {B : Finset Y}
    {s r : ℝ} {L : Links (↥A) (↥B)} (hL : L ≤ lowLinks R A B s r)
    {k : ℕ} {S : State (↥A) (↥B) k} {T : State (↥B) (↥A) k} (h : Rel L S T) :
    S ∈ hostStars R A B k ∧ T ∈ hostStars (tr R) B A k :=
  ⟨mem_hostStars.mpr ⟨h.1, fun i => (lowLinks_flag hL (h.2.2 i)).1⟩,
   mem_hostStars.mpr ⟨h.2.1, fun i => (lowLinks_flag hL (h.2.2 i)).2.2.1⟩⟩

/-- For every slot, the relation of states supplies the middle incidence and both
ordinary center/leaf inequalities on top of the two host stars. -/
theorem flags_of_rel {R : X → Y → Prop} {A : Finset X} {B : Finset Y}
    {s r : ℝ} {L : Links (↥A) (↥B)} (hL : L ≤ lowLinks R A B s r)
    {k : ℕ} {S : State (↥A) (↥B) k} {T : State (↥B) (↥A) k} (h : Rel L S T) (i : Fin k) :
    R S.1 (S.2 i) ∧ R (T.2 i) (S.2 i) ∧ R (T.2 i) T.1 ∧
      (S.1 : X) ≠ T.2 i ∧ (S.2 i : Y) ≠ T.1 := lowLinks_flag hL (h.2.2 i)

/-- A bound on the actual state space by a sum of local degree powers. -/
theorem card_hostStars_le_sum (R : X → Y → Prop) (A : Finset X) (B : Finset Y) (k : ℕ) :
    #(hostStars R A B k) ≤ ∑ u ∈ A, (deg R B u) ^ k := by
  let N (u : A) := univ.filter fun x : B => R u x
  let W (u : A) := Fintype.piFinset fun _ : Fin k => N u
  calc
    _ ≤ (univ.sigma W).card := by
      apply card_le_card_of_injOn (fun S : State (↥A) (↥B) k => (⟨S.1,S.2⟩ : Σ _ : A, Fin k → B))
      · intro S hS
        exact mem_sigma.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr
          (fun i => mem_filter.mpr ⟨mem_univ _, (mem_hostStars.mp hS).2 i⟩)⟩
      · intro S _ T _ h
        exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun p : Σ _ : A, Fin k → B => p.2) h)
    _ = ∑ u : A, (deg R B u) ^ k := by
      simp only [card_sigma, W, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
        N, card_subtype_nbr]
    _ = _ := sum_coe_sort A (fun u => (deg R B u) ^ k)

/-- `#A * d^k` bound on left host stars from a rectangle maximum degree cap.
Use `(tr R) B A` for the right stars, with its *own* maximum degree. -/
theorem card_hostStars_le (R : X → Y → Prop) (A : Finset X) (B : Finset Y) (k d : ℕ)
    (hd : ∀ u ∈ A, deg R B u ≤ d) : #(hostStars R A B k) ≤ #A * d ^ k := by
  refine (card_hostStars_le_sum R A B k).trans ?_
  calc
    _ ≤ ∑ _u ∈ A, d ^ k := sum_le_sum (fun u hu => Nat.pow_le_pow_left (hd u hu) k)
    _ = _ := by simp

/-- Real-valued degree cap, matching the analytic rectangle APIs without losing
a rounding factor. -/
theorem card_hostStars_le_real (R : X → Y → Prop) (A : Finset X) (B : Finset Y) (k : ℕ)
    {d : ℝ} (hd : ∀ u ∈ A, (deg R B u : ℝ) ≤ d) : (#(hostStars R A B k) : ℝ) ≤ #A * d ^ k := by
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_hostStars_le_sum R A B k)
  simp only [Nat.cast_sum, Nat.cast_pow] at hc
  refine hc.trans ?_
  simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := A) (g := fun _ => d ^ k)
    fun u hu => pow_le_pow_left₀ (Nat.cast_nonneg (deg R B u)) (hd u hu) k)

/-- Actual supports of the relation on the two shores are contained in their
respective host-star sets. These are the supports that may be used in place of
all functions of `k` leaves in a density argument. -/
theorem rel_supports_subset_hostStars {R : X → Y → Prop} {A : Finset X} {B : Finset Y}
    {s r : ℝ} {L : Links (↥A) (↥B)} (hL : L ≤ lowLinks R A B s r) (k : ℕ) :
    (univ.filter fun S : State (↥A) (↥B) k => ∃ T, Rel L S T) ⊆ hostStars R A B k ∧
    (univ.filter fun T : State (↥B) (↥A) k => ∃ S, Rel L S T) ⊆ hostStars (tr R) B A k := by
  constructor
  · intro S hS
    obtain ⟨T, h⟩ := (mem_filter.mp hS).2
    exact (hostStars_of_rel hL h).1
  · intro T hT
    obtain ⟨S, h⟩ := (mem_filter.mp hT).2
    exact (hostStars_of_rel hL h).2

/-- Real-valued bounds on the two endpoint supports simultaneously. -/
theorem rel_supports_card_le {R : X → Y → Prop} {A : Finset X} {B : Finset Y}
    {s r : ℝ} {L : Links (↥A) (↥B)} (hL : L ≤ lowLinks R A B s r) (k : ℕ)
    {dx dy : ℝ} (hA : ∀ u ∈ A, (deg R B u : ℝ) ≤ dx) (hB : ∀ v ∈ B, (deg (tr R) A v : ℝ) ≤ dy) :
    (#(univ.filter fun S : State (↥A) (↥B) k => ∃ T, Rel L S T) : ℝ) ≤ #A * dx ^ k ∧
    (#(univ.filter fun T : State (↥B) (↥A) k => ∃ S, Rel L S T) : ℝ) ≤ #B * dy ^ k := by
  obtain ⟨hl, hr⟩ := rel_supports_subset_hostStars hL k
  exact ⟨(Nat.cast_le.mpr (card_le_card hl)).trans (card_hostStars_le_real R A B k hA),
    (Nat.cast_le.mpr (card_le_card hr)).trans (card_hostStars_le_real (tr R) B A k hB)⟩

section Ordinary

variable {V : Type*} {A B : Finset V} {R : V → V → Prop} {s r : ℝ} {L : Links (↥A) (↥B)}

/-- The ordinary host labels occupied by a state on two shores of one host. -/
noncomputable def ordinaryLabels {k : ℕ} (S : State (↥A) (↥B) k) : Finset V :=
  insert (S.1 : V) (univ.image fun i => (S.2 i : V))

/-- Endpoint stars of a retained atom are disjoint even after forgetting the
shore tags and returning to the original host. -/
theorem ordinaryLabels_disjoint_of_rel (hAB : Disjoint A B) (hL : L ≤ lowLinks R A B s r)
    {k : ℕ} {S : State (↥A) (↥B) k} {T : State (↥B) (↥A) k} (h : Rel L S T) :
    Disjoint (ordinaryLabels S) (ordinaryLabels T) := by
  have sep (a : A) (b : B) : (a : V) ≠ b := disjoint_iff_ne.mp hAB a a.property b b.property
  apply disjoint_left.mpr
  intro z hzS hzT
  rcases mem_insert.mp hzS with hs | hs
  · rcases mem_insert.mp hzT with ht | ht
    · exact sep S.1 T.1 (hs.symm.trans ht)
    · obtain ⟨j, -, hj⟩ := mem_image.mp ht
      exact (flags_of_rel hL h j).2.2.2.1 (hs.symm.trans hj.symm)
  · obtain ⟨i, -, hi⟩ := mem_image.mp hs
    rcases mem_insert.mp hzT with ht | ht
    · exact (flags_of_rel hL h i).2.2.2.2 (hi.trans ht)
    · obtain ⟨j, -, hj⟩ := mem_image.mp ht
      exact sep (T.2 j) (S.2 i) (hj.trans hi.symm)

/-- For graph incidence, each eligible flag is literally a three-edge host path
with four distinct ordinary vertices in traversal order. -/
theorem lowLinks_graph_path (G : SimpleGraph V) (hAB : Disjoint A B)
    (hL : L ≤ lowLinks G.Adj A B s r) {u y : A} {v x : B} (he : (x,y) ∈ L u v) :
    G.Adj u x ∧ G.Adj x y ∧ G.Adj y v ∧ [(u : V), (x : V), (y : V), (v : V)].Nodup := by
  obtain ⟨hux, hyx, hyv, huy, hxv⟩ := lowLinks_flag hL he
  have sep (a : A) (b : B) : (a : V) ≠ b := disjoint_iff_ne.mp hAB a a.property b b.property
  refine ⟨hux, hyx.symm, hyv, ?_⟩
  simp [sep u x, sep u v, sep y v, (sep y x).symm, huy, hxv]

end Ordinary

end Erdos713.WireRect
