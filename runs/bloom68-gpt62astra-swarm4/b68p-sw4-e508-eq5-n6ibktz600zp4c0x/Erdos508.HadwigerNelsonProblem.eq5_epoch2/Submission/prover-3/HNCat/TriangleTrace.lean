import Submission.HNCat.Base

/-!
# The virtual spare on the rim of a triangle center

`TraceGeometry` isolates the four inputs from `HNCat.BasicGeom`. The two sets
`T.B false` and `T.B true` record **membership in a support list**, not the
actual color `M.col`. No choice of bit is made at an exceptional angle.

The ordering of the complementary pair `l,m` can be chosen once for the
triangle type, independently of the center and of its open regular set.
-/

namespace HNCat

open Set Filter
open scoped Real Topology

/-- The geometric inputs, specialized to a fixed model but not to a center.
With `HNCat.BasicGeom` imported, construct this by
`⟨exists_sixty_invariant_regular_angles M, two_parent_exclusion,
  regular_sixty_disjoint, link_unit_exclusion⟩`. -/
structure TraceGeometry (M : OpenModel) : Prop where
  exists_sixty_invariant_regular_angles (o : ℂ) {R : ℝ} (hR : R ≠ 0) :
    ∃ G : Set ℝ, IsOpen G ∧ Dense G ∧ (∀ t, t + π / 3 ∈ G ↔ t ∈ G) ∧ ∀ t ∈ G,
      (∀ᶠ s in 𝓝 t, allowed M (circleMap o R s) = allowed M (circleMap o R t)) ∧
      (allowed M (circleMap o R t)).ncard ≤ 2
  two_parent_exclusion {o : ℂ} {t s : ℝ}
      (ht : ∀ᶠ r in 𝓝 t, allowed M (circleMap o 1 r) = allowed M (circleMap o 1 t))
      (hs : ∀ᶠ r in 𝓝 s, allowed M (circleMap o 1 r) = allowed M (circleMap o 1 s))
      (hne : circleMap 0 1 t ≠ circleMap 0 1 s) (hnneg : circleMap 0 1 t ≠ -circleMap 0 1 s) :
    ∀ᶠ z in 𝓝 (o + circleMap 0 1 t + circleMap 0 1 s),
      Disjoint (allowed M z) (allowed M (circleMap o 1 t) ∪ allowed M (circleMap o 1 s))
  regular_sixty_disjoint {o : ℂ} {t : ℝ}
      (ht : ∀ᶠ r in 𝓝 t, allowed M (circleMap o 1 r) = allowed M (circleMap o 1 t)) :
    Disjoint (allowed M (circleMap o 1 t)) (allowed M (circleMap o 1 (t + π / 3)))
  link_unit_exclusion {i j : Digit} {p q : ℂ} (hL : Link M p i j) (hd : dist p q = 1) :
    ¬ allowed M q ⊆ {i, j}

/-- No extra geometry hypothesis is needed for nonemptiness: `M.col` is a witness. -/
theorem TraceGeometry.allowed_nonempty {M : OpenModel} (_ : TraceGeometry M) (z : ℂ) :
    (allowed M z).Nonempty := ⟨M.col z, M.in_support z⟩

/-- The same triangle type at two centers means these same three link edges. -/
abbrev TriangleAt (M : OpenModel) (o : ℂ) (i j k : Digit) : Prop :=
  Link M o i j ∧ Link M o j k ∧ Link M o k i

/-- An ordering of the two slots complementary to the given triangle. -/
structure TriangleSpares (i j k l m : Digit) : Prop where
  ne : l ≠ m
  compl_eq : ({i, j, k} : Set Digit)ᶜ = {l, m}

theorem exists_triangleSpares {i j k : Digit} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ∃ l m : Digit, TriangleSpares i j k l m := by
  classical
  let F : Finset Digit := {i, j, k}
  have hc : Fᶜ.card = 2 := by
    rw [Finset.card_compl]
    simp [F, hij, hki.symm, hjk, Digit]
  obtain ⟨l, m, hlm, he⟩ := Finset.card_eq_two.mp hc
  refine ⟨l, m, hlm, ?_⟩
  simpa only [F, Finset.coe_compl, Finset.coe_insert, Finset.coe_singleton] using
    congrArg (fun S : Finset Digit => (↑S : Set Digit)) he

/-- A list of size at most two cannot avoid both spares: if it did,
non-containment in each edge would put the third vertex of each edge in it. -/
theorem triangle_spare_of_ncard_le_two {M : OpenModel} (H : TraceGeometry M) {o z : ℂ}
    {i j k l m : Digit} (C : TriangleAt M o i j k) (P : TriangleSpares i j k l m)
    (hd : dist o z = 1) (hc : (allowed M z).ncard ≤ 2) : l ∈ allowed M z ∨ m ∈ allowed M z := by
  classical
  by_contra! hn
  have cover {d : Digit} (hd' : d ∈ allowed M z) : d = i ∨ d = j ∨ d = k := by
    by_contra h
    have hout : d ∈ ({i, j, k} : Set Digit)ᶜ := by simpa using h
    rw [P.compl_eq] at hout
    rcases (show d = l ∨ d = m from hout) with rfl | rfl
    · exact hn.1 hd'
    · exact hn.2 hd'
  have third {x y w : Digit} (h : ∀ d ∈ allowed M z, d = x ∨ d = y ∨ d = w)
      (hL : Link M o x y) : w ∈ allowed M z := by
    obtain ⟨d, hd', hout⟩ := not_subset.mp (H.link_unit_exclusion hL hd)
    have h' := h d hd'
    have hn' : ¬ (d = x ∨ d = y) := hout
    have he : d = w := by tauto
    exact he ▸ hd'
  have hk := third (fun _ hd' => cover hd') C.1
  have hi := third (w := i) (fun _ hd' => by have := cover hd'; tauto) C.2.1
  have hj := third (w := j) (fun _ hd' => by have := cover hd'; tauto) C.2.2
  exact hc.not_gt ((Set.two_lt_ncard_iff (s := allowed M z)).mpr
    ⟨i, j, k, hi, hj, hk, C.1.1, C.2.2.1.symm, C.2.1.1⟩)

/-- Data on one `π/3`-invariant regular set. All points of this set have a
spare, and adjacent lists are disjoint. The second spare is thereby forbidden
at the *same* point; this fact is proved below, not part of the input. -/
structure TriangleTrace (M : OpenModel) (o : ℂ) (l m : Digit) where
  G : Set ℝ
  isOpen_G : IsOpen G
  dense_G : Dense G
  shift_G (t : ℝ) : t + π / 3 ∈ G ↔ t ∈ G
  regular {t : ℝ} (ht : t ∈ G) :
    ∀ᶠ s in 𝓝 t, allowed M (circleMap o 1 s) = allowed M (circleMap o 1 t)
  ncard_le_two {t : ℝ} (ht : t ∈ G) : (allowed M (circleMap o 1 t)).ncard ≤ 2
  spare {t : ℝ} (ht : t ∈ G) : l ∈ allowed M (circleMap o 1 t) ∨ m ∈ allowed M (circleMap o 1 t)
  adjacent {t : ℝ} (ht : t ∈ G) :
    Disjoint (allowed M (circleMap o 1 t)) (allowed M (circleMap o 1 (t + π / 3)))

/-- Construct a trace for *any* chosen ordering of the complementary pair. -/
theorem exists_triangleTrace {M : OpenModel} (H : TraceGeometry M) {o : ℂ} {i j k l m : Digit}
    (C : TriangleAt M o i j k) (P : TriangleSpares i j k l m) : Nonempty (TriangleTrace M o l m) := by
  obtain ⟨G, ho, hd, hs, hr⟩ := H.exists_sixty_invariant_regular_angles o (R := 1) one_ne_zero
  exact ⟨{
    G := G, isOpen_G := ho, dense_G := hd, shift_G := hs
    regular := fun h => (hr _ h).1
    ncard_le_two := fun h => (hr _ h).2
    spare := fun h => triangle_spare_of_ncard_le_two H C P (by rw [dist_comm, dist_eq_norm]; simp)
      (hr _ h).2
    adjacent := fun h => H.regular_sixty_disjoint (hr _ h).1 }⟩

namespace TriangleTrace

variable {M : OpenModel} {o : ℂ} {l m : Digit}

/-- The globally consistent labeling of the spare digits of this triangle type. -/
def digit (l m : Digit) : Bool → Digit
  | false => l
  | true => m

/-- A bit cell is cut out *on the regular set*. Outside it we assign no bit. -/
def B (T : TriangleTrace M o l m) (d : Bool) : Set ℝ :=
  {t | t ∈ T.G ∧ digit l m d ∈ allowed M (circleMap o 1 t)}

variable (T : TriangleTrace M o l m)

theorem mem_B_iff {t : ℝ} {d : Bool} : t ∈ T.B d ↔
    t ∈ T.G ∧ digit l m d ∈ allowed M (circleMap o 1 t) := Iff.rfl

theorem isOpen_B (d : Bool) : IsOpen (T.B d) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro t ⟨ht, hd⟩
  filter_upwards [T.isOpen_G.mem_nhds ht, T.regular ht] with s hs he
  exact ⟨hs, he.symm ▸ hd⟩

/-- At a regular angle the entire bit profile is constant in an angular neighborhood. -/
theorem locally_constant_bits {t : ℝ} (ht : t ∈ T.G) :
    ∀ᶠ s in 𝓝 t, ∀ d : Bool, s ∈ T.B d ↔ t ∈ T.B d := by
  filter_upwards [T.isOpen_G.mem_nhds ht, T.regular ht] with s hs he d
  exact ⟨fun h => ⟨ht, he ▸ h.2⟩, fun h => ⟨hs, he.symm ▸ h.2⟩⟩

theorem mem_B_or {t : ℝ} (ht : t ∈ T.G) : t ∈ T.B false ∨ t ∈ T.B true :=
  (T.spare ht).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩)

theorem union_B : T.B false ∪ T.B true = T.G :=
  Set.Subset.antisymm (union_subset (fun _ hx => hx.1) (fun _ hx => hx.1)) (fun _ => T.mem_B_or)

theorem dense_union_B : Dense (T.B false ∪ T.B true) := T.union_B ▸ T.dense_G

private theorem other_of_not {t : ℝ} {d : Bool} (ht : t ∈ T.G) (hd : t ∉ T.B d) :
    t ∈ T.B (!d) := by
  cases d
  · exact (T.mem_B_or ht).resolve_left hd
  · exact (T.mem_B_or ht).resolve_right hd

private theorem not_same_next {t : ℝ} {d : Bool} (ht : t ∈ T.B d) : t + π / 3 ∉ T.B d :=
  fun hs => Set.disjoint_left.mp (T.adjacent ht.1) ht.2 hs.2

theorem next_other {t : ℝ} {d : Bool} (ht : t ∈ T.B d) : t + π / 3 ∈ T.B (!d) :=
  T.other_of_not ((T.shift_G _).mpr ht.1) (T.not_same_next ht)

theorem disjoint_B : Disjoint (T.B false) (T.B true) :=
  Set.disjoint_left.mpr fun _ h0 h1 => T.not_same_next h1 (T.next_other h0)

/-- At a regular angle there is exactly one spare in the allowed list. -/
theorem unique_spare {t : ℝ} (ht : t ∈ T.G) : ∃! d : Bool, digit l m d ∈ allowed M (circleMap o 1 t) := by
  rcases T.mem_B_or ht with h0 | h1
  · refine ⟨false, h0.2, ?_⟩
    rintro (_ | _) hd
    · rfl
    · exact (Set.disjoint_left.mp T.disjoint_B h0 ⟨ht, hd⟩).elim
  · refine ⟨true, h1.2, ?_⟩
    rintro (_ | _) hd
    · exact (Set.disjoint_left.mp T.disjoint_B ⟨ht, hd⟩ h1).elim
    · rfl

/-- The singleton in the spare part of the list, stated in terms of `Digit`. -/
theorem spares_inter_allowed {t : ℝ} {d : Bool} (ht : t ∈ T.B d) :
    ({l, m} : Set Digit) ∩ allowed M (circleMap o 1 t) = {digit l m d} := by
  obtain ⟨_, _, hu⟩ := T.unique_spare ht.1
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨?_, ht.2⟩)
  · rintro x ⟨hx, ha⟩
    obtain ⟨b, rfl⟩ : ∃ b : Bool, digit l m b = x := by
      rcases (show x = l ∨ x = m from hx) with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    exact congrArg (digit l m) ((hu b ha).trans (hu d ht.2).symm)
  · cases d <;> simp [digit]

/-- The exchange law is an equivalence on the entire angle line, not just on `G`. -/
theorem mem_B_shift (t : ℝ) (d : Bool) : t + π / 3 ∈ T.B d ↔ t ∈ T.B (!d) := by
  constructor
  · intro h
    exact T.other_of_not ((T.shift_G _).mp h.1) (fun ht => T.not_same_next ht h)
  · intro h
    simpa using T.next_other h

theorem mem_B_two_shift (t : ℝ) (d : Bool) : t + 2 * (π / 3) ∈ T.B d ↔ t ∈ T.B d := by
  rw [show t + 2 * (π / 3) = t + π / 3 + π / 3 by ring, T.mem_B_shift, T.mem_B_shift, Bool.not_not]

theorem mem_compl_B_shift (t : ℝ) (d : Bool) : t + π / 3 ∈ (T.B d)ᶜ ↔ t ∈ (T.B (!d))ᶜ :=
  not_congr (T.mem_B_shift t d)

/-- Exceptional angles stay exceptional under the exchange. -/
theorem mem_compl_union_shift (t : ℝ) :
    t + π / 3 ∈ (T.B false ∪ T.B true)ᶜ ↔ t ∈ (T.B false ∪ T.B true)ᶜ := by
  rw [T.union_B]; exact not_congr (T.shift_G t)

/-- Dense exclusive opposite-color pairs for the **closed** traces. Nothing asserts
that the closures themselves are disjoint. This is definitionally the hypothesis
`Dense (oppositeAngles (closure (T.B false)) (closure (T.B true)))` of OrbitDrift. -/
theorem dense_opposite_closures :
    Dense {t : ℝ |
      (t ∈ closure (T.B false) ∧ t ∉ closure (T.B true) ∧
        t + π / 3 ∈ closure (T.B true) ∧ t + π / 3 ∉ closure (T.B false)) ∨
      (t ∈ closure (T.B true) ∧ t ∉ closure (T.B false) ∧
        t + π / 3 ∈ closure (T.B false) ∧ t + π / 3 ∉ closure (T.B true))} := by
  have h0 := Set.disjoint_left.mp (T.disjoint_B.closure_right (T.isOpen_B false))
  have h1 := Set.disjoint_left.mp (T.disjoint_B.symm.closure_right (T.isOpen_B true))
  refine T.dense_G.mono fun t ht => ?_
  rcases T.mem_B_or ht with h | h
  · have hh := T.next_other h
    exact Or.inl ⟨subset_closure h, h0 h, subset_closure hh, h1 hh⟩
  · have hh := T.next_other h
    exact Or.inr ⟨subset_closure h, h1 h, subset_closure hh, h0 hh⟩

include T in
/-- Even if an angle is not in our chosen `G`, local list constancy suffices
for uniqueness there: an arbitrarily close point of `G` has the same list. -/
theorem unique_spare_of_regular {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, allowed M (circleMap o 1 s) = allowed M (circleMap o 1 t)) :
    ∃! d : Bool, digit l m d ∈ allowed M (circleMap o 1 t) := by
  obtain ⟨s, hs, he⟩ := T.dense_G.inter_nhds_nonempty h
  simpa only [show allowed M (circleMap o 1 s) = allowed M (circleMap o 1 t) from he] using
    T.unique_spare hs

theorem not_other {t : ℝ} {d : Bool} (ht : t ∈ T.B d) : t ∉ T.B (!d) := by
  cases d
  · exact Set.disjoint_left.mp T.disjoint_B ht
  · exact Set.disjoint_left.mp T.disjoint_B.symm ht

theorem nonempty_B (d : Bool) : (T.B d).Nonempty := by
  obtain ⟨t, ht⟩ := T.dense_G.nonempty
  rcases T.mem_B_or ht with h | h
  · cases d
    · exact ⟨t, h⟩
    · exact ⟨_, T.next_other h⟩
  · cases d
    · exact ⟨_, T.next_other h⟩
    · exact ⟨t, h⟩

theorem mem_G_two_shift (t : ℝ) : t + 2 * (π / 3) ∈ T.G ↔ t ∈ T.G := by
  rw [show t + 2 * (π / 3) = t + π / 3 + π / 3 by ring, T.shift_G, T.shift_G]

theorem mem_G_pi_shift (t : ℝ) : t + π ∈ T.G ↔ t ∈ T.G := by
  rw [show t + π = t + 2 * (π / 3) + π / 3 by ring, T.shift_G, T.mem_G_two_shift]

/-! ## Moving from a second center to agreement of the two first-rim bits -/

local notation "γ" => circleMap 0 1

/-- The parent sum writes the common neighbor on the second rim as a sum
of the two first-rim unit vectors based at `o`. -/
theorem common_neighbor_eq (o : ℂ) {h : ℂ} {t s r : ℝ} (hsum : γ t + γ s + γ r = h) :
    circleMap (o + h) 1 (r + π) = o + γ t + γ s := by
  calc
    _ = o + h - γ r := by simp [circleMap, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, sub_eq_add_neg]
    _ = _ := by rw [← hsum]; abel

/-- At a regular triple of angles, the second-rim spare differs from the
spares of *both* parents. Thus an occurrence of bit `d` at the first
parent forces `d` at the other parent. The centers share only the ordered
pair of spares; their chosen regular sets need not be related. -/
theorem parent_bit {h : ℂ} (H : TraceGeometry M) (S : TriangleTrace M (o + h) l m)
    {t s r : ℝ} {d : Bool} (ht : t ∈ T.B d) (hs : s ∈ T.G) (hr : r + π ∈ S.G)
    (hsum : γ t + γ s + γ r = h) (hne : γ s ≠ γ t) (hnneg : γ s ≠ -γ t) :
    s ∈ T.B d := by
  have hd := (H.two_parent_exclusion (T.regular hs) (T.regular ht.1) hne hnneg).self_of_nhds
  have he : circleMap (o + h) 1 (r + π) = o + γ s + γ t := by
    rw [common_neighbor_eq o hsum, add_right_comm]
  rw [← he] at hd
  have hchild := S.other_of_not hr (d := d) (fun hc => Set.disjoint_left.mp hd hc.2 (Or.inr ht.2))
  have hno : s ∉ T.B (!d) := fun h' => Set.disjoint_left.mp hd hchild.2 (Or.inl h'.2)
  simpa only [Bool.not_not] using T.other_of_not hs hno

/-- Parent equation, with the `120°` shift already removed from the map `f`. -/
abbrev ParentSum (h : ℂ) (f g : ℝ → ℝ) : Prop :=
  ∀ t, γ t + γ (f t + 2 * (π / 3)) + γ (g t) = h

/-- The nonparallelism supplied by `eventually_parent_transport`, in its given order. -/
abbrev Nonparallel (f : ℝ → ℝ) : Prop :=
  ∀ t, γ (f t + 2 * (π / 3)) ≠ γ t ∧ γ (f t + 2 * (π / 3)) ≠ -γ t

/-- Only dense preimages of dense **open** sets are needed, for both maps. -/
abbrev DensePull (f g : ℝ → ℝ) : Prop :=
  ∀ U : Set ℝ, IsOpen U → Dense U → Dense (f ⁻¹' U) ∧ Dense (g ⁻¹' U)

/-- There is a dense open domain on which all three required angles are
regular and both bit memberships are preserved, in both directions. -/
theorem exists_dense_open_transport {h : ℂ} (H : TraceGeometry M) (S : TriangleTrace M (o + h) l m)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hsum : ParentSum h f g)
    (hpull : DensePull f g) (hn : Nonparallel f) :
    ∃ D : Set ℝ, IsOpen D ∧ Dense D ∧ ∀ t ∈ D,
      t ∈ T.G ∧ f t + 2 * (π / 3) ∈ T.G ∧ g t + π ∈ S.G ∧
        ∀ d : Bool, t ∈ T.B d ↔ f t ∈ T.B d := by
  have hfo := T.isOpen_G.preimage hf
  have hgo := S.isOpen_G.preimage hg
  have hfd := (hpull T.G T.isOpen_G T.dense_G).1
  have hgd := (hpull S.G S.isOpen_G S.dense_G).2
  refine ⟨T.G ∩ (f ⁻¹' T.G ∩ g ⁻¹' S.G), T.isOpen_G.inter (hfo.inter hgo),
    T.dense_G.inter_of_isOpen_left (hfd.inter_of_isOpen_left hgd hfo) T.isOpen_G, ?_⟩
  rintro t ⟨ht, hft, hgt⟩
  have hs := (T.mem_G_two_shift (f t)).mpr hft
  have hr := (S.mem_G_pi_shift (g t)).mpr hgt
  have forward {d : Bool} (hb : t ∈ T.B d) : f t ∈ T.B d :=
    (T.mem_B_two_shift _ d).mp (T.parent_bit H S hb hs hr (hsum t) (hn t).1 (hn t).2)
  refine ⟨ht, hs, hr, fun d => ⟨forward, ?_⟩⟩
  intro hb
  by_contra hnot
  exact T.not_other hb (forward (T.other_of_not ht hnot))

/-- Continuity extends preservation from the dense open part of each **open**
cell to its closure. We do not claim pointwise bit preservation at jumps. -/
theorem mapsTo_closure_B_of_densePull {h : ℂ} (H : TraceGeometry M) (S : TriangleTrace M (o + h) l m)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hsum : ParentSum h f g)
    (hpull : DensePull f g) (hn : Nonparallel f) (d : Bool) :
    MapsTo f (closure (T.B d)) (closure (T.B d)) := by
  obtain ⟨D, _, hd, h⟩ := T.exists_dense_open_transport H S hf hg hsum hpull hn
  have hm : MapsTo f (T.B d ∩ D) (T.B d) := fun t ht => ((h t ht.2).2.2.2 d).mp ht.1
  have hsub := closure_minimal (hd.open_subset_closure_inter (T.isOpen_B d)) isClosed_closure
  exact fun _ ht => hm.closure hf (hsub ht)

/-- Exact image-inclusion form, assuming just density of the preimages. -/
theorem image_closure_B_subset {h : ℂ} (H : TraceGeometry M) (S : TriangleTrace M (o + h) l m)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hsum : ParentSum h f g)
    (hpull : DensePull f g) (hn : Nonparallel f) (d : Bool) :
    f '' closure (T.B d) ⊆ closure (T.B d) :=
  (T.mapsTo_closure_B_of_densePull H S hf hg hsum hpull hn d).image_subset

/-- Drop-in adapter: pass the dense-open-preimage conjunction **exactly** as
returned by `eventually_parent_transport`; use `d := false,true` for the two
`MapsTo` arguments of `exists_orbitDrift_tolerance`. -/
theorem mapsTo_closure_B {h : ℂ} (H : TraceGeometry M) (S : TriangleTrace M (o + h) l m)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hsum : ParentSum h f g)
    (hpull : ∀ U : Set ℝ, IsOpen U → Dense U →
      (IsOpen (f ⁻¹' U) ∧ Dense (f ⁻¹' U)) ∧ (IsOpen (g ⁻¹' U) ∧ Dense (g ⁻¹' U)))
    (hn : Nonparallel f) (d : Bool) : MapsTo f (closure (T.B d)) (closure (T.B d)) :=
  T.mapsTo_closure_B_of_densePull H S hf hg hsum
    (fun U ho hd => ⟨(hpull U ho hd).1.2, (hpull U ho hd).2.2⟩) hn d

end TriangleTrace
end HNCat
