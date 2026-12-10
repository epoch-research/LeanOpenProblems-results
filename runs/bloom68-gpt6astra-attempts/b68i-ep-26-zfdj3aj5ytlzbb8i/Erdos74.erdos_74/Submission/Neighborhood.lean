import FormalConjecturesUtil

/-!
# Finite-seed neighborhoods and intrinsic radius bounds

Distance to a finite seed set is an extended natural number: in particular it
is infinity for the empty seed set or in a component containing no seed.  The
natural-valued level function is used only where this distance is finite.

The radius argument uses a finite auxiliary graph on the seeds.  Its edges
represent short walks in the original graph, so the resulting distance bounds
are intrinsic, not distances in a contraction.  No maximum-degree hypothesis
is used, and the ambient graph need not be connected or finite.

Only the general utility library is imported.  No conjecture specification or
problem theorem is used.
-/

namespace Erdos74Repair

open SimpleGraph

variable {V : Type*}

/-- Distance to the nearest seed, with value infinity when no seed is reachable. -/
noncomputable def seedEDist (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ∞ :=
  ⨅ s : S, G.edist s v

/-- The closed radius-`R` neighborhood of the seed set. -/
def near (G : SimpleGraph V) (S : Finset V) (R : ℕ) : Set V :=
  {v | seedEDist G S v ≤ R}

/-- Natural-valued distance level.  Its metric interpretation requires finite
seed distance; all vertices of `near G S R` satisfy that requirement. -/
noncomputable def seedLevel (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (seedEDist G S v).toNat

@[simp] lemma seedEDist_empty (G : SimpleGraph V) (v : V) :
    seedEDist G ∅ v = ⊤ := by
  simp [seedEDist]

lemma seedEDist_le_edist (G : SimpleGraph V) (S : Finset V) {s : V}
    (hs : s ∈ S) (v : V) : seedEDist G S v ≤ G.edist s v :=
  iInf_le (fun t : S => G.edist t v) ⟨s, hs⟩

@[simp] lemma seedEDist_eq_zero_iff (G : SimpleGraph V) (S : Finset V) (v : V) :
    seedEDist G S v = 0 ↔ v ∈ S := by
  simp [seedEDist]

/-- A nearest seed exists whenever the seed set is nonempty, even if all its
vertices have infinite distance from `v`. -/
lemma exists_seed_edist_eq (G : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) (v : V) :
    ∃ s ∈ S, G.edist s v = seedEDist G S v := by
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hS
    exact ⟨⟨s, hs⟩⟩
  obtain ⟨s, hs⟩ := ENat.exists_eq_iInf (fun s : S => G.edist s v)
  exact ⟨s, s.property, hs⟩

lemma seedEDist_le_nat_iff (G : SimpleGraph V) (S : Finset V) (v : V) (R : ℕ) :
    seedEDist G S v ≤ R ↔ ∃ s ∈ S, G.edist s v ≤ R := by
  classical
  constructor
  · intro h
    have hS : S.Nonempty := by
      by_contra hS
      have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [he] at h
    obtain ⟨s, hs, he⟩ := exists_seed_edist_eq G S hS v
    exact ⟨s, hs, he.trans_le h⟩
  · rintro ⟨s, hs, h⟩
    exact (seedEDist_le_edist G S hs v).trans h

@[simp] lemma seedEDist_eq_top_iff (G : SimpleGraph V) (S : Finset V) (v : V) :
    seedEDist G S v = ⊤ ↔ ∀ s ∈ S, ¬ G.Reachable s v := by
  simp [seedEDist, iInf_eq_top, ← edist_ne_top_iff_reachable]

lemma seedEDist_ne_top_iff (G : SimpleGraph V) (S : Finset V) (v : V) :
    seedEDist G S v ≠ ⊤ ↔ ∃ s ∈ S, G.Reachable s v := by
  classical
  simp [seedEDist_eq_top_iff]

/-- Enlarging the seed set can only decrease distance. -/
lemma seedEDist_anti (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T) (v : V) :
    seedEDist G T v ≤ seedEDist G S v := by
  exact le_iInf fun s => seedEDist_le_edist G T (hST s.property) v

lemma seedEDist_triangle (G : SimpleGraph V) (S : Finset V) (u v : V) :
    seedEDist G S v ≤ seedEDist G S u + G.edist u v := by
  change (⨅ s : S, G.edist s v) ≤ (⨅ s : S, G.edist s u) + G.edist u v
  rw [ENat.iInf_add]
  exact le_iInf fun s => (iInf_le (fun t : S => G.edist t v) s).trans
    (G.edist_triangle)

/-- The extended distance level is one-Lipschitz along every edge, including
edges in components not meeting the seed set. -/
lemma seedEDist_adj_le (G : SimpleGraph V) (S : Finset V) {u v : V}
    (huv : G.Adj u v) : seedEDist G S u ≤ seedEDist G S v + 1 := by
  simpa only [edist_eq_one_iff_adj.mpr huv.symm] using seedEDist_triangle G S v u

lemma seedEDist_le_add_length (G : SimpleGraph V) (S : Finset V) {u v : V}
    (p : G.Walk u v) : seedEDist G S v ≤ seedEDist G S u + p.length :=
  (seedEDist_triangle G S u v).trans (add_le_add le_rfl p.edist_le)

@[simp] lemma mem_near (G : SimpleGraph V) (S : Finset V) (R : ℕ) (v : V) :
    v ∈ near G S R ↔ seedEDist G S v ≤ R := Iff.rfl

@[simp] lemma near_empty (G : SimpleGraph V) (R : ℕ) : near G ∅ R = ∅ := by
  ext v
  simp [near]

lemma mem_near_of_mem_seed (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    {s : V} (hs : s ∈ S) : s ∈ near G S R := by
  simp [near, (seedEDist_eq_zero_iff G S s).mpr hs]

lemma near_mono (G : SimpleGraph V) (S : Finset V) {R T : ℕ} (hRT : R ≤ T) :
    near G S R ⊆ near G S T := by
  intro v hv
  change seedEDist G S v ≤ (T : ℕ∞)
  change seedEDist G S v ≤ (R : ℕ∞) at hv
  exact hv.trans (by exact_mod_cast hRT)

lemma seedEDist_ne_top_of_mem_near (G : SimpleGraph V) (S : Finset V) {R : ℕ}
    {v : V} (hv : v ∈ near G S R) : seedEDist G S v ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top R) hv

lemma natCast_seedLevel (G : SimpleGraph V) (S : Finset V) {v : V}
    (hv : seedEDist G S v ≠ ⊤) : (seedLevel G S v : ℕ∞) = seedEDist G S v :=
  ENat.natCast_toNat hv

lemma seedLevel_le_radius (G : SimpleGraph V) (S : Finset V) {R : ℕ}
    {v : V} (hv : v ∈ near G S R) : seedLevel G S v ≤ R :=
  ENat.toNat_le_of_le_natCast hv

lemma seedLevel_eq_zero_iff (G : SimpleGraph V) (S : Finset V) {v : V}
    (hv : seedEDist G S v ≠ ⊤) : seedLevel G S v = 0 ↔ v ∈ S := by
  simp [seedLevel, ENat.toNat_eq_zero, hv]

@[simp] lemma seedLevel_eq_zero_of_mem (G : SimpleGraph V) (S : Finset V)
    {s : V} (hs : s ∈ S) : seedLevel G S s = 0 := by
  simp [seedLevel, (seedEDist_eq_zero_iff G S s).mpr hs]

lemma seedLevel_adj_le (G : SimpleGraph V) (S : Finset V) {u v : V}
    (hv : seedEDist G S v ≠ ⊤) (huv : G.Adj u v) :
    seedLevel G S u ≤ seedLevel G S v + 1 := by
  apply ENat.toNat_le_of_le_natCast
  simpa only [Nat.cast_add, Nat.cast_one, natCast_seedLevel G S hv] using
    seedEDist_adj_le G S huv

lemma seedLevel_le_add_length (G : SimpleGraph V) (S : Finset V) {u v : V}
    (hu : seedEDist G S u ≠ ⊤) (p : G.Walk u v) :
    seedLevel G S v ≤ seedLevel G S u + p.length := by
  apply ENat.toNat_le_of_le_natCast
  simpa only [Nat.cast_add, natCast_seedLevel G S hu] using
    seedEDist_le_add_length G S p

/-- A vertex below the last level has no neighbor outside the neighborhood. -/
lemma mem_near_of_adj_of_seedLevel_lt (G : SimpleGraph V) (S : Finset V) {R : ℕ}
    {u v : V} (hu : u ∈ near G S R) (huv : G.Adj u v)
    (hlt : seedLevel G S u < R) : v ∈ near G S R := by
  have hfin := seedEDist_ne_top_of_mem_near G S hu
  have hle : seedLevel G S u + 1 ≤ R := by omega
  change seedEDist G S v ≤ R
  calc
    seedEDist G S v ≤ seedEDist G S u + 1 := seedEDist_adj_le G S huv.symm
    _ = ((seedLevel G S u + 1 : ℕ) : ℕ∞) := by
      simp only [Nat.cast_add, Nat.cast_one, natCast_seedLevel G S hfin]
    _ ≤ R := by exact_mod_cast hle

/-- The inside endpoint of an edge leaving the neighborhood is on level `R`. -/
lemma seedLevel_eq_radius_of_adj_outside (G : SimpleGraph V) (S : Finset V) {R : ℕ}
    {u v : V} (hu : u ∈ near G S R) (hv : v ∉ near G S R) (huv : G.Adj u v) :
    seedLevel G S u = R := by
  have hle := seedLevel_le_radius G S hu
  have hnlt : ¬ seedLevel G S u < R := fun h =>
    hv (mem_near_of_adj_of_seedLevel_lt G S hu huv h)
  omega

/-- Every walk of length at most `R` starting at a seed stays in `near G S R`.
Shortestness is not required. -/
lemma seed_walk_support_subset_near (G : SimpleGraph V) (S : Finset V) {R : ℕ}
    {s v : V} (hs : s ∈ S) (p : G.Walk s v) (hp : p.length ≤ R) :
    ∀ x ∈ p.support, x ∈ near G S R := by
  classical
  intro x hx
  change seedEDist G S x ≤ R
  calc
    seedEDist G S x ≤ G.edist s x := seedEDist_le_edist G S hs x
    _ ≤ ((p.takeUntil x hx).length : ℕ∞) := (p.takeUntil x hx).edist_le
    _ ≤ R := by exact_mod_cast (p.length_takeUntil_le_length hx).trans hp

/-- A bounded-distance vertex has a short root walk, wholly contained in the
closed seed neighborhood. -/
lemma exists_seed_walk_of_mem_near (G : SimpleGraph V) (S : Finset V) {R : ℕ}
    {v : V} (hv : v ∈ near G S R) :
    ∃ s ∈ S, ∃ p : G.Walk s v, p.length ≤ R ∧
      ∀ x ∈ p.support, x ∈ near G S R := by
  obtain ⟨s, hs, hd⟩ := (seedEDist_le_nat_iff G S v R).mp hv
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hd)
  have hlen : p.length ≤ R := by exact_mod_cast hp.trans_le hd
  exact ⟨s, hs, p, hlen, seed_walk_support_subset_near G S hs p hlen⟩

/-- Restricting a walk to an induced graph preserves its length. -/
lemma length_induce_walk {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (A : Set V) (hp : ∀ x ∈ p.support, x ∈ A) :
    (p.induce A hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [Walk.induce_cons, Walk.length_cons, ih]

/-- The short root walk is also a walk in the induced neighborhood, with the
same length. -/
lemma near_covered_by_seed_walks (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (v : near G S R) :
    ∃ s : near G S R, s.val ∈ S ∧
      ∃ p : (G.induce (near G S R)).Walk s v, p.length ≤ R := by
  obtain ⟨s, hs, p, hp, hstay⟩ := exists_seed_walk_of_mem_near G S v.property
  exact ⟨⟨s, hstay s p.start_mem_support⟩, hs, p.induce (near G S R) hstay,
    by simpa only [length_induce_walk] using hp⟩

/- ## A finite bounded-radius cover gives an intrinsic radius bound -/

/-- A connected graph covered by radius-`R` balls centered at the finite set
`S` has eccentricity at most `R + (S.card - 1) * (2 * R + 1)` from **any** seed.
Only `S`, not the graph's vertex type, needs to be finite.

The auxiliary graph on `S` joins seeds at intrinsic distance at most `2*R+1`.
A walk in the original graph gives reachability in this auxiliary graph.  A
simple auxiliary path uses at most `S.card - 1` edges, and the triangle
inequality translates it back to an intrinsic bound in the original graph. -/
theorem finite_cover_dist_le {H : SimpleGraph V} (hH : H.Connected)
    (S : Finset V) (R : ℕ)
    (hcover : ∀ v, ∃ s ∈ S, H.dist s v ≤ R)
    {s : V} (hs : s ∈ S) (v : V) :
    H.dist s v ≤ R + (S.card - 1) * (2 * R + 1) := by
  classical
  choose root hroot hrootdist using hcover
  let ρ : V → S := fun v => ⟨root v, hroot v⟩
  let Q : SimpleGraph S := {
    Adj := fun a b => a ≠ b ∧ H.dist a b ≤ 2 * R + 1
    symm := ⟨by
      intro a b h
      exact ⟨h.1.symm, by simpa only [SimpleGraph.dist_comm] using h.2⟩⟩
    loopless := ⟨by intro a h; exact h.1 rfl⟩ }
  have hshort {a b : S} (h : H.dist a b ≤ 2 * R + 1) : Q.Reachable a b := by
    by_cases hab : a = b
    · subst b
      exact .rfl
    · exact (show Q.Adj a b from ⟨hab, h⟩).reachable
  have hr (v : V) : H.dist (ρ v) v ≤ R := hrootdist v
  have hedge {u v : V} (huv : H.Adj u v) : Q.Reachable (ρ u) (ρ v) := by
    apply hshort
    have h₁ := hH.dist_triangle (u := (ρ u).val) (v := u) (w := (ρ v).val)
    have h₂ := hH.dist_triangle (u := u) (v := v) (w := (ρ v).val)
    have hd : H.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
    have hv : H.dist v (ρ v) ≤ R := by simpa only [SimpleGraph.dist_comm] using hr v
    have hu := hr u
    omega
  have hmap {u v : V} (p : H.Walk u v) : Q.Reachable (ρ u) (ρ v) := by
    induction p with
    | nil => exact .rfl
    | cons h p ih => exact (hedge h).trans ih
  have hsρ : Q.Reachable ⟨s, hs⟩ (ρ s) := by
    apply hshort
    have hsr : H.dist s (ρ s) ≤ R := by simpa only [SimpleGraph.dist_comm] using hr s
    change H.dist s (ρ s) ≤ 2 * R + 1
    omega
  obtain ⟨q, hq⟩ := (hsρ.trans (hmap (hH s v).some)).exists_isPath
  have hlen : q.length ≤ S.card - 1 := by
    have hlt := hq.length_lt
    rw [Fintype.card_coe] at hlt
    omega
  have hwalk : ∀ {a b : S} (q : Q.Walk a b),
      H.dist a b ≤ q.length * (2 * R + 1) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
        have hadd := hH.dist_triangle (u := a.val) (v := b.val) (w := c.val)
        have hstep := hab.2
        simp only [Walk.length_cons]
        nlinarith
  calc
    H.dist s v ≤ H.dist s (ρ v) + H.dist (ρ v) v := hH.dist_triangle
    _ ≤ q.length * (2 * R + 1) + R := Nat.add_le_add (hwalk q) (hr v)
    _ ≤ R + (S.card - 1) * (2 * R + 1) := by
      have := Nat.mul_le_mul_right (2 * R + 1) hlen
      omega

/-- Walk-cover version of `finite_cover_dist_le`, producing actual walks in
`H` rather than distances in the auxiliary seed graph. -/
theorem finite_cover_walk_bound {H : SimpleGraph V} (hH : H.Connected)
    (S : Finset V) (R : ℕ)
    (hcover : ∀ v, ∃ s ∈ S, ∃ p : H.Walk s v, p.length ≤ R)
    {s : V} (hs : s ∈ S) (v : V) :
    ∃ p : H.Walk s v, p.length ≤ R + (S.card - 1) * (2 * R + 1) := by
  have hc : ∀ v, ∃ s ∈ S, H.dist s v ≤ R := by
    intro v
    obtain ⟨t, ht, p, hp⟩ := hcover v
    exact ⟨t, ht, (SimpleGraph.dist_le p).trans hp⟩
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist s v
  exact ⟨p, hp.trans_le (finite_cover_dist_le hH S R hc hs v)⟩

/-- Convenient slightly weaker bound, with an actual seed as the center and
an actual walk of length at most `S.card * (2*R+1)` to every vertex. -/
theorem finite_cover_exists_center {H : SimpleGraph V} (hH : H.Connected)
    (S : Finset V) (R : ℕ)
    (hcover : ∀ v, ∃ s ∈ S, ∃ p : H.Walk s v, p.length ≤ R) :
    ∃ c ∈ S, ∀ v, ∃ p : H.Walk c v, p.length ≤ S.card * (2 * R + 1) := by
  obtain ⟨v₀⟩ := hH.nonempty
  obtain ⟨c, hc, _, _⟩ := hcover v₀
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨c, hc⟩
  have hb : R + (S.card - 1) * (2 * R + 1) ≤ S.card * (2 * R + 1) := by
    have := Nat.sub_add_cancel hcard
    nlinarith
  refine ⟨c, hc, fun v => ?_⟩
  obtain ⟨p, hp⟩ := finite_cover_walk_bound hH S R hcover hc v
  exact ⟨p, hp.trans hb⟩

/-- The sharp cover bound for mathlib's extended-natural-valued intrinsic
radius.  Connectedness includes nonemptiness, so the cover forces `S ≠ ∅`. -/
theorem finite_cover_radius_le {H : SimpleGraph V} (hH : H.Connected)
    (S : Finset V) (R : ℕ)
    (hcover : ∀ v, ∃ s ∈ S, ∃ p : H.Walk s v, p.length ≤ R) :
    H.radius ≤ (R + (S.card - 1) * (2 * R + 1) : ℕ) := by
  obtain ⟨v₀⟩ := hH.nonempty
  obtain ⟨c, hc, _, _⟩ := hcover v₀
  apply (radius_le_eccent (u := c)).trans
  apply (H.eccent_le_iff c _).mpr
  intro v
  obtain ⟨p, hp⟩ := finite_cover_walk_bound hH S R hcover hc v
  exact p.edist_le.trans (by exact_mod_cast hp)

/-- A simpler multiplicative form of the intrinsic cover-radius bound. -/
theorem finite_cover_radius_le_mul {H : SimpleGraph V} (hH : H.Connected)
    (S : Finset V) (R : ℕ)
    (hcover : ∀ v, ∃ s ∈ S, ∃ p : H.Walk s v, p.length ≤ R) :
    H.radius ≤ (S.card * (2 * R + 1) : ℕ) := by
  obtain ⟨c, _, hc⟩ := finite_cover_exists_center hH S R hcover
  apply (radius_le_eccent (u := c)).trans
  apply (H.eccent_le_iff c _).mpr
  intro v
  obtain ⟨p, hp⟩ := hc v
  exact p.edist_le.trans (by exact_mod_cast hp)

/- ## Neighborhood components: roots, intrinsic covers, and levels -/

/-- The inclusion of a neighborhood component into the original graph is a
graph embedding: it preserves and reflects adjacency. -/
def nearComponentEmbedding (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) : C.toSimpleGraph ↪g G :=
  (Embedding.induce (near G S R)).comp (Embedding.induce C.supp)

@[simp] lemma nearComponentEmbedding_apply (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (v : C) :
    nearComponentEmbedding G S R C v = v.val.val := rfl

/-- The roots lying in a particular neighborhood component.  Taking an
injective preimage of `S` avoids any finiteness assumption on `V`. -/
noncomputable def nearComponentSeeds (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) : Finset C :=
  S.preimage (nearComponentEmbedding G S R C)
    (nearComponentEmbedding G S R C).injective.injOn

@[simp] lemma mem_nearComponentSeeds (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (s : C) :
    s ∈ nearComponentSeeds G S R C ↔ s.val.val ∈ S := by
  simp [nearComponentSeeds]

/-- A component has at most as many roots as the original seed set. -/
lemma card_nearComponentSeeds_le (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    (nearComponentSeeds G S R C).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (nearComponentEmbedding G S R C)
  · intro s hs
    exact (mem_nearComponentSeeds G S R C s).mp hs
  · exact (nearComponentEmbedding G S R C).injective.injOn

/-- Every vertex of a neighborhood component is within `R` of a root by a
walk **inside that component**.  Both inductions of the walk preserve length. -/
lemma nearComponent_covered_by_seed_walks (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (v : C) :
    ∃ s ∈ nearComponentSeeds G S R C,
      ∃ p : C.toSimpleGraph.Walk s v, p.length ≤ R := by
  classical
  obtain ⟨s, hs, p, hp⟩ := near_covered_by_seed_walks G S R v.val
  have hsC : s ∈ C.supp := by
    exact (ConnectedComponent.sound p.reachable).trans v.property
  have hstay : ∀ x ∈ p.support, x ∈ C.supp := by
    intro x hx
    exact (ConnectedComponent.sound (p.dropUntil x hx).reachable).trans v.property
  refine ⟨⟨s, hsC⟩, (mem_nearComponentSeeds G S R C _).mpr hs,
    p.induce C.supp hstay, ?_⟩
  change (p.induce C.supp hstay).length ≤ R
  rw [length_induce_walk]
  exact hp

/-- The ambient seed-distance level restricted to a neighborhood component. -/
noncomputable def componentLevel (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (v : C) : ℕ :=
  seedLevel G S v.val.val

lemma componentLevel_le_radius (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (v : C) :
    componentLevel G S R C v ≤ R :=
  seedLevel_le_radius G S v.val.property

lemma componentLevel_adj_le (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) ⦃u v : C⦄
    (huv : C.toSimpleGraph.Adj u v) :
    componentLevel G S R C u ≤ componentLevel G S R C v + 1 :=
  seedLevel_adj_le G S (seedEDist_ne_top_of_mem_near G S v.val.property) huv

@[simp] lemma componentLevel_eq_zero_iff (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (v : C) :
    componentLevel G S R C v = 0 ↔ v.val.val ∈ S :=
  seedLevel_eq_zero_iff G S (seedEDist_ne_top_of_mem_near G S v.val.property)

/-- A component vertex adjacent to the outside of the whole neighborhood has
level exactly `R`. -/
lemma componentLevel_eq_radius_of_adj_outside (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (u : C) {v : V}
    (hv : v ∉ near G S R) (huv : G.Adj u.val.val v) :
    componentLevel G S R C u = R :=
  seedLevel_eq_radius_of_adj_outside G S u.val.property hv huv

/-- Every neighborhood component contains a seed. -/
lemma nearComponentSeeds_nonempty (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    (nearComponentSeeds G S R C).Nonempty := by
  obtain ⟨v⟩ := C.connected_toSimpleGraph.nonempty
  obtain ⟨s, hs, _, _⟩ := nearComponent_covered_by_seed_walks G S R C v
  exact ⟨s, hs⟩

/-- The intrinsic distance from any seed of a neighborhood component to any
of its vertices satisfies the sharp global-seed bound. -/
theorem nearComponent_dist_le (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (s v : C)
    (hs : s.val.val ∈ S) :
    C.toSimpleGraph.dist s v ≤ R + (S.card - 1) * (2 * R + 1) := by
  have hcover : ∀ v : C, ∃ s ∈ nearComponentSeeds G S R C,
      C.toSimpleGraph.dist s v ≤ R := by
    intro v
    obtain ⟨s, hs, p, hp⟩ := nearComponent_covered_by_seed_walks G S R C v
    exact ⟨s, hs, (SimpleGraph.dist_le p).trans hp⟩
  have hdist := finite_cover_dist_le C.connected_toSimpleGraph
    (nearComponentSeeds G S R C) R hcover ((mem_nearComponentSeeds G S R C s).mpr hs) v
  have hcard := Nat.sub_le_sub_right (card_nearComponentSeeds_le G S R C) 1
  exact hdist.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2 * R + 1) hcard) R)

/-- A center and bounded-length walks wholly inside the neighborhood component. -/
theorem nearComponent_exists_center (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    ∃ c : C, c.val.val ∈ S ∧ ∀ v : C,
      ∃ p : C.toSimpleGraph.Walk c v, p.length ≤ S.card * (2 * R + 1) := by
  obtain ⟨c, hc, hwalk⟩ := finite_cover_exists_center C.connected_toSimpleGraph
    (nearComponentSeeds G S R C) R (nearComponent_covered_by_seed_walks G S R C)
  refine ⟨c, (mem_nearComponentSeeds G S R C c).mp hc, fun v => ?_⟩
  obtain ⟨p, hp⟩ := hwalk v
  exact ⟨p, hp.trans (Nat.mul_le_mul_right _ (card_nearComponentSeeds_le G S R C))⟩

/-- The sharp bound for the actual intrinsic radius of each component of the
induced neighborhood. -/
theorem nearComponent_radius_le (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    C.toSimpleGraph.radius ≤ (R + (S.card - 1) * (2 * R + 1) : ℕ) := by
  have hrad := finite_cover_radius_le C.connected_toSimpleGraph
    (nearComponentSeeds G S R C) R (nearComponent_covered_by_seed_walks G S R C)
  have hcard := Nat.sub_le_sub_right (card_nearComponentSeeds_le G S R C) 1
  have hb := Nat.add_le_add_left (Nat.mul_le_mul_right (2 * R + 1) hcard) R
  exact hrad.trans (by exact_mod_cast hb)

/-- A convenient multiplicative version of the intrinsic component-radius bound. -/
theorem nearComponent_radius_le_mul (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    C.toSimpleGraph.radius ≤ (S.card * (2 * R + 1) : ℕ) := by
  have hrad := finite_cover_radius_le_mul C.connected_toSimpleGraph
    (nearComponentSeeds G S R C) R (nearComponent_covered_by_seed_walks G S R C)
  have hb := Nat.mul_le_mul_right (2 * R + 1) (card_nearComponentSeeds_le G S R C)
  exact hrad.trans (by exact_mod_cast hb)

/- ## Realizing a component as a single induced subgraph of the original graph -/

/-- The original vertices of a neighborhood component, without nested subtypes. -/
def nearComponentVerts (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) : Set V :=
  Set.range (nearComponentEmbedding G S R C)

lemma nearComponentVerts_subset_near (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    nearComponentVerts G S R C ⊆ near G S R := by
  rintro v ⟨u, rfl⟩
  exact u.val.property

/-- A neighborhood component is isomorphic to an induced subgraph of `G`,
not just a subgraph of a quotient or contraction. -/
noncomputable def nearComponentIso (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    C.toSimpleGraph ≃g G.induce (nearComponentVerts G S R C) :=
  (nearComponentEmbedding G S R C).isoInduceRange

@[simp] lemma nearComponentIso_apply_val (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (v : C) :
    (nearComponentIso G S R C v).val = v.val.val := rfl

lemma nearComponent_induced_connected (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    (G.induce (nearComponentVerts G S R C)).Connected :=
  (nearComponentIso G S R C).connected_iff.mp C.connected_toSimpleGraph

/-- The center and its short walks in the corresponding single induced subgraph
of `G`.  In particular inducing twice has not weakened the metric conclusion. -/
theorem nearComponent_induced_exists_center (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    ∃ c : nearComponentVerts G S R C, c.val ∈ S ∧
      ∀ v : nearComponentVerts G S R C,
        ∃ p : (G.induce (nearComponentVerts G S R C)).Walk c v,
          p.length ≤ S.card * (2 * R + 1) := by
  let e := nearComponentIso G S R C
  obtain ⟨c, hc, hwalk⟩ := nearComponent_exists_center G S R C
  refine ⟨e c, hc, fun v => ?_⟩
  obtain ⟨p, hp⟩ := hwalk (e.symm v)
  refine ⟨(p.map e.toHom).copy rfl (e.apply_symm_apply v), ?_⟩
  simpa only [Walk.length_copy, Walk.length_map] using hp

/-- Intrinsic radius bound stated directly for an induced subgraph of `G`. -/
theorem nearComponent_induced_radius_le (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) :
    (G.induce (nearComponentVerts G S R C)).radius ≤ (S.card * (2 * R + 1) : ℕ) := by
  obtain ⟨c, _, hc⟩ := nearComponent_induced_exists_center G S R C
  apply (radius_le_eccent (u := c)).trans
  apply ((G.induce (nearComponentVerts G S R C)).eccent_le_iff c _).mpr
  intro v
  obtain ⟨p, hp⟩ := hc v
  exact p.edist_le.trans (by exact_mod_cast hp)

/-- Adjacent vertices of the neighborhood lie in the same component. -/
lemma nearComponents_eq_of_adj (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C D : (G.induce (near G S R)).ConnectedComponent) (u : C) (v : D)
    (huv : G.Adj u.val.val v.val.val) : C = D := by
  have h : (G.induce (near G S R)).Adj u.val v.val := huv
  exact u.property.symm.trans ((ConnectedComponent.sound h.reachable).trans v.property)

lemma mem_nearComponentVerts_of_adj (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (u : C) {v : V}
    (hv : v ∈ near G S R) (huv : G.Adj u.val.val v) :
    v ∈ nearComponentVerts G S R C := by
  have hvc : (⟨v, hv⟩ : near G S R) ∈ C.supp :=
    C.mem_supp_of_adj_mem_supp u.property huv
  exact ⟨⟨⟨v, hv⟩, hvc⟩, rfl⟩

/-- Even if "outside" means outside this one component rather than outside
the entire neighborhood, the inside endpoint still has level exactly `R`. -/
lemma componentLevel_eq_radius_of_adj_not_mem (G : SimpleGraph V) (S : Finset V) (R : ℕ)
    (C : (G.induce (near G S R)).ConnectedComponent) (u : C) {v : V}
    (hv : v ∉ nearComponentVerts G S R C) (huv : G.Adj u.val.val v) :
    componentLevel G S R C u = R := by
  apply componentLevel_eq_radius_of_adj_outside G S R C u _ huv
  exact fun h => hv (mem_nearComponentVerts_of_adj G S R C u h huv)

/- ## Level gaps give lower bounds for intrinsic distances in further subgraphs -/

/-- Any edgewise one-Lipschitz natural-valued level function is one-Lipschitz
along walks.  This applies just as well to a further induced subgraph. -/
lemma level_le_add_walk_length {H : SimpleGraph V} (h : V → ℕ)
    (hstep : ∀ ⦃u v⦄, H.Adj u v → h u ≤ h v + 1)
    {u v : V} (p : H.Walk u v) : h v ≤ h u + p.length := by
  induction p with
  | nil => simp
  | @cons u w v huw p ih =>
      have hs := hstep huw.symm
      simp only [Walk.length_cons]
      omega

/-- If every seed is at least `d` levels below `v`, its intrinsic seed distance
is at least `d`.  The empty seed set and unreachable vertices are handled by
infinity, so no connectedness or nonemptiness assumption is needed. -/
lemma le_seedEDist_of_level_gap (H : SimpleGraph V) (T : Finset V) (h : V → ℕ)
    (hstep : ∀ ⦃u v⦄, H.Adj u v → h u ≤ h v + 1) (v : V) (d : ℕ)
    (hgap : ∀ s ∈ T, h s + d ≤ h v) : (d : ℕ∞) ≤ seedEDist H T v := by
  apply le_iInf
  intro s
  change (d : ℕ∞) ≤ ⨅ p : H.Walk s v, (p.length : ℕ∞)
  apply le_iInf
  intro p
  have hp := level_le_add_walk_length h hstep p
  have hs := hgap s s.property
  exact_mod_cast (show d ≤ p.length by omega)

/- ## Edge signatures supply at most twice as many seeds as edges -/

/-- The endpoints of a finite family of unordered pairs (in particular of a
finite edge signature). -/
noncomputable def edgeSeeds (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

@[simp] lemma mem_edgeSeeds (F : Finset (Sym2 V)) (v : V) :
    v ∈ edgeSeeds F ↔ ∃ e ∈ F, v ∈ e := by
  classical
  simp [edgeSeeds]

lemma card_edgeSeeds_le (F : Finset (Sym2 V)) : (edgeSeeds F).card ≤ 2 * F.card := by
  classical
  change (F.biUnion Sym2.toFinset).card ≤ 2 * F.card
  have h := Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (fun e _ => by
    rw [Sym2.card_toFinset]
    split_ifs <;> omega)
  simpa only [Nat.mul_comm] using h

lemma left_mem_edgeSeeds (F : Finset (Sym2 V)) {u v : V} (he : s(u, v) ∈ F) :
    u ∈ edgeSeeds F :=
  (mem_edgeSeeds F u).mpr ⟨s(u, v), he, by simp⟩

lemma right_mem_edgeSeeds (F : Finset (Sym2 V)) {u v : V} (he : s(u, v) ∈ F) :
    v ∈ edgeSeeds F :=
  (mem_edgeSeeds F v).mpr ⟨s(u, v), he, by simp⟩

/-- Both endpoints of every old signature edge have level zero.  No assumption
that the signature is minimum, or that its edges are defective, is needed. -/
lemma seedLevel_edge_endpoints (G : SimpleGraph V) (F : Finset (Sym2 V))
    {u v : V} (he : s(u, v) ∈ F) :
    seedLevel G (edgeSeeds F) u = 0 ∧ seedLevel G (edgeSeeds F) v = 0 :=
  ⟨seedLevel_eq_zero_of_mem G _ (left_mem_edgeSeeds F he),
    seedLevel_eq_zero_of_mem G _ (right_mem_edgeSeeds F he)⟩

lemma componentLevel_edge_endpoints (G : SimpleGraph V) (F : Finset (Sym2 V)) (R : ℕ)
    (C : (G.induce (near G (edgeSeeds F) R)).ConnectedComponent) {u v : C}
    (he : s(u.val.val, v.val.val) ∈ F) :
    componentLevel G (edgeSeeds F) R C u = 0 ∧
      componentLevel G (edgeSeeds F) R C v = 0 :=
  seedLevel_edge_endpoints G F he

/-- Radius bound depending only on the number of signature edges and `R`. -/
theorem nearComponent_edgeSeeds_radius_le (G : SimpleGraph V) (F : Finset (Sym2 V)) (R : ℕ)
    (C : (G.induce (near G (edgeSeeds F) R)).ConnectedComponent) :
    C.toSimpleGraph.radius ≤ (2 * F.card * (2 * R + 1) : ℕ) := by
  have hrad := nearComponent_radius_le_mul G (edgeSeeds F) R C
  have hb := Nat.mul_le_mul_right (2 * R + 1) (card_edgeSeeds_le F)
  exact hrad.trans (by exact_mod_cast hb)

end Erdos74Repair
