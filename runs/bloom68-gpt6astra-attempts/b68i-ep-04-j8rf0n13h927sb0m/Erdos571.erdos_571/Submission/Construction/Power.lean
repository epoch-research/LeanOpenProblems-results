import Submission.Basic

/-! # Elementary properties of ordinary rooted powers -/

open SimpleGraph

namespace Erdos571Proof

open Classical

variable {V W : Type*} {G : SimpleGraph V} {R : Finset V} {p : ℕ}

@[simp] theorem powerCopy_of_mem (i : Fin p) {v : V} (hv : v ∈ R) :
    powerCopy R i v = Sum.inl ⟨v, hv⟩ := by simp [powerCopy, PowerVertex, hv]

@[simp] theorem powerCopy_of_not_mem (i : Fin p) {v : V} (hv : v ∉ R) :
    powerCopy R i v = Sum.inr (i, ⟨v, hv⟩) := by simp [powerCopy, PowerVertex, hv]

/-- All copies of a root coincide. -/
theorem powerCopy_root_eq (i j : Fin p) {v : V} (hv : v ∈ R) :
    powerCopy R i v = powerCopy R j v := by simp [powerCopy, PowerVertex, hv]

/-- Equality of copied vertices remembers the copy number away from the roots. -/
theorem powerCopy_eq_iff (i j : Fin p) (v w : V) :
    powerCopy R i v = powerCopy R j w ↔ v = w ∧ (i = j ∨ v ∈ R) := by
  constructor
  · intro h
    have hvw : v = w := by simpa using congrArg (powerProjection R) h
    subst w
    refine ⟨rfl, ?_⟩
    by_cases hv : v ∈ R
    · exact Or.inr hv
    · exact Or.inl (by simpa [powerCopy, PowerVertex, hv] using h)
  · rintro ⟨rfl, rfl | hv⟩
    · rfl
    · exact powerCopy_root_eq i j hv

/-- A copy is a graph homomorphism into the ordinary rooted power. -/
noncomputable def powerCopyHom (G : SimpleGraph V) (R : Finset V) (i : Fin p) :
    G →g rootedPower G R p where
  toFun := powerCopy R i
  map_rel' := fun {v w} h => ⟨i, v, w, rfl, rfl, h⟩

/-- Forgetting the copy index is a graph homomorphism. -/
def powerProjectionHom (G : SimpleGraph V) (R : Finset V) (p : ℕ) :
    rootedPower G R p →g G where
  toFun := powerProjection R
  map_rel' := by
    rintro _ _ ⟨i, v, w, rfl, rfl, h⟩
    simpa using h

/-- A proper colouring pulls back to every rooted power. -/
noncomputable def rootedPowerColoring (c : G.Coloring (Fin 2)) (R : Finset V) (p : ℕ) :
    (rootedPower G R p).Coloring (Fin 2) :=
  c.comp (powerProjectionHom G R p)

/-- Ordinary rooted powers preserve bipartiteness, without independence assumptions. -/
theorem rootedPower_isBipartite (hG : G.IsBipartite) (R : Finset V) (p : ℕ) :
    (rootedPower G R p).IsBipartite := by
  obtain ⟨c⟩ := hG
  exact ⟨rootedPowerColoring c R p⟩

/-- Every vertex of a positive rooted power is in a copy. -/
theorem exists_powerCopy (hp : 0 < p) (v : PowerVertex R p) :
    ∃ i : Fin p, ∃ x : V, powerCopy R i x = v := by
  rcases v with v | ⟨i, v⟩
  · exact ⟨⟨0, hp⟩, v, powerCopy_of_mem _ v.property⟩
  · exact ⟨i, v, powerCopy_of_not_mem _ v.property⟩

/-- A positive power of a connected graph with a nonempty root set is connected. -/
theorem rootedPower_connected (hG : G.Connected) (hR : R.Nonempty) (hp : 0 < p) :
    (rootedPower G R p).Connected := by
  obtain ⟨r, hr⟩ := hR
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl ⟨r, hr⟩, ?_⟩
  intro v
  obtain ⟨i, x, rfl⟩ := exists_powerCopy hp v
  have h := (hG r x).map (powerCopyHom G R i)
  change (rootedPower G R p).Reachable (powerCopy R i r) (powerCopy R i x) at h
  rwa [powerCopy_of_mem i hr] at h

/-- The original root set as a finset in a rooted power. -/
noncomputable def powerRoots (R : Finset V) (p : ℕ) : Finset (PowerVertex R p) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

@[simp] theorem mem_powerRoots_left (r : {v // v ∈ R}) :
    Sum.inl r ∈ powerRoots R p := by
  exact Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩

@[simp] theorem not_mem_powerRoots_right (i : Fin p) (v : {v // v ∉ R}) :
    Sum.inr (i, v) ∉ powerRoots R p := by
  intro h
  obtain ⟨r, _, hr⟩ := Finset.mem_map.mp h
  cases hr

@[simp] theorem card_powerRoots (R : Finset V) (p : ℕ) :
    (powerRoots R p).card = R.card := by simp [powerRoots, PowerVertex]

/-- Independent roots remain independent in any ordinary rooted power. -/
theorem rootedPower_roots_independent (hR : G.IsIndepSet (R : Set V)) (p : ℕ) :
    (rootedPower G R p).IsIndepSet (powerRoots R p : Set (PowerVertex R p)) := by
  intro u hu v hv huv hadj
  obtain ⟨i, x, y, rfl, rfl, hxy⟩ := hadj
  change powerCopy R i x ∈ powerRoots R p at hu
  change powerCopy R i y ∈ powerRoots R p at hv
  have hx : x ∈ R := by
    by_contra hn
    exact not_mem_powerRoots_right i ⟨x, hn⟩ (by simpa only [powerCopy_of_not_mem i hn, PowerVertex] using hu)
  have hy : y ∈ R := by
    by_contra hn
    exact not_mem_powerRoots_right i ⟨y, hn⟩ (by simpa only [powerCopy_of_not_mem i hn, PowerVertex] using hv)
  exact hR hx hy hxy.ne hxy

/-- The power has precisely `p` times as many nonroot vertices. -/
theorem rootedPower_nonrootCount [Fintype V] (R : Finset V) (p : ℕ) :
    Fintype.card (PowerVertex R p) - (powerRoots R p).card =
      p * (Fintype.card V - R.card) := by
  rw [card_powerRoots]
  simp [PowerVertex, Fintype.card_subtype_compl]

section Family

variable {H : SimpleGraph W}

/-- A family of maps which agree on the roots descends to the ordinary rooted power. -/
noncomputable def powerFamilyMap (i₀ : Fin p) (f : Fin p → V → W) :
    PowerVertex R p → W
  | Sum.inl r => f i₀ r
  | Sum.inr (i, v) => f i v

@[simp] theorem powerFamilyMap_copy (i₀ : Fin p) (f : Fin p → V → W)
    (hroot : ∀ i j r, r ∈ R → f i r = f j r) (i : Fin p) (v : V) :
    powerFamilyMap i₀ f (powerCopy R i v) = f i v := by
  by_cases hv : v ∈ R
  · simpa [powerCopy, hv, powerFamilyMap] using hroot i₀ i v hv
  · simp [powerCopy, hv, powerFamilyMap]

/-- A separating family of homomorphisms gives an ordinary subgraph copy of a rooted power.
The separation hypothesis says that different copies intersect only in common roots. -/
noncomputable def rootedPowerCopyOfFamily (i₀ : Fin p) (f : Fin p → G →g H)
    (hroot : ∀ i j r, r ∈ R → f i r = f j r)
    (hsep : ∀ i j x y, f i x = f j y → x = y ∧ (i = j ∨ x ∈ R)) :
    SimpleGraph.Copy (rootedPower G R p) H where
  toHom := {
    toFun := powerFamilyMap i₀ (fun i => f i)
    map_rel' := by
      rintro _ _ ⟨i, x, y, rfl, rfl, h⟩
      simpa only [powerFamilyMap_copy i₀ (fun i => f i) hroot] using (f i).map_rel h }
  injective' := by
    rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩) h
    · have he := (hsep i₀ i₀ x y h).1
      exact congrArg Sum.inl (Subtype.ext he)
    · have he := (hsep i₀ j x y h).1
      exact False.elim (y.property (he ▸ x.property))
    · have he := (hsep i i₀ x y h).1
      exact False.elim (x.property (he.symm ▸ y.property))
    · obtain ⟨hxy, hij | hx⟩ := hsep i j x y h
      · exact congrArg Sum.inr (Prod.ext hij (Subtype.ext hxy))
      · exact False.elim (x.property hx)

end Family

end Erdos571Proof
