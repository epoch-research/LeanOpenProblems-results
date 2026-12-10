import Submission.E101.Additive.PivotRedraw

/-! # Outer circuit on named rows

The inner contract is linear, at the physical point only. `Parameters` supplies
`W_A,W_B`, the common generators (with `(G₄)₃=0`), and three defect coordinates;
`params` on D has private part `W_A+z W_B+t H`. Neither the contract nor gluing
assumes a path through the redraw. The second interface pulls back the local
image through *one* finite named drawing, and returns columns on the actual
representatives, not on the physical name labels.
-/
noncomputable section
namespace E101.Terminal.Packet
open Pivot Pivot.Role Filter Set Topology

/-- Coverage is for the two marked determinant rows per core cell; recovery
is on just one packet, comparing all 21 raw coordinates in the same gauge. -/
structure InnerExact (p : Point ℝ) : Prop where
  cover : (fderiv ℝ (incidences p) 0).ker ≤ (profiles p).range
  recover : ∀ r (a b : Raw), a 14 = b 14 →
    (matrix p (packet r)).mulVec a = (matrix p (packet r)).mulVec b → a = b

theorem innerExact {p : Point ℝ} (h : Regular p) : InnerExact p :=
  ⟨(physical_tangent_image h).le, fun r _ _ => packet_unique h r⟩

/-- Glue the parameters themselves, not just values at the intersection sites. -/
theorem fit_shared {I : Type} {p : I → Point ℝ} (exact : ∀ i, InnerExact (p i))
    {v : I → State} (rows : ∀ i, v i ∈ (fderiv ℝ (incidences (p i)) 0).ker)
    (same : Agrees p v) : ∃ a : compatible p, ∀ i, profiles (p i) (a.val i) = v i := by
  choose a ha using fun i => (exact i).cover (rows i)
  refine ⟨⟨a,?_⟩,ha⟩
  intro i j r hs
  apply (exact i).recover r (params (p i) r (a i)) (params (p j) r (a j)) rfl
  have h := same i j r hs
  rw [← ha, ← ha] at h
  change (matrix (p i) (packet r)).mulVec _ = (matrix (p j) (packet r)).mulVec _ at h
  rwa [← hs.packet] at h

/-- With the alphabet of `three_state_circuit`, the actual global tangent has
one generator tuple, zero physical `H` at **every** tile, and full-slot readings. -/
theorem glued_tangent {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {S : Finset ℝ}
    (zS : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S)
    {q : Values S} (hu : q (.inl none) ≠ 0) (exact : ∀ i, InnerExact (occurrence z q i))
    {v : Occ S → State} (rows : ∀ i, v i ∈ (fderiv ℝ (incidences (occurrence z q i)) 0).ker)
    (same : Agrees (occurrence z q) v) :
    ∃ (a : compatible (occurrence z q)) (G : Factor → Vec), ∀ i,
      profiles (occurrence z q i) (a.val i) = v i ∧ generator (a.val i) = G ∧
      (fun k => defect (occurrence z q i) k (a.val i)) = 0 := by
  obtain ⟨a,ha⟩ := fit_shared exact rows same
  refine ⟨a,generator (a.val (zeroTrip zS,zeroTrip zS,0)),fun i => ⟨ha i,?_,?_⟩⟩
  · funext f k; exact grid_common zS a _ (by revert f k; decide) i
  · have h := grid_pinned hz h1 hu zS symm kill a i
    funext k; fin_cases k <;> simp [defect,h.1,h.2.1,h.2.2]

/-- The model is equivariant under a common chart change. In particular one
can do the local analysis in the sampler's frame and the cap test in the
original lift. -/
theorem map_columns {I : Type} {p : I → Point ℝ} {Y : I → Banks}
    (h : HasColumns p Y) (L : Vec →ₗ[ℝ] Vec) :
    HasColumns p (fun i r j => L (Y i r j)) := by
  obtain ⟨G,U,glue,law,rep⟩ := h
  refine ⟨L ∘ G,fun i r => L (U i r),fun i j r hs => congrArg L (glue i j r hs),?_,?_⟩
  · intro i b; simp [law]
  · intro i r j; obtain ⟨a,ha,e⟩ := rep i r j
    exact ⟨a,ha,by simpa using congrArg L e⟩

abbrev Drawing (N : Role → Type*) := (r : Role) → N r → Vec

/-- An incidence condition on the three actual rays, with no scalar labels. -/
def OnLine (a b c : Vec) : Prop := ¬ LinearIndependent ℝ ![a,b,c]

/-- Simultaneous local representation at an arbitrary finite collection of
regular outer occurrences. `name` is a map into the original four banks;
`base` and `shared` are tests on *physical* assignments. After this, only
incidences on the *drawn names* are tested. Each outer occurrence has its
own model parameters (they need not match across occurrences). -/
theorem named_local_image {O : Type*} [Finite O] {S : Finset ℝ} {z : ℝ}
    (hz : z ≠ 0) (h1 : z ≠ 1) (zS : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S)
    (q : O → Values S) (good : ∀ o, MvPolynomial.eval (q o) (gridPoly z S) ≠ 0)
    {N : Role → Type*} (T : Drawing N) (L : Vec ≃ₗ[ℝ] Vec)
    (name : O → Occ S → (r : Role) → Slot r → N r)
    (base : ∀ o i r j, T r (name o i r j) = L (physical (occurrence z (q o) i) r j))
    (shared : ∀ o i i' r, Shared (occurrence z (q o) i) (occurrence z (q o) i') r →
      name o i r = name o i' r) :
    ∀ᶠ Y in 𝓝 T, ∀ o, (∀ i b c, OnLine (Y A (name o i A (slot A c))) (Y B (name o i B (slot B c)))
      (Y (out b) (name o i (out b) (slot (out b) c)))) →
      HasColumns (occurrence z (q o)) (fun i r j => Y r (name o i r j)) := by
  apply eventually_all.mpr; intro o
  let p := occurrence z (q o)
  let pull (Y : Drawing N) (i : Occ S) (r : Role) (j : Slot r) := L.symm (Y r (name o i r j))
  have ct : Continuous pull := by
    apply continuous_pi; intro i; apply continuous_pi; intro r; apply continuous_pi; intro j
    exact L.symm.toContinuousLinearEquiv.continuous.comp ((continuous_apply _).comp (continuous_apply r))
  have atBase : pull T = fun i => physical (p i) := by funext i r j; simp [pull,base,p]
  have near := redraw_local p (local_grid_image hz h1 zS symm kill (good o))
  filter_upwards [ct.continuousAt.tendsto (atBase ▸ near)] with Y hy
  intro rows
  have h := hy (fun i i' r hs j => ⟨1,one_ne_zero,by simp [pull,shared o i i' r hs]⟩) ?_
  · simpa [pull] using map_columns h L.toLinearMap
  intro i b c
  by_contra ne
  have li := Matrix.linearIndependent_rows_of_det_ne_zero ne
  apply rows i b c
  have hu := li.map' L.toLinearMap L.ker
  convert! hu using 1
  funext k; fin_cases k <;> exact (L.apply_symm_apply _).symm

end E101.Terminal.Packet
