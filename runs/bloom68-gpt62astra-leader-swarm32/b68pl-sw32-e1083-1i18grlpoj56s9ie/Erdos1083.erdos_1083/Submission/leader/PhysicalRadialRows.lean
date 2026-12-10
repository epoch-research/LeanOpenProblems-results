import Submission.PhysicalRows
import Submission.PhysicalRadialMarginal

/-! # Dense E³ and S³ rows with affordable selectors on unit directions

Bad pins have empty rows. At every good pin, take exactly the projective-pivot
and rich-carrier exclusions, so one retained set works for density, direction
fibers, and polynomial tests over all hereditary families of its edges.
-/

noncomputable section
open Finset
open scoped Classical
namespace Erdos1083.PhysicalRadialRows
open SphericalCoordinates PhysicalRows AngularFieldRank PlaneRadialMarginal

variable {X ι L : Type*} [Field L]

private theorem mem_row {Q : Finset X} {S : Finset (X × X)} {p x : X} :
    x ∈ row Q S p ↔ x ∈ Q ∧ (p,x) ∈ S := by simp [row]

/-- The only pin-dependent exclusion needed after constructing a good pin set. -/
def pivotZero (Q : Finset X) (z : X → Fin 3 → L) (p : X) : Finset X :=
  Q.filter fun q => (z q-z p) 0 = 0

/-- Properties of the same directed graph with ordinary physical unit directions,
including tests at pins outside the good set, where no edge has been retained. -/
structure Tested {d : ℕ} (Q : Finset (E d)) (S : Finset (E d × E d))
    (dir : E d → E d → E d) (D : ℕ) : Prop where
  subset : S ⊆ Q.offDiag
  dense : Q.card^2 ≤ 4*S.card
  fibers : ∀ p u, fiber Q S p (dir p) u ≤ 100000000
  tests : ∀ p, Marginal (fun a : row Q S p => (dir p a).ofLp) D

/-- Apply the selected marginal to an arbitrary endpoint family of matched
labels, with no need to count repeated coordinates. -/
theorem Tested.family {d D : ℕ} {Q : Finset (E d)} {S : Finset (E d × E d)}
    {dir : E d → E d → E d} (h : Tested Q S dir D) (p : E d) (q : ι → E d)
    (hq : ∀ i, (p,q i) ∈ S) : Marginal (fun i => (dir p (q i)).ofLp) D := by
  let w (i : ι) : row Q S p := ⟨q i,mem_row.mpr ⟨(mem_offDiag.mp (h.subset (hq i))).2.1,hq i⟩⟩
  intro i
  obtain ⟨f,hD,h1,h0⟩ := h.tests p (w i)
  exact ⟨f,hD,h1,fun j => h0 (w j)⟩

/-- Uniform physical row fiber estimate, including any smaller carrier of
possible source endpoints. -/
theorem Tested.fiber_on {d D : ℕ} {Q : Finset (E d)} {S : Finset (E d × E d)}
    {dir : E d → E d → E d} (h : Tested Q S dir D) {p : E d} (B : Finset (E d))
    (hB : ∀ x ∈ B, (p,x) ∈ S) (u : E d) :
    (B.filter fun x => dir p x = u).card ≤ 100000000 := by
  refine (card_le_card ?_).trans (h.fibers p u)
  intro x hx
  obtain ⟨hx,hxu⟩ := mem_filter.mp hx
  have hs := hB x hx
  simp only [mem_filter, mem_row]
  exact ⟨⟨(mem_offDiag.mp (h.subset hs)).2.1,hs⟩,hxu⟩

private theorem row_test {d : ℕ} {Q G : Finset (E d)} {B D : ℕ}
    (z : E d → Fin 3 → L) (hG : G ⊆ Q) (hcap : ∀ p ∈ G, Cap Q (fun q => z q - z p) B)
    (dir : E d → E d → E d) (discard : Finset (E d × E d))
    (Dgood : 16*(B+1)+1 ≤ D)
    (test : ∀ p ∈ Q, ∀ R : Finset (E d), (∀ x ∈ R,x∈Q) → (∀ x ∈ R, (z x-z p) 0 ≠ 0) →
      Cap Q (fun q => z q-z p) B → Marginal (fun a : R => (dir p a).ofLp) (16*(B+1)+1))
    (p : E d) : Marginal (fun a : row Q (kept Q G discard (pivotZero Q z)) p => (dir p a).ofLp) D := by
  let R := row Q (kept Q G discard (pivotZero Q z)) p
  have hs {q} (hq : q∈R) := mem_kept.mp (mem_row.mp hq).2
  intro i
  have hg := (hs i.2).2.1
  have hf : Marginal (fun a : R => (dir p a).ofLp) (16*(B+1)+1) :=
    test p (hG hg) R (fun x hx => (hs hx).1.2.1) (fun x hx he => (hs hx).2.2.2 <| mem_filter.mpr ⟨(hs hx).1.2.1,he⟩) (hcap p hg)
  obtain ⟨f,hdeg,h1,h0⟩ := hf i
  exact ⟨f,hdeg.trans Dgood,h1,h0⟩

/-- From the good-pin and pivot-packet output on the same physical E³ cloud,
construct a dense directed graph with all its unit tests at the given degree. -/
theorem euclidean (ρ : ℝ →+* L) (Q G : Finset (E 3)) (hG : G ⊆ Q)
    (hGbig : Q.card ≤ 2*G.card) (hn : 256*(distinctDistances Q+1) ≤ Q.card)
    (hpiv : ∀ p ∈ G, (pivotZero Q (fun x => ρ ∘ x.ofLp) p).card*8 ≤ Q.card)
    {B D : ℕ} (hcap : ∀ p ∈ G, Cap Q (fun q => (ρ ∘ q.ofLp) - (ρ ∘ p.ofLp)) B)
    (hD : 16*(B+1)+1 ≤ D) :
    ∃ S, Tested Q S (fun p q => unitVec (q-p)) D := by
  let z (p : E 3) := ρ ∘ p.ofLp
  let ex := pivotZero Q z
  let t : ℕ := 100000000
  let disc := RichLinePrune.discarded Q t
  refine ⟨kept Q G disc ex,kept_subset ..,affine_dense Q G ex hG hGbig (le_refl t) hn hpiv,
    affine_fibers Q G ex t, row_test z hG hcap (fun p q => unitVec (q-p)) disc hD ?_⟩
  intro p _ R hQ ho hc
  exact PhysicalRadialMarginal.euclidean_kept ρ p hc (fun q : R => q.val) (fun q => hQ _ q.2)
    (fun q => ho _ q.2)

/-- The spherical version gives the directions of `SphericalAngular` on S³,
not the 3-coordinate displacements used to count incidences. -/
theorem spherical (ρ : ℝ →+* L) (Q G : Finset (E 4)) (hu : UnitCloud Q)
    (ha : NoAntipodes Q) (R : Frame 3) (hR : Good R Q) (hG : G ⊆ Q)
    (hGbig : Q.card ≤ 2*G.card) (hn : 256*(distinctDistances Q+1) ≤ Q.card)
    (hpiv : ∀ p ∈ G, (pivotZero Q (fun x => ρ ∘ site R x) p).card*8 ≤ Q.card)
    {B D : ℕ} (hcap : ∀ p ∈ G, Cap Q (fun q => (ρ ∘ site R q) - (ρ ∘ site R p)) B)
    (hD : 16*(B+1)+1 ≤ D) :
    ∃ S, Tested Q S radial D := by
  let z (p : E 4) := ρ ∘ site R p
  let ex := pivotZero Q z
  let t : ℕ := 100000000
  let disc := ProjectivePrune.prDiscarded Q t
  refine ⟨kept Q G disc ex,kept_subset ..,spherical_dense Q G hu ha ex hG hGbig (le_refl t) hn hpiv,
    spherical_fibers Q G ex t, row_test z hG hcap (radial (d:=3)) disc hD ?_⟩
  intro p hp V hQ ho hc
  exact PhysicalRadialMarginal.spherical_kept ρ hu ha hR hp hc (fun q : V => q.val) (fun q => hQ _ q.2)
    (fun q => ho _ q.2)

end Erdos1083.PhysicalRadialRows
