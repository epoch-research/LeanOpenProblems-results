import Submission.Trace
import Submission.Keys

/-! # Joint rotation tags and their counting bounds

A tag records uniform-grid observations at each probe and a cut-collar observation
in each final coordinate. The bounds here count **ordered traces**, rather than
all colorings of the tag space.
-/

namespace E138

abbrev JointTag (G D : ℕ) := ((Fin G × Fin D) → Finset ℝ) × (Fin D → Finset ℝ)

noncomputable def jointTag (M D G H : ℕ) (P : Fin G → ℕ) (C : Finset ℝ) (n : ℕ) :
    JointTag G D :=
  (fun p => cutTag (uniformGrid H) (phase M p.2 n / (P p.1 : ℝ)),
   fun j => cutTag C (phase M j n))

def scalarBound (J l : ℕ) : ℕ := ((J + 1) * (l + 1) ^ 2) ^ 2

def tagBound (G D H J l : ℕ) : ℕ :=
  (scalarBound H l) ^ (G * D) * (scalarBound J l) ^ D

def repairBound (M D G H J k : ℕ) : ℕ :=
  tagBound G D H J k * (scalarBound (4*k) k) ^ D * (2 * (8*D*M^2 + 1) * (k+1)^3)^3

end E138
