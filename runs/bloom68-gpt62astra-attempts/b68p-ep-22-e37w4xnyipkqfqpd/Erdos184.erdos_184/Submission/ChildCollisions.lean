import Submission.Basic
import Submission.Random

/-! # Counting candidate collisions by both boundary degrees

An ordered triple `(x,y,z)` starts at an inside vertex, follows a residual
edge out, and follows a different residual edge back. Counting in this order
costs `|inside| D²` trials, regardless of the number of outside vertices.
The final certificate forgets the order of the two inside endpoints.
-/
namespace EG.Child
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- Trial indices for the same-label collision indicators. -/
def triples (E : Edges V) (U R : Finset V) : Finset (V × V × V) :=
  U.biUnion fun x => (nb E R x).biUnion fun y =>
    ((nb E U y).erase x).image fun z => (x,y,z)

private theorem endpoints_ne {E : Edges V} {U R : Finset V} (i : V × V × V)
    (hi : i ∈ triples E U R) : i.1 ≠ i.2.2 := by
  obtain ⟨x,_,h⟩ := mem_biUnion.mp hi
  obtain ⟨y,_,h⟩ := mem_biUnion.mp h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact (mem_erase.mp hz).1.symm

private theorem triple_mem {E : Edges V} {U R : Finset V} {x y z : V}
    (hx : x ∈ U) (hy : y ∈ R) (hz : z ∈ U) (hne : x ≠ z) (h₁ : s(y,x) ∈ E) (h₂ : s(y,z) ∈ E) :
    (x,y,z) ∈ triples E U R := by
  exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hy,Sym2.eq_swap ▸ h₁⟩,
    mem_image_of_mem _ (mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hz,h₂⟩⟩)⟩⟩

theorem triples_card (E : Edges V) (U R : Finset V) {D : ℕ}
    (hin : ∀ x ∈ U, (nb E R x).card ≤ D) (hout : ∀ y ∈ R, (nb E U y).card ≤ D) :
    (triples E U R).card ≤ U.card*D^2 := by
  let F (x y : V) := ((nb E U y).erase x).image fun z => (x,y,z)
  have inner (x) (hx : x ∈ U) : ((nb E R x).biUnion (F x)).card ≤ D^2 := calc
    _ ≤ ∑ y ∈ nb E R x, (F x y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ nb E R x, D := sum_le_sum fun y hy => card_image_le.trans <|
        card_erase_le.trans (hout y (mem_filter.mp hy).1)
    _ = (nb E R x).card*D := by simp
    _ ≤ _ := by simpa only [sq] using Nat.mul_le_mul_right D (hin x hx)
  calc (triples E U R).card ≤ ∑ x ∈ U, ((nb E R x).biUnion (F x)).card := card_biUnion_le
       _ ≤ ∑ _x ∈ U, D^2 := sum_le_sum inner
       _ = _ := by simp

/-- The cost that is controlled *jointly* with the bucket cut tests. -/
def clashes (E : Edges V) (U R : Finset V) {m : ℕ} (ω : V → Fin m) : Finset (V × V × V) :=
  (triples E U R).filter fun i => ω i.1 = ω i.2.2

theorem avg_clashes [Fintype V] (E : Edges V) (U R : Finset V) (m : ℕ) [NeZero m] :
    Random.avg (fun ω : V → Fin m => ((clashes E U R ω).card : ℝ)) = (triples E U R).card / (m:ℝ) :=
  Random.avg_collisions _ _ _ endpoints_ne

/-- The certificate consumed by `Lift.Setup.reduce_pairs`. Overcounting in
`clashes` (order of endpoints or same label in different children) is harmless. -/
def badPairs (E : Edges V) (U R : Finset V) {m : ℕ} (ω : V → Fin m) : Finset (V × Sym2 V) :=
  (clashes E U R ω).image fun i => (i.2.1,s(i.1,i.2.2))

theorem badPairs_card (E : Edges V) (U R : Finset V) {m : ℕ} (ω : V → Fin m) :
    (badPairs E U R ω).card ≤ (clashes E U R ω).card := card_image_le

theorem badPairs_hit {E : Edges V} {U R : Finset V} {m : ℕ} {ω : V → Fin m} {x y z : V}
    (hx : x ∈ U) (hy : y ∈ R) (hz : z ∈ U) (hne : x ≠ z) (h₁ : s(y,x) ∈ E) (h₂ : s(y,z) ∈ E)
    (same : ω x = ω z) : (y,s(x,z)) ∈ badPairs E U R ω :=
  mem_image_of_mem (fun i : V × V × V => (i.2.1,s(i.1,i.2.2)))
    (mem_filter.mpr ⟨triple_mem hx hy hz hne h₁ h₂,same⟩)

end
end EG.Child
