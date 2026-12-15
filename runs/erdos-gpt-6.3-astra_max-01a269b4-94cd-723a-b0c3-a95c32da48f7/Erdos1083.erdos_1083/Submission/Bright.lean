import Submission.Null
/-! # Fixed frames and bounded coordinates -/
noncomputable section
namespace Erdos1083
open Module
variable {K I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Bounded on the ordinary real scale. -/
def StdBound (x : K) := ∃ n : ℕ, |x| ≤ n
variable {u v : K}

omit [IsStrictOrderedRing K] in
lemma StdBound.of_abs_le (hv : StdBound v) (h : |u| ≤ |v|) : StdBound u :=
  ⟨hv.choose,h.trans hv.choose_spec⟩
lemma StdBound.of_le (hv : StdBound v) (hu : 0 ≤ u) (h : u ≤ v) : StdBound u :=
  hv.of_abs_le (by rw [abs_of_nonneg hu]; exact h.trans (le_abs_self _))
omit [IsStrictOrderedRing K] in
lemma StdBound.neg (hu : StdBound u) : StdBound (-u) := hu.of_abs_le (abs_neg u).le
lemma StdBound.add (hu : StdBound u) (hv : StdBound v) : StdBound (u+v) :=
  ⟨hu.choose+hv.choose, by rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add hu.choose_spec hv.choose_spec)⟩
lemma StdBound.sub (hu : StdBound u) (hv : StdBound v) : StdBound (u-v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg
lemma StdBound.mul (hu : StdBound u) (hv : StdBound v) : StdBound (u*v) :=
  ⟨hu.choose*hv.choose, by rw [abs_mul,Nat.cast_mul]; exact mul_le_mul hu.choose_spec hv.choose_spec (abs_nonneg _) (Nat.cast_nonneg _)⟩
lemma StdBound.sq (hu : StdBound u) : StdBound (u^2) := by rw [pow_two]; exact hu.mul hu
lemma StdBound.of_sq (h : StdBound (u^2)) : StdBound u := by
  refine ⟨h.choose+1, ?_⟩
  have := (le_abs_self _).trans h.choose_spec
  rw [Nat.cast_add,Nat.cast_one]
  exact abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (u+1),sq_nonneg (u-1)])
lemma StdBound.nat (n : ℕ) : StdBound (n : K) := ⟨n, (abs_of_nonneg (Nat.cast_nonneg _)).le⟩
lemma StdBound.zero : StdBound (0 : K) := by simpa using StdBound.nat (K := K) 0
lemma StdBound.one : StdBound (1 : K) := by simpa using StdBound.nat (K := K) 1
lemma StdBound.sum {J : Type} (s : Finset J) {x : J → K} (h : ∀ i ∈ s, StdBound (x i)) :
    StdBound (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact StdBound.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Squares and standard approximation needed in the ordered-field argument. -/
structure Euclid (F : Subfield K) : Prop where
  root : ∀ x : K, 0 ≤ x → ∃ r : K, r^2 = x
  rootF : ∀ x ∈ F, 0 ≤ x → ∃ r ∈ F, r^2 = x
  approx : ∀ x : K, StdBound x → ∀ n : ℕ, ∃ t ∈ F, |x - t| < 1 / ((n : K) + 1)

variable [Fintype I]

/-- Positive and negative indices, expressed as upper bounds. -/
structure Bright (B : LinearMap.BilinForm K (I → K)) (W : Plane I K) (a c : ℕ) : Prop where
  dim : finrank K W = 2*a+c
  pos : ∀ P : Plane I K, P ≤ W → (∀ x ∈ P, x ≠ 0 → 0 < B x x) → finrank K P ≤ a
  neg : ∀ P : Plane I K, P ≤ W → (∀ x ∈ P, x ≠ 0 → B x x < 0) → finrank K P ≤ a+c

/-- Orthogonal decomposition into bounded signed lines and indefinite planes. -/
inductive Steps (F : Subfield K) (B : LinearMap.BilinForm K (I → K))
    (z : I → K) : Plane I K → Prop
  | nil : Steps F B z ⊥
  | one {W U : Plane I K} {e : I → K} : U ≤ W → finrank K W = finrank K U + 1 →
      e ∈ W → Over F e → e ∈ ann B U → (B e e = 1 ∨ B e e = -1) → StdBound (B z e) →
      Steps F B z U → Steps F B z W
  | pair {W U : Plane I K} {e f : I → K} : U ≤ W → finrank K W = finrank K U + 2 →
      e ∈ W → f ∈ W → Over F e → Over F f → e ∈ ann B U → f ∈ ann B U →
      B e e = 1 → B f f = -1 → B e f = 0 → StdBound ((B z e)^2 - (B z f)^2) →
      Steps F B z U → Steps F B z W

/-- Orthogonal frame over the small field. The unpaired part is negative. -/
structure Frame (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) (W : Plane I K)
    (z : I → K) (a c : ℕ) where
  e : Fin a → I → K
  f : Fin a → I → K
  g : Fin c → I → K
  em : ∀ i, e i ∈ W
  fm : ∀ i, f i ∈ W
  gm : ∀ i, g i ∈ W
  eo : ∀ i, Over F (e i)
  fo : ∀ i, Over F (f i)
  go : ∀ i, Over F (g i)
  ee : ∀ i j, B (e i) (e j) = if i = j then 1 else 0
  ff : ∀ i j, B (f i) (f j) = if i = j then -1 else 0
  gg : ∀ i j, B (g i) (g j) = if i = j then -1 else 0
  ef : ∀ i j, B (e i) (f j) = 0
  eg : ∀ i j, B (e i) (g j) = 0
  fg : ∀ i j, B (f i) (g j) = 0
  bound : ∀ i, StdBound ((B z (e i))^2 - (B z (f i))^2)
  tail : ∀ i, StdBound (B z (g i))

/-- Geometric input to the final null extension. -/
structure Patch (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) (W : Plane I K)
    (z w : I → K) (a : ℕ) where
  D : Plane I K
  M : Plane I K
  v : I → K
  p : I → K
  t : K
  defD : DefOver F D
  defM : DefOver F M
  dimD : finrank K D = 2*a+1
  dimM : finrank K M = a
  plus : ∃ P : Plane I K, P ≤ D ∧ finrank K P = a ∧ (∀ x ∈ P, x ≠ 0 → 0 < B x x)
  minus : ∃ P : Plane I K, P ≤ D ∧ finrank K P = a+1 ∧ (∀ x ∈ P, x ≠ 0 → B x x < 0)
  nd : D ⊓ ann B D = ⊥
  sub : D ≤ W
  le : M ≤ D
  iso : IsoPlane B M
  mem : v ∈ M
  param : Over F v
  nonzero : B w v ≠ 0
  atv : B p v = 0
  unit : p ∈ D
  neg : B p p < 0
  aux : z - t • w - p ∈ ann B D
end Erdos1083
