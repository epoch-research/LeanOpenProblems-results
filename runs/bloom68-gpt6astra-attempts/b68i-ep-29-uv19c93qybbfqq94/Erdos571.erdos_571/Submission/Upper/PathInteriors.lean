import Submission.Upper.WalkBounds
import Submission.Upper.Packing

/-!
# Contiguous segments, path interiors, and disjoint bundles

Segments are defined on the actual indexed paths. Splitting at a fixed
position is injective, which is the combinatorial reason admissible-path
collision counts multiply. Interior packing and bounded avoidance are
specialized from the finite packing lemmas.
-/

namespace Erdos571.Upper

open Finset Function

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

namespace FWalk

/-- The contiguous segment starting at position `a`, of length `b`. -/
def segment (p : FWalk G k) (a b : ℕ) (h : a + b ≤ k) : FWalk G b :=
  ⟨fun i => p.val ⟨a + i.val, by omega⟩, fun i => by
    have hi : a + i.val < k := by omega
    exact p.property ⟨a + i.val, hi⟩⟩

@[simp] theorem start_segment (p : FWalk G k) (a b : ℕ) (h : a + b ≤ k) :
    (p.segment a b h).start = p.val ⟨a, by omega⟩ := by rfl

@[simp] theorem finish_segment (p : FWalk G k) (a b : ℕ) (h : a + b ≤ k) :
    (p.segment a b h).finish = p.val ⟨a + b, by omega⟩ := rfl

/-- Prefix and suffix together determine the full vertex sequence. -/
theorem eq_of_segments (p q : FWalk G k) (i : ℕ) (hi : i ≤ k)
    (hp : p.segment 0 i (by omega) = q.segment 0 i (by omega))
    (hs : p.segment i (k - i) (by omega) = q.segment i (k - i) (by omega)) : p = q := by
  apply Subtype.ext
  funext j
  by_cases hj : j.val ≤ i
  · have he := congrFun (congrArg Subtype.val hp) (⟨j.val, by omega⟩ : Fin (i + 1))
    simpa [segment] using he
  · have hj' : i + (j.val - i) = j.val := by omega
    have he := congrFun (congrArg Subtype.val hs)
      (⟨j.val - i, by omega⟩ : Fin (k - i + 1))
    simpa [segment, hj'] using he

end FWalk

namespace FPath

/-- Every contiguous segment of an injective path is injective. -/
def segment (p : FPath G k) (a b : ℕ) (h : a + b ≤ k) : FPath G b :=
  ⟨p.val.segment a b h, by
    intro i j hij
    have he := p.property hij
    apply Fin.ext
    have := congrArg Fin.val he
    dsimp at this
    omega⟩

theorem eq_of_segments (p q : FPath G k) (i : ℕ) (hi : i ≤ k)
    (hp : p.segment 0 i (by omega) = q.segment 0 i (by omega))
    (hs : p.segment i (k - i) (by omega) = q.segment i (k - i) (by omega)) : p = q := by
  apply Subtype.ext
  exact FWalk.eq_of_segments p.val q.val i hi
    (congrArg Subtype.val hp) (congrArg Subtype.val hs)

/-- The internal vertices, excluding both endpoints. -/
noncomputable def interior (p : FPath G k) : Finset V := by
  classical
  exact (Ioo (0 : Fin (k + 1)) (Fin.last k)).image p.vertex

@[simp] theorem card_interior (p : FPath G k) : p.interior.card = k - 1 := by
  classical
  rw [interior, card_image_of_injective _ p.vertex_injective]
  simp

@[simp] theorem mem_interior_iff (p : FPath G k) (v : V) :
    v ∈ p.interior ↔ ∃ i : Fin (k + 1), 0 < i.val ∧ i.val < k ∧ p.vertex i = v := by
  classical
  simp only [interior, mem_image, mem_Ioo, Fin.lt_def, Fin.val_zero, Fin.val_last]
  aesop

theorem interior_nonempty (p : FPath G k) (hk : 2 ≤ k) : p.interior.Nonempty := by
  rw [← card_pos, card_interior]
  omega

/-- A chosen internal index in a positive-length path. -/
def innerIndex (k : ℕ) (i : Fin k) : Fin (k + 2) := ⟨i.val + 1, by omega⟩

theorem inner_mem (p : FPath G (k + 1)) (i : Fin k) :
    p.vertex (innerIndex k i) ∈ p.interior := by
  rw [mem_interior_iff]
  exact ⟨innerIndex k i, by simp [innerIndex], by dsimp [innerIndex]; omega, rfl⟩

/-- An internal vertex is different from the first vertex. -/
theorem start_not_mem_interior (p : FPath G k) : p.val.start ∉ p.interior := by
  rw [mem_interior_iff]
  rintro ⟨i, hi, _, he⟩
  have hz : i = 0 := p.property he
  subst i
  simp at hi

/-- An internal vertex is different from the last vertex. -/
theorem finish_not_mem_interior (p : FPath G k) : p.val.finish ∉ p.interior := by
  rw [mem_interior_iff]
  rintro ⟨i, _, hi, he⟩
  have hz : i = Fin.last k := p.property he
  subst i
  simp at hi

/-- Bounded segment choices multiply. This applies in particular when the two
proper segments of an admissible path are known to be good. -/
theorem card_le_mul_of_segments [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (s : Finset (FPath G k)) (i : ℕ) (hi : i ≤ k)
    (A : Finset (FPath G i)) (B : Finset (FPath G (k - i)))
    (hp : ∀ p ∈ s, p.segment 0 i (by omega) ∈ A)
    (hs : ∀ p ∈ s, p.segment i (k - i) (by omega) ∈ B) :
    s.card ≤ A.card * B.card := by
  classical
  let f : s → A × B := fun p =>
    (⟨p.val.segment 0 i (by omega), hp p.val p.property⟩,
     ⟨p.val.segment i (k - i) (by omega), hs p.val p.property⟩)
  have hf : Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply eq_of_segments p.val q.val i hi
    · exact congrArg (fun x : A × B => x.1.val) hpq
    · exact congrArg (fun x : A × B => x.2.val) hpq
  simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_le_of_injective f hf

/-- Bounded vertex multiplicity gives an internally disjoint subbundle. -/
theorem internally_disjoint_bundle [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (s : Finset (FPath G k)) (hk : 2 ≤ k) (M : ℕ)
    (hM : ∀ v, (s.filter (fun p => v ∈ p.interior)).card ≤ M) :
    ∃ t : Finset (FPath G k), t ⊆ s ∧
      (t : Set (FPath G k)).Pairwise (fun p q => Disjoint p.interior q.interior) ∧
      s.card ≤ ((k - 1) * M) * t.card := by
  classical
  exact bounded_support_packing s interior (k - 1) M
    (fun p _ => p.interior_nonempty hk) (fun p _ => le_of_eq p.card_interior) hM

/-- A disjoint path bundle larger than a forbidden set has an unblocked
interior. If the two endpoints also avoid the set, the whole path does. -/
theorem bundle_avoids [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (s : Finset (FPath G k)) (Z : Finset V)
    (hdisj : (s : Set (FPath G k)).Pairwise (fun p q => Disjoint p.interior q.interior))
    (hcard : Z.card < s.card) :
    ∃ p ∈ s, Disjoint p.interior Z := by
  classical
  exact exists_avoiding_of_disjoint s interior Z hdisj hcard

end FPath
end Erdos571.Upper
