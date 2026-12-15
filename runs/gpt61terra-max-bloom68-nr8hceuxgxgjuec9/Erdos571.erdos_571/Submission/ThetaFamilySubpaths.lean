import Submission.ThetaFamilyUpperPacking

/-!
# Factoring path multiplicities at an internal vertex

A whole labelled path is determined by its prefix and suffix at any fixed
internal position.  Together with the theta-free packing lemma this bounds
the number of full paths with fixed endpoints in terms of explicit prefix
and suffix multiplicity bounds.  The bounds are explicit hypotheses of this
lemma; the general theta extremal theorem is established separately.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamily

/-- The prefix ending at internal position `i+1`. -/
def pathPrefix {V : Type*} (k : ℕ) (hk : 2 ≤ k) (i : Fin (k-1))
    (f : Fin (k+1) → V) : Fin (i.val+2) → V :=
  fun j => f ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- The suffix starting at internal position `i+1`. -/
def pathSuffix {V : Type*} (k : ℕ) (hk : 2 ≤ k) (i : Fin (k-1))
    (f : Fin (k+1) → V) : Fin (k-(i.val+1)+1) → V :=
  fun j => f ⟨i.val+1+j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- A path function is completely determined by these two restrictions. -/
theorem pathPrefixSuffix_injective {V : Type*} (k : ℕ) (hk : 2 ≤ k)
    (i : Fin (k-1)) :
    Function.Injective (fun f : Fin (k+1) → V => (pathPrefix k hk i f, pathSuffix k hk i f)) := by
  intro f g h
  funext u
  by_cases hu : u.val ≤ i.val+1
  · let j : Fin (i.val+2) := ⟨u.val, by omega⟩
    have he := congrFun (congrArg Prod.fst h) j
    have hj : (⟨j.val, by have := i.isLt; have := j.isLt; omega⟩ : Fin (k+1)) = u := by
      apply Fin.ext
      rfl
    change f ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩ =
      g ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩ at he
    simpa only [hj] using he
  · let j : Fin (k-(i.val+1)+1) := ⟨u.val-(i.val+1), by
      have := i.isLt
      have := u.isLt
      omega⟩
    have he := congrFun (congrArg Prod.snd h) j
    have hj : (⟨i.val+1+j.val, by have := i.isLt; have := j.isLt; omega⟩ : Fin (k+1)) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    change f ⟨i.val+1+j.val, by have := i.isLt; have := j.isLt; omega⟩ =
      g ⟨i.val+1+j.val, by have := i.isLt; have := j.isLt; omega⟩ at he
    simpa only [hj] using he

/-- At a specified position and vertex, the number of whole paths is at
most the product of the numbers of possible prefixes and suffixes. -/
theorem card_paths_at_position_le_prefix_mul_suffix {V : Type*} [DecidableEq V]
    (k : ℕ) (hk : 2 ≤ k) (F : Finset (Fin (k+1) → V))
    (i : Fin (k-1)) (v : V) :
    (F.filter fun f => f (innerPosition k hk i) = v).card ≤
      ((F.filter fun f => f (innerPosition k hk i) = v).image (pathPrefix k hk i)).card *
      ((F.filter fun f => f (innerPosition k hk i) = v).image (pathSuffix k hk i)).card := by
  classical
  let S := F.filter fun f => f (innerPosition k hk i) = v
  let A := S.image (pathPrefix k hk i)
  let B := S.image (pathSuffix k hk i)
  let pair := fun f : Fin (k+1) → V => (pathPrefix k hk i f, pathSuffix k hk i f)
  have hsub : S.image pair ⊆ A ×ˢ B := by
    intro q hq
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨f, hf, rfl⟩,
      Finset.mem_image.mpr ⟨f, hf, rfl⟩⟩
  calc
    S.card = (S.image pair).card := (Finset.card_image_of_injective _
      (pathPrefixSuffix_injective k hk i)).symm
    _ ≤ (A ×ˢ B).card := Finset.card_le_card hsub
    _ = A.card * B.card := Finset.card_product _ _

/-- A general endpoint-fiber bound from bounded prefix/suffix multiplicity,
valid for all lengths and all theta-free graphs. -/
theorem theta_free_rooted_paths_le_of_subpath_bounds {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f) (A B : ℕ)
    (hprefix : ∀ (v : V) (i : Fin (k-1)),
      ((F.filter fun f => f (innerPosition k hk i) = v).image (pathPrefix k hk i)).card ≤ A)
    (hsuffix : ∀ (v : V) (i : Fin (k-1)),
      ((F.filter fun f => f (innerPosition k hk i) = v).image (pathSuffix k hk i)).card ≤ B) :
    F.card ≤ (p-1)*(k-1)*((k-1)*(A*B)) := by
  apply theta_free_rooted_paths_le_of_position_bound G k hk p hp hfree x y F hdata (A*B)
  intro v i
  exact (card_paths_at_position_le_prefix_mul_suffix k hk F i v).trans
    (Nat.mul_le_mul (hprefix v i) (hsuffix v i))

end E571ThetaFamily
