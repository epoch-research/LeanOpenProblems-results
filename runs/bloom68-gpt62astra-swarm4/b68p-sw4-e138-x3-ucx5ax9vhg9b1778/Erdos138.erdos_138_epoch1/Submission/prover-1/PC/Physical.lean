import Submission.PC.Chart
import Submission.PC.Bounds

/-! # The finite family of fitting, positive-step integer progressions -/

namespace PC
open Finset

def Physical (k N : ℕ) := {e : Fin N × Fin N // 0<e.2.val ∧ e.1.val+(k-1)*e.2.val<N}
instance (k N : ℕ) : Fintype (Physical k N) := inferInstanceAs (Fintype (Subtype _))

abbrev labelSize (B R t : ℕ) := t*R^t*B+1

def physTerm {k N : ℕ} (e : Physical k N) (j : Fin k) := e.val.1.val+j.val*e.val.2.val

def readLabel (B R t x : ℕ) : Fin (labelSize B R t) :=
  ⟨min (hash B R t x) (t*R^t*B), Nat.lt_succ_of_le (min_le_right ..)⟩

def readNorm (B t x : ℕ) : Fin (t*B^2+1) :=
  ⟨min (energy B t x) (t*B^2), Nat.lt_succ_of_le (min_le_right ..)⟩

theorem physCard (k N : ℕ) : Fintype.card (Physical k N) ≤ N^2 := by
  have h := Fintype.card_le_of_injective (fun e : Physical k N => e.val) Subtype.val_injective
  simpa only [Fintype.card_prod, Fintype.card_fin,sq] using h

/-- The possible low words paired with a positive physical curvature. -/
theorem physical_dictionary {B R t k : ℕ} (hB : 0<B) (hR : 0<R) (hk : 0<k)
    (M : Physical k (B^t) → Fin (t*B^2+1)) (hM : ∀ e, 0 < (M e).val) :
    ∃ D : Finset ((Fin k → Fin (labelSize B R t)) × Fin (t*B^2+1)),
      D.card ≤ (t*R^t*B+1)^2 * ((2*k+1)^3)^t * (t*B^2+1) ∧
      (∀ u ∈ D, 0 < u.2.val) ∧ ∀ e, (fun j => readLabel B R t (physTerm e j), M e) ∈ D := by
  classical
  obtain ⟨words,hwcard,hw⟩ := hash_dictionary (t:=t) hB hR hk
  let bounded (w : Fin k → ℕ) (j : Fin k) : Fin (labelSize B R t) :=
    ⟨min (w j) (t*R^t*B), Nat.lt_succ_of_le (min_le_right ..)⟩
  let D := ((words.image bounded) ×ˢ (univ : Finset (Fin (t*B^2+1)))).filter fun e => 0 < e.2.val
  refine ⟨D,?_,fun _ hu => (mem_filter.mp hu).2,fun e => ?_⟩
  · apply (card_filter_le ..).trans
    rw [card_product,card_univ,Fintype.card_fin];gcongr
    exact card_image_le.trans hwcard
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨_, hw _ _ e.2.2, rfl⟩, mem_univ _⟩, hM e⟩

/-- Pull one fixed assignment to the entire ordinary interval; no choice of coloring per AP. -/
theorem avoid_of_physical {k N : ℕ} (hk : 1<k) (F : ℕ → Bool)
    (hf : ∀ (e : Physical k N) (shade : Bool), ∃ j : Fin k, F (physTerm e j) ≠ shade) : Avoid k N := by
  refine ⟨F,fun a d hd ha shade => ?_⟩
  have h1 : d ≤ (k-1)*d := Nat.le_mul_of_pos_left d (by omega)
  exact hf ⟨(⟨a,by omega⟩,⟨d,by omega⟩),hd,ha⟩ shade
end PC
