import Submission.LatinDefs
import Submission.GapGroup

/-! # Raw Hamming distance for rounding permutation rows -/

namespace E713.Scale

open Finset

/-- The bi-invariant distance whose value is the raw number of disagreements, not its
proportion among the inputs. In particular this also works when `m = 0`. -/
noncomputable def rawHammingBiDist (m : ℕ) : BiDist (Equiv.Perm (Fin m)) where
  d u v := (err u v : ℝ)
  self u := by
    exact_mod_cast hammingDist_self (β := fun _ : Fin m ↦ Fin m) u
  symm u v := congrArg Nat.cast (hammingDist_comm (β := fun _ : Fin m ↦ Fin m) u v)
  triangle u v w := by
    exact_mod_cast hammingDist_triangle (β := fun _ : Fin m ↦ Fin m) u v w
  mul_left a u v := by
    exact congrArg Nat.cast (hammingDist_comp (γ := fun _ : Fin m ↦ Fin m)
      (β := fun _ : Fin m ↦ Fin m) (x := u) (y := v) (fun _ ↦ a) (fun _ ↦ a.injective))
  mul_right a u v := by
    apply congrArg Nat.cast
    apply card_equiv a
    intro x
    constructor <;> intro h <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩

@[simp] theorem rawHammingBiDist_d {m : ℕ} (u v : Equiv.Perm (Fin m)) :
    (rawHammingBiDist m).d u v = (err u v : ℝ) := rfl

/-- Two distinct rows disagree on the intersection of their active sets. Each active set
has size at least `(1-e)*m`, so their raw distance is at least `(1-2*e)*m`. -/
theorem DenseRows.err_separation {m : ℕ} {e : ℝ} (Q : DenseRows m e)
    {u v : Equiv.Perm (Fin m)} (hu : u ∈ Q.A) (hv : v ∈ Q.A) (hne : u ≠ v) :
    (1 - 2*e)*m ≤ (err u v : ℝ) := by
  have hi : (Q.act u ∩ Q.act v).card ≤ err u v := by
    apply card_le_card
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, fun h ↦ hne (Q.det hu hv hx₁ hx₂ h)⟩
  have hun : (Q.act u ∪ Q.act v).card ≤ m := by
    simpa using card_le_univ (Q.act u ∪ Q.act v)
  have hc : (Q.act u).card + (Q.act v).card ≤ err u v + m :=
    (card_inter_add_card_union _ _).symm.trans_le (Nat.add_le_add hi hun)
  have hr : ((Q.act u).card : ℝ) + (Q.act v).card ≤ (err u v : ℝ) + m := by exact_mod_cast hc
  linarith only [Q.full u hu, Q.full v hv, hr]

end E713.Scale
