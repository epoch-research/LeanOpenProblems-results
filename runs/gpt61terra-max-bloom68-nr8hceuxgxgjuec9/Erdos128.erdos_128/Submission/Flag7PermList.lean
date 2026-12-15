import Submission.Flag7EffectiveBlocks

set_option Elab.async false

/-!
# A transparent list of all seven-position orderings

`List.permutations'` supplies the computational enumeration; the following
proofs establish a bijection to `Equiv.Perm (Fin 7)` and preserve the sum.
Nothing about the list or its order is assumed from an external program.
-/
namespace FiniteFlagAlgebra.Flag7PermList

open Finset FiniteFlagAlgebra.Flag7EffectiveBlocks
open scoped BigOperators
set_option linter.unnecessarySimpa false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The full list of all 7! orderings of the seven labeled positions. -/
def orders : List (List (Fin 7)) := (List.finRange 7).permutations'

/-- Read an ordering as a function. The default is unused for full orderings. -/
def orderPos (L : List (Fin 7)) (i : Fin 7) : Fin 7 := (L[i.val]?).getD 0

/-- The ordered list of images of a permutation. -/
def orderOf (σ : Equiv.Perm (Fin 7)) : List (Fin 7) := List.ofFn σ

theorem orders_nodup : orders.Nodup :=
  (List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_finRange 7))

theorem orderOf_mem (σ : Equiv.Perm (Fin 7)) : orderOf σ ∈ orders := by
  rw [orders, List.mem_permutations', orderOf, List.ofFn_eq_map]
  exact σ.map_finRange_perm

@[simp] theorem orderPos_orderOf (σ : Equiv.Perm (Fin 7)) (i : Fin 7) :
    orderPos (orderOf σ) i = σ i := by
  unfold orderPos orderOf
  have hi : i.val < (List.ofFn σ).length := by simpa using i.isLt
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

theorem orderOf_injective : Function.Injective orderOf := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hh := congrArg (fun L => orderPos L i) h
  simpa only [orderPos_orderOf] using hh

/-- Every list in the enumeration comes from a genuine permutation. -/
theorem orderOf_surjective (L : List (Fin 7)) (hL : L ∈ orders) :
    ∃ σ : Equiv.Perm (Fin 7), orderOf σ = L := by
  have hp : L.Perm (List.finRange 7) := List.mem_permutations'.mp hL
  have hlen : L.length = 7 := by simpa using hp.length_eq
  have hnd : L.Nodup := hp.nodup_iff.mpr (List.nodup_finRange 7)
  have hpos (i : Fin 7) : orderPos L i = L[i.val]'(by simpa [hlen] using i.isLt) := by
    unfold orderPos
    rw [List.getElem?_eq_getElem, Option.getD_some]
  have hinj : Function.Injective (orderPos L) := by
    intro i j hij
    rw [hpos, hpos] at hij
    apply Fin.ext
    exact hnd.getElem_inj_iff.mp hij
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective (orderPos L)
    (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, ?_⟩
  apply List.ext_getElem
  · simp [orderOf, hlen]
  · intro i h₁ h₂
    have hi : i < 7 := by simpa [orderOf] using h₁
    simp only [orderOf, List.getElem_ofFn]
    change orderPos L ⟨i, hi⟩ = L[i]
    exact hpos ⟨i, hi⟩

/-- Reindex a permutation sum by a computable permutation list. -/
theorem sum_orders {M : Type*} [AddCommMonoid M] (f : (Fin 7 → Fin 7) → M) :
    (∑ σ : Equiv.Perm (Fin 7), f σ) =
      (orders.map (fun L => f (orderPos L))).sum := by
  calc
    (∑ σ : Equiv.Perm (Fin 7), f σ) =
        ∑ L ∈ orders.toFinset, f (orderPos L) := by
      apply Finset.sum_bij (fun σ _ => orderOf σ)
      · intro σ hσ
        simpa using orderOf_mem σ
      · intro σ hσ τ hτ he
        exact orderOf_injective he
      · intro L hL
        obtain ⟨σ, hσ⟩ := orderOf_surjective L (List.mem_toFinset.mp hL)
        exact ⟨σ, Finset.mem_univ _, hσ⟩
      · intro σ hσ
        have hh : orderPos (orderOf σ) = (σ : Fin 7 → Fin 7) := funext (orderPos_orderOf σ)
        rw [hh]
    _ = (orders.map (fun L => f (orderPos L))).sum :=
      List.sum_toFinset _ orders_nodup

end FiniteFlagAlgebra.Flag7PermList
