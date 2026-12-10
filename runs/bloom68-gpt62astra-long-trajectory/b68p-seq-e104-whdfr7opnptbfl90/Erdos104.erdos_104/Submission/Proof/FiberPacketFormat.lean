import Submission.Proof.FiberPacketRelabel

/-! # Finite signatures, with no padding by unused free vertices -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical

/-- Number of size signatures times a bound on the number of endpoint maps.
This overcounts even non-linear maps. -/
def formatPrice (n : ℕ) := ((n+1)^3*(n^2+1)) * ((n+1)^(n^2))^3

abbrev Size (n : ℕ) := (Role → Fin (n+1)) × Fin (n^2+1)
abbrev Vert {n : ℕ} (s : Size n) (r : Role) := Fin (s.1 r).val
abbrev Edge {n : ℕ} (s : Size n) := Fin s.2.val
abbrev Format (n : ℕ) := Σ s : Size n, Template (Vert s) (Edge s)

private theorem vertex_inj {V : Role → Type} {E : Type} : Function.Injective (Template.vertex (V := V) (E := E)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ eq; cases eq; rfl
private instance {V : Role → Type} {E : Type} [∀ r, Fintype (V r)] [Fintype E] : Fintype (Template V E) :=
  Fintype.ofInjective _ vertex_inj

theorem width_of_size {n : ℕ} (s : Size n) : Template.Width (V := Vert s) n := by
  intro r; rw [Fintype.card_fin]; exact Nat.le_of_lt_succ (s.1 r).isLt

theorem formats_le (n : ℕ) : Fintype.card (Format n) ≤ formatPrice n := by
  have maps (s : Size n) : Fintype.card (Template (Vert s) (Edge s)) ≤ ((n+1)^(n^2))^3 := by
    apply (Fintype.card_le_of_injective Template.vertex vertex_inj).trans
    rw [Fintype.card_pi]
    calc ∏ r : Role, Fintype.card (Edge s → Vert s r) ≤ ∏ _r : Role, (n+1)^(n^2) := by
           apply prod_le_prod'; intro r _; rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
           exact (Nat.pow_le_pow_left (s.1 r).isLt.le _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ s.2.isLt))
         _ = _ := by simp
  rw [Fintype.card_sigma]; simpa [formatPrice,Size,Fintype.card_fun] using
    univ.sum_le_card_nsmul _ _ (fun s _ ↦ maps s)

/-- Every abstract template can buy its exact arities without buying unused
labels, even if some of its roles are empty. -/
theorem exists_size {V : Role → Type} {E : Type} [∀ r, Fintype (V r)] [Fintype E] (T : Template V E)
    {n : ℕ} (width : Template.Width (V := V) n) :
    ∃ s : Size n, Nonempty ((r : Role) → V r ≃ Vert s r) ∧ Nonempty (E ≃ Edge s) := by
  have he : Fintype.card E ≤ n^2 := by
    apply (Fintype.card_le_of_injective _ (T.pair 0 1 (by decide))).trans
    rw [Fintype.card_prod,sq]; exact Nat.mul_le_mul (width 0) (width 1)
  let s : Size n := (fun r ↦ ⟨_,Nat.lt_succ_of_le (width r)⟩,⟨_,Nat.lt_succ_of_le he⟩)
  exact ⟨s,⟨fun _ ↦ Fintype.equivFin _⟩,⟨Fintype.equivFin _⟩⟩

end
end Audit104.FiberPacket
