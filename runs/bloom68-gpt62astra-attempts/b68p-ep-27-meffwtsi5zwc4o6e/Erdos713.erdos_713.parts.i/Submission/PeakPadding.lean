import Submission.PeakFlags

/-! The two padded line flags cannot have the same label: their correctly projected
padding ports would already overfill a single fibre. -/

namespace E713.Peak
open Gate Finset SimpleGraph
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

abbrev pad (i : Fin 2) (a : Fin (padding k)) : Port k := .inr (i,a)

open Classical in
def correctPads (e : Placement k F) (i : Fin 2) : Finset (Fin (padding k)) :=
  univ.filter fun a => proj e (port (pad i a)) = label e (padLine i)

theorem padding_le (e : Placement k F) (hk : 0 < k) (i : Fin 2) :
    padding k ≤ (correctPads e i).card + mu k := by
  classical
  let bad := univ.filter fun a : Fin (padding k) => proj e (port (pad i a)) ≠ label e (padLine i)
  have hc : (correctPads e i).card + bad.card = padding k := by
    simpa [correctPads,bad] using card_filter_add_card_filter_not (s := univ)
      (fun a : Fin (padding k) => proj e (port (pad i a)) = label e (padLine i))
  have hb : bad.card ≤ (wrongAt e (padLine i)).card := by
    apply card_le_card_of_injOn (pad i)
    · intro a ha
      exact mem_wrongAt.mpr ⟨(mem_filter.mp ha).2,rfl⟩
    · intro a _ b _ he
      exact congrArg Prod.snd (Sum.inr.inj he)
  have := wrongAt_le e hk (padLine i)
  omega

theorem pad_labels_ne (e : Placement k F) (hk : 0 < k) : label e 6 ≠ label e 7 := by
  classical
  intro h
  let a : (correctPads e 0 ⊕ correctPads e 1) → Vertex k :=
    Sum.elim (fun x => port (pad 0 x.val)) (fun x => port (pad 1 x.val))
  have hinj : Function.Injective a := by
    rintro (x|x) (y|y) he <;> simp [a,port,pad] at he ⊢ <;> exact he
  have hp (x : correctPads e 0 ⊕ correctPads e 1) : proj e (a x) = label e 6 := by
    cases x with
    | inl x => exact (mem_filter.mp x.prop).2
    | inr y => exact ((mem_filter.mp y.prop).2 : _ = label e (padLine 1)).trans h.symm
  have hc := vertex_capacity e a hinj hp
  simp only [Fintype.card_sum,Fintype.card_coe] at hc
  change (correctPads e 0).card + (correctPads e 1).card ≤ r k at hc
  have h0 := padding_le e hk 0
  have h1 := padding_le e hk 1
  have hh : 2 * padding k ≤ r k + 2 * mu k := by omega
  dsimp [padding, r] at hh
  omega

end
end E713.Peak
