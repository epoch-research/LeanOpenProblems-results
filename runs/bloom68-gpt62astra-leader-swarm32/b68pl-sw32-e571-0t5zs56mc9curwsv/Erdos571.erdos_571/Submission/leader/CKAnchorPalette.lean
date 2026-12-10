import Submission.ColorPacking

/-! # Fix two anchors while separating all vertex roles of a length-`l+3` path -/

namespace Erdos571.CK

open Fintype Finset Function
open scoped Classical

theorem extract_anchor_palette {l : ℕ} {V : Type*} [Fintype V]
    (S : Finset (Fin (l + 4) → V)) (hS : S.Nonempty) (hinj : ∀ w ∈ S, Injective w) :
    ∃ x y : V, ∃ c : V → Fin (l+4), ∃ P : Finset (Fin (l+4) → V),
      P ⊆ S ∧ P.Nonempty ∧ x ≠ y ∧
        (∀ w ∈ P, w 0 = x ∧ w (Fin.last (l + 3)) = y ∧ ∀ i, c (w i) = i) ∧
        S.card ≤ Fintype.card V ^ 2 * (l + 4) ^ (l + 4) * P.card := by
  classical
  obtain ⟨w₀,hw₀⟩ := hS
  let : Nonempty V := ⟨w₀ 0⟩
  let e (w : Fin (l + 4) → V) : Fin (l + 4) ↪ V :=
    if h : w ∈ S then ⟨w, hinj w h⟩ else ⟨w₀, hinj _ hw₀⟩
  obtain ⟨c,hc⟩ := PathPacking.role_coloring S e
  let T := S.filter fun w => ∀ i, c (w i) = i
  have hT : S.card ≤ (l + 4) ^ (l + 4) * T.card := by
    convert hc using 1
    congr 1
    · simp
    congr 1
    ext w
    by_cases hw : w ∈ S <;> simp [T, hw, e]
  let ends (w : Fin (l + 4) → V) := (w 0, w (Fin.last (l + 3)))
  let fiber (a : V × V) := T.filter fun w => ends w = a
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image (univ : Finset (V × V))
    (fun a => (fiber a).card) Finset.univ_nonempty
  have hf : T.card ≤ Fintype.card V ^ 2 * (fiber a).card := calc
    T.card = ∑ i, (fiber i).card := by simp [fiber, Finset.sum_card_fiberwise_eq_card_filter]
    _ ≤ ∑ _ : V × V, (fiber a).card := Finset.sum_le_sum ha
    _ = _ := by simp [sq]
  have hbnd := calc
    S.card ≤ (l + 4) ^ (l + 4) * (Fintype.card V ^ 2 * (fiber a).card) := by
      exact hT.trans (Nat.mul_le_mul_left _ hf)
    _ = Fintype.card V ^ 2 * (l + 4) ^ (l + 4) * (fiber a).card := by ac_rfl
  have hp : (fiber a).Nonempty := by
    by_contra! h
    rw [h] at hbnd
    simp at hbnd
    simp [hbnd] at hw₀
  have hs' {p} (hp : p ∈ fiber a) := Finset.mem_filter.mp hp
  have hcore {w : Fin (l+4) → V} (hw : w ∈ fiber a) :
      w ∈ S ∧ w 0 = a.1 ∧ w (Fin.last (l+3)) = a.2 ∧ ∀i, c (w i) = i := by
    have h := Finset.mem_filter.mp (hs' hw).1
    exact ⟨h.1, congrArg Prod.fst (hs' hw).2, congrArg Prod.snd (hs' hw).2, h.2⟩
  refine ⟨a.1, a.2, c, fiber a, fun i hi => (hcore hi).1, hp, ?_, fun _ h => (hcore h).2, hbnd⟩
  obtain ⟨w,hw⟩ := hp
  obtain ⟨hwS,hleft,hright,-⟩ := hcore hw
  rw [← hleft, ← hright]
  exact (hinj w hwS).ne (by intro h; have := congrArg Fin.val h; simp at this)

end Erdos571.CK
