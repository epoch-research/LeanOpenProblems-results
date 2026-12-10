import Submission.Upper.MoveGap

/-! The original and physical indices of every newly hot long link. -/

namespace Erdos571.Hub.Mark.Transition
open Finset
variable {h k : ℕ} {a : Hubs h → ℕ} {M C : Finset (Hubs h)} {B : Interval h}

def relink (B : Interval h) (C : Finset (Hubs h)) : Link a → Link a
  | .inl e => .inl e
  | .inr t => if t.1 ∈ C then B.termWire t else .inr t

/-- Forget the credits but retain the nominal index of a represented link. -/
def rawLink (B : Interval h) : B.Long a → Link a := Sum.elim (.inl <| B.coreEdge ·) (.inr ·.val)

/-- The actual long link for a newly hot line exists even if the chosen hubs
are disconnected. Only the marked-neighbor condition at the cuts is needed. -/
theorem new_link (g : Gap M B) (sub : C ⊆ B.inside) (l : Link a)
    (hn : hot (M ∪ C) l) (ho : ¬hot M l) :
    ∃ w : B.Long a, rawLink B w = l ∧ relink B C l = B.wire w ∧ B.incident (C.image (hub (a:=a) (k:=k))) w := by
  rcases l with e|t
  · change e.castSucc ∈ M ∪ C ∨ e.succ ∈ M ∪ C at hn
    have h₀ : e.castSucc ∉ M := fun hm ↦ ho (Or.inl hm)
    have h₁ : e.succ ∉ M := fun hm ↦ ho (Or.inr hm)
    have hc : e.castSucc ∈ C ∨ e.succ ∈ C := hn.imp (fun hm ↦ (mem_union.mp hm).resolve_left h₀)
      (fun hm ↦ (mem_union.mp hm).resolve_left h₁)
    let x : B.Core := ⟨e.castSucc,g.internal_of_cold e h₀ h₁ (hc.imp (fun h ↦ sub h) (fun h ↦ sub h))⟩
    refine ⟨.inl x,rfl,rfl,?_⟩
    exact hc.imp (fun hi ↦ mem_image_of_mem _ hi) (fun hi ↦ mem_image_of_mem _ hi)
  · have hc : t.1 ∈ C := (mem_union.mp hn).resolve_left ho
    let x : B.TT a := ⟨t,B.mem_terms.mpr (sub hc)⟩
    exact ⟨.inr x,rfl,if_pos hc,mem_image_of_mem _ hc⟩

@[simp] theorem base_root (r : Root a) : Base (k:=k) M C (.inl r) ↔ home r ∈ M ∪ C := by simp [Base,Anchor,Priv]
@[simp] theorem base_hub (i : Hubs h) : Base M C (hub (a:=a) (k:=k) i) ↔ i ∉ M := by
  simp only [Base,Anchor,Priv,mem_union]; tauto
@[simp] theorem base_mid (l : Link a) (j : Fin (k-1)) : Base M C (mid l j) ↔ hot (M ∪ C) l ∧ ¬hot M l := by
  simp [Base,Anchor,Priv]

/-- Every position on a newly needed path lies on the base sheet, including
its endpoints even when one is a still-unmarked hub. -/
theorem base_pos (l : Link a) (hn : hot (M ∪ C) l) (ho : ¬hot M l) (n : ℕ) : Base M C (atPos (k:=k) l n) := by
  unfold atPos; split
  · apply (base_hub _).mpr; cases l with
    | inl e => exact fun h₀ ↦ ho (Or.inl h₀)
    | inr t => exact ho
  · split
    · exact (base_mid _ _).mpr ⟨hn,ho⟩
    · cases l with
      | inl e => exact (base_hub _).mpr (fun h₁ ↦ ho (Or.inr h₁))
      | inr t => exact (base_root _).mpr hn

end Erdos571.Hub.Mark.Transition
