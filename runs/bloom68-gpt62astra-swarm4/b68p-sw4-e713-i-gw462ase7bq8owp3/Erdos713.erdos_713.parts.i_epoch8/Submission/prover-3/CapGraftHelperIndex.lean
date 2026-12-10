import Submission.CapGraftCore

/-! Independent of the host, split the oriented slots into the screened frame,
the reserved auxiliary helpers, and the single free side column at each tie. -/
namespace Cap713.Sample
open Finset
open scoped Classical
noncomputable section

abbrev PoolIdx := Fin (t-1) ⊕ Fin 2

def FrameSlot : Piece → Type
  | .points => Pos
  | .stars => Fin 6
  | .cross (.inl z) => Fin (mult z)
  | .cross (.inr _) => PoolIdx

instance (b : Piece) : Fintype (FrameSlot b) := by rcases b with _|_|(z|e) <;> dsimp [FrameSlot] <;> infer_instance
abbrev Frame := Sigma FrameSlot
abbrev HelperPlaces := (Frame ⊕ Tie) ⊕ Tie

/-- In `PoolIdx` the two seen columns, indexed by 0,1, mean full and odd-side. -/
def helperLayout : Place ≃ HelperPlaces where
  toFun
    | ⟨.points,p⟩ => .inl (.inl ⟨.points,p⟩)
    | ⟨.stars,j⟩ => .inl (.inl ⟨.stars,j⟩)
    | ⟨.cross (.inl z),u⟩ => .inl (.inl ⟨.cross (.inl z),u⟩)
    | ⟨.cross (.inr e),.inl i⟩ => .inl (.inl ⟨.cross (.inr e),.inl i⟩)
    | ⟨.cross (.inr e),.inr 0⟩ => .inl (.inl ⟨.cross (.inr e),.inr 0⟩)
    | ⟨.cross (.inr e),.inr 1⟩ => .inr e
    | ⟨.cross (.inr e),.inr 2⟩ => .inl (.inl ⟨.cross (.inr e),.inr 1⟩)
    | ⟨.cross (.inr e),.inr 3⟩ => .inl (.inr e)
  invFun
    | .inl (.inl ⟨.points,p⟩) => ⟨.points,p⟩
    | .inl (.inl ⟨.stars,j⟩) => ⟨.stars,j⟩
    | .inl (.inl ⟨.cross (.inl z),u⟩) => ⟨.cross (.inl z),u⟩
    | .inl (.inl ⟨.cross (.inr e),.inl i⟩) => ⟨.cross (.inr e),.inl i⟩
    | .inl (.inl ⟨.cross (.inr e),.inr 0⟩) => ⟨.cross (.inr e),.inr 0⟩
    | .inl (.inl ⟨.cross (.inr e),.inr 1⟩) => ⟨.cross (.inr e),.inr 2⟩
    | .inl (.inr e) => ⟨.cross (.inr e),.inr 3⟩
    | .inr e => ⟨.cross (.inr e),.inr 1⟩
  left_inv := by
    rintro ⟨b,u⟩; rcases b with _|_|(z|e) <;> try rfl
    change LocalIdx at u; rcases u with i|j
    · rfl
    · fin_cases j <;> rfl
  right_inv := by
    rintro ((⟨b,u⟩|e)|e) <;> try rfl
    rcases b with _|_|(z|e) <;> try rfl
    change PoolIdx at u; rcases u with i|j
    · rfl
    · fin_cases j <;> rfl

lemma card_helperPlaces : Fintype.card HelperPlaces = graftSize := (Fintype.card_congr helperLayout).symm.trans card_place

end
end Cap713.Sample
