import FormalConjecturesUtil

/-! # Symmetric edge colors and covers by triangle-free subgraphs -/

namespace Erdos595
open SimpleGraph

/-- A symmetric assignment of labels to pairs that has no monochromatic graph triangle. -/
def SafeColor {V : Type*} (G : SimpleGraph V) (c : V → V → ℕ) : Prop :=
  (∀ a b, c a b = c b a) ∧
    ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → c a b = c a d → c a d ≠ c b d

lemma cover_iff_exists_safeColor {V : Type*} (G : SimpleGraph V) :
    (∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) ↔
      ∃ c, SafeColor G c := by
  classical
  constructor
  · rintro ⟨H, hH, h⟩
    have hA : ∀ a b, G.Adj a b ↔ ∃ i, (H i).Adj a b := fun a b => by
      rw [h, iSup_adj]
    let c : V → V → ℕ := fun a b => if hab : G.Adj a b then Nat.find ((hA a b).mp hab) else 0
    have hs a b : c a b = c b a := by
      dsimp only [c]
      split_ifs with h₁ h₂ h₂
      · exact Nat.find_congr' (fun {i} => (H i).adj_comm a b)
      · exact False.elim (h₂ h₁.symm)
      · exact False.elim (h₁ h₂.symm)
      · rfl
    have hc {a b} (h : G.Adj a b) : (H (c a b)).Adj a b := by
      simp only [c, dif_pos h]
      exact Nat.find_spec ((hA a b).mp h)
    refine ⟨c, hs, fun a b d hab had hbd e₁ e₂ => ?_⟩
    exact hH (c a b) {a,b,d} (is3Clique_triple_iff.mpr
      ⟨hc hab, e₁ ▸ hc had, (e₁.trans e₂) ▸ hc hbd⟩)
  · rintro ⟨c, hs, hc⟩
    let H : ℕ → SimpleGraph V := fun i => {
      Adj := fun a b => G.Adj a b ∧ c a b = i
      symm := ⟨fun a b h => ⟨h.1.symm, (hs b a).trans h.2⟩⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
    refine ⟨H, fun i t ht => ?_, ?_⟩
    · obtain ⟨a,b,d,hab,had,hbd,-⟩ := is3Clique_iff.mp ht
      exact hc a b d hab.1 had.1 hbd.1 (hab.2.trans had.2.symm) (had.2.trans hbd.2.symm)
    · ext a b
      simp [iSup_adj,H]


end Erdos595
