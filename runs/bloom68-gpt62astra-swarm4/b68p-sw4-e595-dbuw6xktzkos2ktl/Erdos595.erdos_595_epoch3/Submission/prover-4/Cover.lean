import FormalConjecturesUtil

/-! Elementary reductions for the countable triangle-free cover problem. -/

open SimpleGraph
namespace Erdos595.Cover
universe u
variable {V : Type u} {G : SimpleGraph V}

abbrev HasCover (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i

def TriSafe (G : SimpleGraph V) (c : V → V → ℕ) : Prop :=
  ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a → c a b = c b d → c b d ≠ c d a

theorem cliqueFree_three_iff : G.CliqueFree 3 ↔ ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
  classical
  constructor
  · intro hh a b c h₁ h₂ h₃
    have hco : (completeGraph (Fin 3)).Copy G :=
      { toHom := ⟨![a,b,c], by intro i j hij; change i ≠ j at hij; fin_cases i <;> fin_cases j <;> simp_all [adj_comm]⟩
        injective' := by intro i j; fin_cases i <;> fin_cases j <;> simp_all [h₁.ne, h₂.ne, h₃.ne, Ne.symm h₁.ne, Ne.symm h₂.ne, Ne.symm h₃.ne] }
    exact (cliqueFree_iff.mp hh).false hco
  · intro h
    by_contra hn
    let e := topEmbeddingOfNotCliqueFree hn
    have edge (i j : Fin 3) (ne : i ≠ j) : G.Adj (e i) (e j) := e.map_adj_iff.mpr ne
    exact h _ _ _ (edge 0 1 (by decide)) (edge 1 2 (by decide)) (edge 2 0 (by decide))

theorem hasCover_iff : HasCover G ↔ ∃ c : V → V → ℕ, (∀ x y, c x y = c y x) ∧ TriSafe G c := by
  classical
  constructor
  · rintro ⟨H,hH,rfl⟩
    let c (a b : V) : ℕ := if h : ∃ i, (H i).Adj a b then Nat.find h else 0
    have cs (a b : V) : c a b = c b a := by simp [c, fun (i : ℕ) => (H i).adj_comm b a]
    refine ⟨c,cs,?_⟩
    intro a b d h₁ h₂ h₃ h₄ h₅
    have hw {x y : V} (h : (⨆ i, H i).Adj x y) : (H (c x y)).Adj x y := by
      have he := iSup_adj.mp h
      simpa [c, he] using Nat.find_spec he
    simpa [h₄,h₅] using cliqueFree_three_iff.mp (hH (c d a)) a b d
      (by simpa [←h₅,←h₄] using hw h₁) (by simpa [←h₅] using hw h₂) (hw h₃)
  · rintro ⟨c,cs,hs⟩
    let H (i : ℕ) : SimpleGraph V :=
      { Adj := fun x y => G.Adj x y ∧ c x y = i
        symm := by constructor; rintro x y ⟨h,r⟩; exact ⟨h.symm, (cs _ _).trans r⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    refine ⟨H,?_,?_⟩
    · intro i; apply cliqueFree_three_iff.mpr
      intro a b d h₁ h₂ h₃
      exact hs _ _ _ h₁.1 h₂.1 h₃.1 (h₁.2.trans h₂.2.symm) (h₂.2.trans h₃.2.symm)
    · ext x y; simp [iSup_adj,H]

end Erdos595.Cover
