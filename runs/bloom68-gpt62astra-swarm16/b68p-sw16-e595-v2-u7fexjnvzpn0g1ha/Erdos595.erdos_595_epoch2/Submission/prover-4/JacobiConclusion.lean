import Submission.JacobiFuse
import Submission.SpareMask
import Submission.RowFinal

/-! The masked-cone host is the desired graph. -/
open SimpleGraph
namespace Erdos595.Jacobi
universe u

def Safe {V : Type u} (G : SimpleGraph V) (d : V → V → ℕ) :=
  ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → d a b = d a c → d a c = d b c → False

private theorem safe_of_cover {V : Type u} (G : SimpleGraph V)
    (h : ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) :
    ∃ d, Safe G d := by
  classical
  obtain ⟨H, hH, rfl⟩ := h
  let d (a b : V) := if h : ∃ i, (H i).Adj a b then h.choose else 0
  have member {a b : V} (h : (⨆ i, H i).Adj a b) : (H (d a b)).Adj a b := by
    have hex : ∃ i, (H i).Adj a b := iSup_adj.mp h
    simpa [d, hex] using hex.choose_spec
  refine ⟨d, fun a b c hab hac hbc eq₁ eq₂ => ?_⟩
  have ac : (H (d a b)).Adj a c := eq₁ ▸ member hac
  have bc : (H (d a b)).Adj b c := (eq₁.trans eq₂) ▸ member hbc
  exact hH _ _ (is3Clique_triple_iff.mpr ⟨member hab, ac, bc⟩)

theorem witness : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬(∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) := by
  classical
  obtain ⟨θ,ι,ram⟩ := RowFinal.exists_rowFork.{u}
  let J := θ.ToType
  let I := ι.ToType
  obtain ⟨K,hK,matchK⟩ := Mask.exists_alphabet I (I → J → J → ℕ → ℕ → Prop)
  obtain ⟨i, -⟩ := ram (fun _ _ _ _ => 0)
  let _ : Inhabited I := ⟨i⟩
  let _ : Inhabited K := Classical.inhabited_of_nonempty hK
  obtain ⟨H⟩ := host J (I → K) (I × I × (J → K))
  have noSafe : ¬ ∃ d, Safe H.G d := by
    rintro ⟨d,hd⟩
    obtain ⟨arr,harr⟩ := extract H matchK d hd
    obtain ⟨_,_,_,_,_,_,hij,hjk,hxy,hyz,h₁,h₂⟩ := ram arr
    exact harr hij hjk hxy hyz h₁ h₂
  have inf : Infinite H.V := by
    apply not_finite_iff_infinite.mp
    intro hFin
    obtain ⟨l,hl⟩ := exists_injective_nat H.V
    exact noSafe ⟨fun a _ => l a, fun a b c hab _ _ _ eq => hab.ne (hl eq)⟩
  exact ⟨_,inf,H.G,H.free4,fun h => noSafe (safe_of_cover H.G h)⟩

end Erdos595.Jacobi
