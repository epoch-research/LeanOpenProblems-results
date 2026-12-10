import Submission.Erdos713.Middle
import Submission.Erdos713.RichCut
import Submission.Erdos713.CompareLinks

/-! Interface in terms of link configurations on a finite support. -/
namespace Erdos713.BoolNet
open SimpleGraph Filter E713 E713.Pattern
open scoped Classical

def ForceRich (F : Pattern) (k : ℕ) : Prop :=
  ∀ (a β M B ν : ℝ), 0 < a → 0 < β → 0 < M → 0 < B → 0 < ν →
    ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (s : ℕ),
    LinkFree G s → (s:ℝ) ≤ B*t → ∀ (T : Finset (Fin n)) (D : SimpleGraph T) (Δ : ℝ),
    D ≤ G.induce (T : Set (Fin n)) → ν*n ≤ T.card → β*Real.sqrt ((t:ℝ)*n) ≤ Δ →
    Δ ≤ M*Real.sqrt ((t:ℝ)*n) → (∀ x, (D.degree x:ℝ) ≤ Δ ∧ a*Δ ≤ D.degree x) →
    (∀ x, (G.degree x:ℝ) ≤ Δ) →
    (∀ x y, D.Adj x y → HasLink G (2*(t+1)+1+Fintype.card (Core F k)) x.val y.val) →
    F.graph k t ⊑ G

lemma clean_of_forcing {k : ℕ} (hk : 5 ≤ k) (hf : ForceRich test k) : CanClean k := by
  apply stable_support _ _ hk
  intro a β M B ν ha hβ hM hB hν
  filter_upwards [hf a β M (B+1) ν ha hβ hM (by linarith) hν, eventually_ge_atTop 1] with t ht ht1
  filter_upwards [ht] with n hn
  intro G s hs hs' T D Δ hsub hT hL hU hD hG hE
  refine hn G (s+1) (fun x y hxy h => hs x y hxy <| (many_iff_link _ _ _ _).mpr h) ?_
    T D Δ hsub hT hL hU hD hG (fun x y h => (many_iff_link _ _ _ _).mp <| hE _ _ h)
  push_cast
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht1
  linarith
end Erdos713.BoolNet
