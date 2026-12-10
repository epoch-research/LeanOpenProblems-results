import Submission.StablePattern

/-! # A calibrated cofinal subtree under the ordinary folded quota -/
namespace Erdos104.StablePocket
open Finset SnapshotCore CircleJacobian

/-- We use only the literal ordinary folded estimate on the original finite labels. -/
def FoldLaw : Prop := ∀ j:ℕ, ∃N:ℕ,∀n, N≤n → ∀m,∀s:Shot (Fin m) (Fin n),
  ∀g:Fin n→Pt ℝ,∀col:Fin n→Fin 3,∀(v:Fin 3)(T:Finset (Fin m)),
  (∀e∈T,s.foldedFlag g v e ∧ ∀r,col (s.idx e r)=r) → j*T.card < n^2

/-- The threshold is chosen BEFORE receiving a pattern, independently of its number of
sites, centers, realization and limiting directions. -/
theorem clean_ready (law : FoldLaw) (J c N₀ : ℕ) (hJ : 0<J) (hc : 0<c) :
    ∃ n₀:ℕ, ∀ {N m : ℕ} (A : Collapse.Pattern N m) (hp : Collapse.Populated A),
      n₀ ≤ A.1.val → A.1.val^2 ≤ J*m → Collapse.HasLimit A → Nonempty (Ready A hp J c N₀) := by
  obtain ⟨n₁,H⟩ := law (324*(16*J)^2*tune J c)
  refine ⟨max n₁ (start J c N₀),fun A hp hn hd Hc => ?_⟩
  apply (ready A hp J c N₀ hJ hc ((le_max_right _ _).trans hn) hd Hc).resolve_left
  rintro ⟨s,_,g,col,v,T,hden,ht⟩
  exact hden.not_gt (H _ ((le_max_left _ _).trans hn) _ s g col v T ht)
end Erdos104.StablePocket
