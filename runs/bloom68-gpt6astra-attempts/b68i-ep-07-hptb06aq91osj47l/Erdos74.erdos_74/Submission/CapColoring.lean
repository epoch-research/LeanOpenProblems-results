import Submission.Interpolation
import Submission.CapGraph

/-! Extending a coloring of the capped prefix over the bipartite tail. -/

namespace E74

open SimpleGraph
universe u
variable {V : Type u}

lemma bool_phase_iff {p₀ p₁ r₀ r₁ : Bool} (hp : p₀ ≠ p₁) (hr : r₀ ≠ r₁) :
    (r₀ = p₀ ↔ r₁ = p₁) := by
  cases p₀ <;> cases p₁ <;> cases r₀ <;> cases r₁ <;> simp_all

/-- Any three-coloring of the cap extends across the defect-free collar. -/
theorem cap_colorable (G : SimpleGraph V) (p rho : V → Bool) (lev : V → ℕ)
    (a r D : ℕ) (har : a ≤ r) (hD : r + 2 ≤ D)
    (hlip : ∀ ⦃x y⦄, G.Adj x y → lev x ≤ lev y + 1)
    (hp : ∀ ⦃x y⦄, G.Adj x y → p x = p y → lev x = 0)
    (hcollar : ∀ ⦃x y⦄, G.Adj x y → lev x ≤ D → lev y ≤ D →
      rho x = rho y → lev x < a ∨ r + 2 < lev x) :
    (capGraph G rho lev r).Colorable 3 → G.Colorable 3 := by
  classical
  rintro ⟨gamma⟩
  let Tail := {v : V // r + 1 ≤ lev v}
  let Q : SimpleGraph Tail := G.induce {v | r + 1 ≤ lev v}
  let T : Set Tail := {v | lev v.val = r + 1}
  have hpt : ∀ ⦃x y : Tail⦄, Q.Adj x y → p x.val ≠ p y.val := by
    intro x y h he
    have hz : lev x.val = 0 := hp h he
    have hx : r + 1 ≤ lev x.val := x.property
    omega
  have hrho {x y : V} (h : G.Adj x y) (hxa : a ≤ lev x)
      (hxD : lev x ≤ r + 2) (hyD : lev y ≤ r + 2) : rho x ≠ rho y := by
    intro he
    have hh := hcollar h (hxD.trans hD) (hyD.trans hD) he
    omega
  have hphase1 : ∀ ⦃x y : Tail⦄, x ∈ T → y ∈ T → Q.Adj x y →
      (rho x.val = p x.val ↔ rho y.val = p y.val) := by
    intro x y hx hy hxy
    change lev x.val = r + 1 at hx
    change lev y.val = r + 1 at hy
    exact bool_phase_iff (hpt hxy) (hrho hxy (by omega) (by omega) (by omega))
  have hphase2 : ∀ ⦃x y z : Tail⦄, x ∈ T → z ∈ T → Q.Adj x y → Q.Adj y z →
      (rho x.val = p x.val ↔ rho z.val = p z.val) := by
    intro x y z hx hz hxy hyz
    change lev x.val = r + 1 at hx
    change lev z.val = r + 1 at hz
    have hylip : lev y.val ≤ lev x.val + 1 := hlip hxy.symm
    have hylo : r + 1 ≤ lev y.val := y.property
    have hxy' : rho x.val ≠ rho y.val := hrho hxy (by omega) (by omega) (by omega)
    have hyz' : rho y.val ≠ rho z.val := hrho hyz (by omega) (by omega) (by omega)
    exact (bool_phase_iff (hpt hxy) hxy').trans (bool_phase_iff (hpt hyz) hyz')
  let c : Bool → Fin 3 := fun b => gamma (Sum.inr b)
  have hc : Function.Injective c := by
    intro b d he
    by_contra hn
    exact gamma.valid (show (capGraph G rho lev r).Adj (.inr b) (.inr d) from hn) he
  have hc01 : c false ≠ c true := fun h => Bool.false_ne_true (hc h)
  obtain ⟨c₂, h₂₀, h₂₁⟩ := fin_three_third (c false) (c true) hc01
  obtain ⟨tau, htau⟩ := three_color_interpolation Q (fun v => p v.val)
    (fun v => rho v.val) T (fun {_ _} h => hpt h) (fun {_ _} hx hy h => hphase1 hx hy h)
    (fun {_ _ _} hx hz hxy hyz => hphase2 hx hz hxy hyz) c hc c₂ h₂₀ h₂₁
  let f : V → Fin 3 := fun v => if h : lev v ≤ r then gamma (.inl ⟨v, h⟩)
    else tau ⟨v, by omega⟩
  have hcross {x y : V} (hxy : G.Adj x y) (hx : lev x ≤ r) (hy : ¬lev y ≤ r) :
      f x ≠ f y := by
    have hyx := hlip hxy.symm
    have hxl : lev x = r := by omega
    have hyl : lev y = r + 1 := by omega
    have hne := hrho hxy (by omega) (by omega) (by omega)
    have hcap : (capGraph G rho lev r).Adj (.inl ⟨x, hx⟩) (.inr (rho y)) :=
      ⟨hxl, hne⟩
    have hfy : f y = c (rho y) := by
      dsimp only [f]
      rw [dif_neg hy]
      exact htau _ hyl
    have hfx : f x = gamma (.inl ⟨x, hx⟩) := by simp only [f, dif_pos hx]
    rw [hfx, hfy]
    exact gamma.valid hcap
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  by_cases hx : lev x ≤ r
  · by_cases hy : lev y ≤ r
    · have hcap : (capGraph G rho lev r).Adj (.inl ⟨x, hx⟩) (.inl ⟨y, hy⟩) := hxy
      simpa only [f, dif_pos hx, dif_pos hy] using gamma.valid hcap
    · exact hcross hxy hx hy
  · by_cases hy : lev y ≤ r
    · exact (hcross hxy.symm hy hx).symm
    · have ht : Q.Adj ⟨x, by omega⟩ ⟨y, by omega⟩ := hxy
      simpa only [f, dif_neg hx, dif_neg hy] using tau.valid ht

end E74
