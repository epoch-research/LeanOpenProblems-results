import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Tactic

/-!
# Corner supersaturation in three small lists of an arbitrary additive group

This counts distinct start/step words on the actual occupied pairs. There
is no finite-group assumption on the ambient coefficient field. Multiple
uses of this counting form keep many possible steps and many common starts.
-/

noncomputable section
open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical
namespace E101.Terminal

variable {A B C G : Type*} [Fintype A] [Fintype B] [Fintype C] [AddCommGroup G]

/-- The three parts may be taken as the subtypes of three unrelated finite lists. -/
theorem corner_words (X : A → G) (Y : B → G) (Z : C → G)
    (iX : Function.Injective X) (iY : Function.Injective Y) (iZ : Function.Injective Z)
    (T : Finset (A × B × C)) (sum : ∀ a b c, (a,b,c) ∈ T → Z c = X a + Y b)
    (ε : ℝ) (dense : ε * (((Fintype.card A + Fintype.card B + Fintype.card C)^2 : ℕ) : ℝ) ≤ T.card) :
    let cells := T.image (fun u => (X u.1, Y u.2.1))
    ∃ W : Finset (G × G × G),
      triangleRemovalBound ε * ((Fintype.card A + Fintype.card B + Fintype.card C : ℕ) : ℝ)^3 ≤ W.card ∧
        ∀ x y h, (x,y,h) ∈ W → (x,y) ∈ cells ∧ (x+h,y) ∈ cells ∧ (x,y+h) ∈ cells := by
  classical
  let _ : ExplicitDisjoint T := { 
    inj₀ _ _ _ _ hab hcb := iX (add_right_cancel ((sum _ _ _ hab).symm.trans (sum _ _ _ hcb)))
    inj₁ _ _ _ _ hab hcb := iY (add_left_cancel ((sum _ _ _ hab).symm.trans (sum _ _ _ hcb)))
    inj₂ _ _ _ _ hab hcb := iZ ((sum _ _ _ hab).trans (sum _ _ _ hcb).symm) }
  let U : Finset (A × B × C) := univ.filter (fun u => (∃ c, (u.1,u.2.1,c) ∈ T) ∧
    (∃ b, (u.1,b,u.2.2) ∈ T) ∧ (∃ a, (a,u.2.1,u.2.2) ∈ T))
  let word (u : A × B × C) := (X u.1, Y u.2.1, Z u.2.2-X u.1-Y u.2.1)
  have inj : Function.Injective word := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ e
    obtain ⟨e₁,e₂,e₃⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    obtain rfl := iX e₁
    obtain rfl := iY e₂
    obtain rfl := iZ (sub_left_inj.mp (sub_left_inj.mp e₃))
    rfl
  refine ⟨U.image word, ?_, ?_⟩
  · have lean_bound := (farFromTriangleFree T dense).le_card_cliqueFinset
    have sub : (graph T).cliqueFinset 3 ⊆ U.map toTriangle := by
      intro v hv
      have htri : (graph T).IsNClique 3 v := by simpa using hv
      obtain ⟨x,y,z,e₁,e₂,e₃,rfl⟩ := SimpleGraph.is3Clique_iff.mp htri
      obtain ⟨a,b,c,es,ab,ac,bc⟩ := graph_triple e₁ e₂ e₃
      exact mem_map.mpr ⟨(a,b,c), mem_filter.mpr ⟨mem_univ _, Graph.in₀₁_iff.mp ab,
        Graph.in₀₂_iff.mp ac,Graph.in₁₂_iff.mp bc⟩, es⟩
    have co := card_le_card sub
    rw [card_map] at co
    rw [card_image_of_injective _ inj]
    exact (by simpa only [Fintype.card_sum, add_assoc] using lean_bound :
      triangleRemovalBound ε * ((Fintype.card A + Fintype.card B + Fintype.card C : ℕ) : ℝ)^3 ≤
        ((graph T).cliqueFinset 3).card).trans (by exact_mod_cast co)
  · rintro x y h hw
    obtain ⟨⟨a,b,c⟩, hu, ew⟩ := mem_image.mp hw
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj ew |>.imp_right Prod.mk.inj
    obtain ⟨⟨c', hc'⟩, ⟨b',hb'⟩, ⟨a',ha'⟩⟩ := (mem_filter.mp hu).2
    refine ⟨mem_image.mpr ⟨(a,b,c'), hc', rfl⟩, mem_image.mpr ⟨(a',b,c), ha', ?_⟩,
      mem_image.mpr ⟨(a,b',c), hb', ?_⟩⟩
    · dsimp [word]; rw [sum _ _ _ ha']; congr 1; abel
    · dsimp [word]; rw [sum _ _ _ hb']; congr 1; abel

end E101.Terminal
end
