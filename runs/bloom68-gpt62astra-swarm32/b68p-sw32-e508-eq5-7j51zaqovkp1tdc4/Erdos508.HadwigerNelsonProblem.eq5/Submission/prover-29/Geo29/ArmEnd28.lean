import Submission.Geo29.ClosedJunction28

/-! # Interface from nondegenerate piece-edge components to the arm obstruction -/
namespace ArmEnd28
open Set

theorem nontrivial_of_not_cut {D : Set ℂ} {p : ℂ} (h : ¬connectedComponentIn D p ⊆ {p}) :
    (connectedComponentIn D p).Nontrivial := by
  obtain ⟨z,hz,hzp⟩ := not_subset.mp h
  exact ⟨z,hz,p,mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩),hzp⟩

/-- No finite piece-graph has a triangle of nondegenerate edge components at a
single charge site carrying three distinct hue labels. No finiteness or
compactness of the individual edge supports is needed here. -/
theorem no_component_triangle {V : Type*} (O : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hi : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (c : V → Fin 5) (D : V → V → Set ℂ) (sub : ∀ v w, D v w ⊆ closure (O (c v)) ∩ closure (O (c w)))
    {p : ℂ} {a b h : V} (h1 : c a ≠ c b) (h2 : c a ≠ c h) (h3 : c b ≠ c h)
    (hAB : (connectedComponentIn (D a b) p).Nontrivial)
    (hBC : (connectedComponentIn (D b h) p).Nontrivial)
    (hCA : (connectedComponentIn (D h a) p).Nontrivial) : False := by
  let v : Fin 3 → V := ![a,b,h]
  let tag : Fin 3 ↪ Fin 5 := ⟨fun i ↦ c (v i), by
    intro i j; fin_cases i <;> fin_cases j <;> simp [v,h1,h2,h3,h1.symm,h2.symm,h3.symm]⟩
  let E (i : Fin 3) := D (v i) (v (i+1))
  have hn (i : Fin 3) : (connectedComponentIn (E i) p).Nontrivial := by
    fin_cases i
    · exact hAB
    · exact hBC
    · exact hCA
  exact Junction28.no_three_pair_arms O hO hd hi tag (fun i ↦ connectedComponentIn (E i) p)
    (fun _ ↦ isPreconnected_connectedComponentIn) hn
    (fun i ↦ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp (hn i).nonempty))
    (fun i ↦ (connectedComponentIn_subset _ _).trans (sub _ _))

end ArmEnd28
#print axioms ArmEnd28.no_component_triangle
