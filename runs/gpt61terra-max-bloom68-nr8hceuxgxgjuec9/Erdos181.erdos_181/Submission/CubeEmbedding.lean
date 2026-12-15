import Submission.CubeExtensions

/-!
# Extensions of an arbitrarily labeled twelve-vertex witness

The explicit lower-bound coloring is maximal even when it appears in an
arbitrary host graph under an injective relabeling. The monochromatic cube
contains any additional vertex chosen outside that labeled copy. All copies
are ordinary, injective, and non-induced.
-/

namespace Erdos181Partial

open SimpleGraph

/-- Every extension of any injectively labeled copy of the twelve-vertex
coloring contains a monochromatic cube through the extra vertex. -/
theorem relabeled_twelve_coloring_extension_forces_rooted_cube
    {V : Type*} (G : SimpleGraph V) (f : Fin 12 ↪ V) (v : V)
    (hv : v ∉ Set.range f) (hG : G.comap f = twelveCubeColoring) :
    CubeAt G v ∨ CubeAt Gᶜ v := by
  classical
  let e : Fin 13 → V := Fin.snoc f v
  have heinj : Function.Injective e := Fin.snoc_injective_of_injective f.injective hv
  have helast : e 12 = v := by
    change (Fin.snoc (⇑f) v : Fin 13 → V) (Fin.last 12) = v
    exact @Fin.snoc_last 12 (fun _ => V) v (⇑f)
  have hold : (G.comap e).comap Fin.castSucc = twelveCubeColoring := by
    ext i j
    change G.Adj (e i.castSucc) (e j.castSucc) ↔ twelveCubeColoring.Adj i j
    simp only [e, Fin.snoc_castSucc]
    change (G.comap f).Adj i j ↔ twelveCubeColoring.Adj i j
    rw [hG]
  let ec : (G.comap e).Copy G :=
    { toHom := { toFun := e, map_rel' := fun h => h }
      injective' := heinj }
  let ecc : ((G.comap e)ᶜ).Copy Gᶜ :=
    { toHom :=
        { toFun := e
          map_rel' := by
            intro a b hab
            rw [SimpleGraph.compl_adj] at hab ⊢
            exact ⟨heinj.ne hab.1, hab.2⟩ }
      injective' := heinj }
  rcases twelve_coloring_extension_forces_rooted_cube (G.comap e) hold with h | h
  · rcases h with ⟨q, u, hu⟩
    left
    refine ⟨ec.comp q, u, ?_⟩
    rw [SimpleGraph.Copy.comp_apply, hu]
    change e 12 = v
    exact helast
  · rcases h with ⟨q, u, hu⟩
    right
    refine ⟨ecc.comp q, u, ?_⟩
    rw [SimpleGraph.Copy.comp_apply, hu]
    simpa [ecc] using helast

#print axioms relabeled_twelve_coloring_extension_forces_rooted_cube

end Erdos181Partial
