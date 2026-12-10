import Submission.E713.ConcentratedFamilies
import Submission.E713.ConcentratedFrame

/-! # Concentrated certifications or a loaded bottom relation

`concentrated` uses a single bounded multiplicity cutoff throughout. In the
heavy case we overprovide stars: a frame vertex can name both a star and a
leaf slot. Only the slots for the required frame are used in the final copy.
-/
namespace E713.Pack
open SimpleGraph Gadget Conc

/-- Abundant clustered certifications either embed the gadget or supply one
pin per distinct ordered pair with the global and both conditional loads. -/
theorem concentrated (K C : ℕ) : ∃ L R0 : ℕ, ∀ R : ℕ, R0 ≤ R →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Window G R K →
      ∀ cl : Clusters G, R^4 ≤ C * cl.total G →
        H ⊑ G ∨ ∃ E : Bottom G, E.Loaded G R L := by
  let d := 2*((2*C+1)*(K+1))
  have hd : 0 < d := by dsimp only [d]; positivity
  let cost := bankCost K d (Fintype.card FrameV)
  let M := cost + (pinBudget+2)
  have hcost : cost < M := by dsimp only [M]; omega
  have hbudget : pinBudget+1 < M := by dsimp only [M]; omega
  let B := 2*C*M
  let L := B + (2+4*K^2) + (1+2*K)
  refine ⟨L,1,?_⟩
  intro R hR V _ G win cl mass
  rcases split_mass cl (M := M) win mass with many | ⟨a,ha,fmt⟩
  · exact Or.inr (loaded_of_many cl win hR many (show B ≤ L by dsimp only [L]; omega)
      (by dsimp only [L]; omega) (by dsimp only [L]; omega))
  · obtain ⟨P,high⟩ := pool_of_heavy win hR cl ha fmt
    obtain ⟨g,adj,link⟩ := banks (I := FrameV) (D := d) (M := M) win P hR hd hcost
    obtain ⟨v,matching,spoke,joins⟩ := frame_of_banks g adj link
    refine Or.inl (copy_of_robust_frame v matching spoke ?_)
    intro k Z size
    exact robust cl Z (((Nat.add_le_add_right size 1).trans_lt hbudget).trans_le (high _ _ (joins k)))

end E713.Pack
