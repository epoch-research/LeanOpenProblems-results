import Submission.OppConclusion
import Submission.RunQuota

/-! # Uniform opposite-pole quota on the original marked sets -/
namespace Erdos104
universe i a b c f g

/-- Choose the threshold before the valued field, the frame, and the root mask. -/
theorem OppSource.uniform {k : ℕ} (hk : 0 < k) (tV tG : ℕ → ℕ) (tS : ℕ → ℕ → ℕ) :
    ∀ j : ℕ, ∃ N : ℕ, ∀ (D : OppSource.Datum.{i,a,b,c,f,g} k tV tG tS) (n : ℕ),
      N ≤ n → D.width D.root ≤ n → j * D.root.card ≤ n^2 := by
  let T := OppSource.Datum.{i,a,b,c,f,g} k tV tG tS
  let R (D : T) : RunSidon.Row D.I D.A D.B D.C :=
    ⟨D.root, D.P.a, D.P.b, D.P.c, TangentNode.Step D.v D.P⟩
  have H := RunSidon.hereditary (F := fun D : T => FixedSpokes.Residue D.v) R hk
    (fun D => by intro _ _ _ step; exact D.strict step)
    (fun D => D.caps Finset.Subset.rfl)
    (fun h => ⟨PolarDefect.threshold h k tV tS, fun D _ sub hn => D.choices sub h hn⟩)
    (fun h => ⟨PolarQuota.spillSize k (2*h) tV tG, fun D _ _ sub hn reach =>
      D.exceptions hk h sub hn reach⟩)
  intro j
  obtain ⟨N, hN⟩ := H j
  exact ⟨N, fun D n hn hw => hN D D.root Finset.Subset.rfl n hn hw⟩

/-- The unbundled quota on the same points and mask. -/
theorem OppRoster.geometry {k : ℕ} (hk : 0 < k) (tV tG : ℕ → ℕ) (tS : ℕ → ℕ → ℕ) :
    OppRoster.Quota.{i,a,b,c,f,g} k tV tG tS :=
  OppRoster.quota_of_uniform (OppSource.uniform hk tV tG tS)

end Erdos104
