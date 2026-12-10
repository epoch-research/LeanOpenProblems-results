import Submission.E571.PathRows
import Submission.E571.PathLoss

/-! Transfer of thinness along even padding of the *actual* link, without
changing the length or the endpoints of the test scaffold. -/
noncomputable section
open SimpleGraph Function Filter
open scoped Classical Topology
namespace Erdos571.Upper.HostSeq
open PathTools
variable {β : ℝ} (H : HostSeq β)

/-- If the padded actual link is rare on the original test path and the long
arm of that test path is light, then its unpadded actual link is rare there too. -/
theorem thin_of_even_padding {q h : ℕ} (hq : 2 ≤ q) (padded : H.Thin q (q+2*h))
    (arm : H.Light (q-1)) : H.Thin q q := by
  rcases q with _ | r
  · omega
  simp only [Nat.succ_sub_one] at arm
  intro ε hε
  let δ := ε/3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨B,good,hg,hB⟩ := lift_light H arm (dropLast r) hδ
  obtain ⟨P,hP⟩ := padded δ hδ
  let L := P + 2*h + 1
  obtain ⟨J,hJ,herr⟩ := exists_large_div ((H.K : ℝ)^(r+1) * L * B) hδ
  let A := J+L
  choose D hD hpad using fun i b => H.padding_row i r h P J L A (by omega) (by dsimp only [L]; omega) le_rfl b
  let orig (i : ℕ) (f : Fin ((r+1)+1) → H.V i) := Link (H.G i) (r+1) A (f 0) (f (Fin.last (r+1)))
  let long (i : ℕ) (f : Fin ((r+1)+1) → H.V i) := Link (H.G i) ((r+1)+2*h) P (f 0) (f (Fin.last (r+1)))
  let bad (i : ℕ) (f : Fin ((r+1)+1) → H.V i) := ¬good i (f ∘ dropLast r)
  let lost (i : ℕ) (f : Fin ((r+1)+1) → H.V i) := good i (f ∘ dropLast r) ∧ f 0 ∈ D i (f (Fin.last (r+1)))
  refine ⟨A,?_⟩
  filter_upwards [hg,hP] with i hi hp
  have ht := H.mass_mono (Path (r+1)) (P := orig) (Q := fun j f => long j f ∨ (bad j f ∨ lost j f)) i
    (fun f ho => by
      by_cases hg' : good i (f ∘ dropLast r)
      · by_cases hl : f 0 ∈ D i (f (Fin.last (r+1)))
        · exact Or.inr (Or.inr ⟨hg',hl⟩)
        · exact Or.inl (hpad i _ _ ho hl)
      · exact Or.inr (Or.inl hg'))
  have ht' := H.mass_or_le (Path (r+1)) long (fun j f => bad j f ∨ lost j f) i
  have ht'' := H.mass_or_le (Path (r+1)) bad lost i
  have hh : H.mass (Path (r+1)) lost i < δ := (mass_retained_lost H r J L B hJ good hB D hD i).trans_lt herr
  change H.mass (Path (r+1)) long i < δ at hp
  change H.mass (Path (r+1)) bad i < δ at hi
  change H.mass (Path (r+1)) orig i < ε
  dsimp only [δ] at hi hp hh
  linarith

end Erdos571.Upper.HostSeq
