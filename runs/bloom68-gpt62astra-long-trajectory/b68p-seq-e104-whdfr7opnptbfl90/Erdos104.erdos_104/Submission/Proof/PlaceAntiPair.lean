import Submission.Proof.PlaceAntiChart
import Submission.Proof.FiberPacketMesoTemplate

/-! # Numerical contract on pair-linear slotted physical tables only -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder Finset Audit104.FiberPacket.Meso
open scoped Classical

/-- No estimate is requested on a chart with repeated site readings, on
unslotted physical pins, or even on a repeated pair of physical nominations. -/
abbrev PairInput := ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N, ∀ T : Table, T.pins.card≤n → Dedicated T → PairSimple T T.sites → Numerical T → mass T≤ε*(n:ℝ)^2

theorem PairInput.input (H : PairInput) : Input := by
  intro ε he; obtain ⟨N,cap⟩ := H (ε/8) (by positivity)
  refine ⟨N,fun n hn T hp ⟨color,slot⟩ ⟨a,b,v,z,R,inj⟩ => ?_⟩
  obtain ⟨S,hs,keep,simple⟩ := simple_restriction T T.sites Subset.rfl
  let A := T.restrict S hs
  have bill := cap n hn A ((card_le_card (T.used_subset hs)).trans hp) ⟨color,fun h hh => slot h (hs hh)⟩ simple ⟨a,b,v,z,fun h hh => R h (hs hh),inj.mono hs⟩
  have m : mass T≤8*mass A := by exact_mod_cast keep
  linarith only [m,bill]
theorem Input.pair (H : Input) : PairInput := by
  intro ε he; obtain ⟨N,cap⟩ := H ε he; exact ⟨N,fun n hn T hp slots _ reads => cap n hn T hp slots reads⟩
end
end PlaceAnti
