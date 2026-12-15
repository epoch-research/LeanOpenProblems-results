import Submission.H.Bumps

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ}

theorem finance (Y : Pulse a τ) {I J K : Type} [Countable I] [Countable J] [Countable K]
    {f : I → Pay} {g : J → Pay} {r : K → Pay}
    (hf : ∀ i, Bounded Y.s (f i)) (hg : ∀ j, Cheap Y.s (g j))
    (hr : ∀ j, Tendsto (fun i => (Y.s i).avg fun p => |r j i p|) Y.U (𝓝 0)) :
    ∃ C : Pay, Bank Y C ∧ Equipped Y C ∧
      (∀ i, ∃ h, Predict Y.s C (f i) h) ∧ (∀ j, Capped Y.s C (g j)) ∧ (∀ j, Tiny Y.s C (r j)) := by
  -- Forecast the given observations and all rational tents together.
  let L := I ⊕ (R × ℚ × ℚ)
  let obs : L → Pay
    | .inl i => f i
    | .inr (j, x, t) => ask Y j x t
  have ho : ∀ l, Bounded Y.s (obs l) := by
    rintro (i | ⟨j, x, t⟩)
    · exact hf i
    · exact ask_bdd Y j x t
  have hlim := Y.toBook.lim
  choose h hb hs he hn using fun l => T.forecast hlim (ho l)
  -- Reserve the extra index in each family for the live pulse.
  let charges : Option (J ⊕ L ⊕ L) → Pay
    | none => fun i p => τ * Y.z i p - Y.w i p
    | some (.inl j) => g j
    | some (.inr (.inl l)) => obs l - h l
    | some (.inr (.inr l)) => -(obs l - h l)
  have hc : ∀ j, Cheap Y.s (charges j) := by
    rintro (_ | (j | (l | l)))
    · exact Y.live.low
    · exact hg j
    · exact he l
    · exact hn l
  let diff (w : Pay) : Pay := fun i p => w i ((Y.s i).step p) - w i p
  let small : Option (K ⊕ L) → Pay
    | none => diff Y.z
    | some (.inl k) => r k
    | some (.inr l) => diff (h l)
  have ht : ∀ j, Tendsto (fun i => (Y.s i).avg fun p => |small j i p|) Y.U (𝓝 0) := by
    rintro (_ | (k | l))
    · exact Y.live.slow
    · exact hr k
    · exact hs l
  obtain ⟨C, hC, cap, tiny⟩ := T.supply (g := charges) (f := small) hlim hc ht
  have hp (l : L) : Predict Y.s C (obs l) (h l) :=
    ⟨ho l, hb l, tiny (some (.inr l)), cap (some (.inr (.inl l))), cap (some (.inr (.inr l)))⟩
  exact ⟨C, ⟨hC, tiny none, cap none⟩, fun j x t _ => ⟨_, hp (.inr (j, x, t))⟩,
    fun i => ⟨_, hp (.inl i)⟩, fun j => cap (some (.inl j)), fun k => tiny (some (.inl k))⟩

end Erdos104.H
