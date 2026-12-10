import Submission.PathModel
import Submission.LovaszSpokes

/-! # Matching new spokes to path endpoints -/

namespace EGPath

/-- Distinct spokes at a pivot must have distinct endpoint labels. -/
theorem spokes_inj {N V : Type*} [Fintype N] (u : V) (b : N → V)
    (h : (spokes u b).Nodup) : Function.Injective b := by
  change ((Finset.univ : Finset N).val.bind (fun i ↦ {s(u,b i)})).Nodup at h
  rw [Multiset.bind_singleton, Fintype.nodup_map_univ_iff_injective] at h
  intro i j hij
  exact h (congrArg (fun x ↦ s(u,x)) hij)

/-- Reorient the wings so that their new inner endpoints, together with a free
vertex, account for precisely the old inner endpoints together with `v`. -/
theorem choose_flips {A V : Type*} [Fintype A] {a : A → Bool → List V}
    (v : V) (free : V → Prop) (hi : Function.Injective (@near V A a))
    (hnv : ∀ t : Wing a, near t ≠ v)
    (hcover : ∀ x : V, (x = v ∨ ∃ t : Wing a, near t = x) →
      free x ∨ ∃ t : Wing a, far t = x) :
    ∃ (f : Wing a → Bool) (y : V), free y ∧
      points (changed f) + {y} = points (@near V A a) + {v} := by
  classical
  let label : Option (Wing a) → V
    | none => v
    | some t => near t
  have hinj : Function.Injective label := by
    rintro (_ | s) (_ | t) he
    · rfl
    · exact (hnv t he.symm).elim
    · exact (hnv s he).elim
    · exact congrArg some (hi he)
  have hlabel (x : Option (Wing a)) : label x = v ∨ ∃ t : Wing a, near t = label x := by
    cases x with
    | none => exact Or.inl rfl
    | some t => exact Or.inr ⟨t, rfl⟩
  obtain ⟨σ, hσ⟩ := LovaszSpokes.exists_spoke_perm label hinj far (fun x ↦ free (label x))
    (fun _ ↦ 1) (by
      intro x hx
      obtain ⟨t, ht⟩ := (hcover _ (hlabel x)).resolve_left hx
      exact Finset.one_le_card.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩) (by simp)
  -- Read the matching backwards: each slot receives the label of its preimage.
  have hslot (s : Option (Wing a)) :
      LovaszSpokes.Allowed label far (fun x ↦ free (label x)) (σ.symm s) s := by
    simpa only [Equiv.apply_symm_apply] using hσ (σ.symm s)
  let f (t : Wing a) := decide (σ.symm (some t) ≠ some t)
  have hchanged (t : Wing a) : changed f t = label (σ.symm (some t)) := by
    by_cases h : σ.symm (some t) = some t
    · simp [changed, f, h, label]
    · simpa [changed, f, h] using Or.resolve_left (hslot (some t)) h
  refine ⟨f, label (σ.symm none), hslot none, ?_⟩
  rw [add_comm (points (changed f)), add_comm (points (@near V A a))]
  simpa only [points, hchanged, Fintype.sum_option] using
    σ.symm.sum_comp (fun x ↦ ({label x} : Multiset V))

end EGPath
