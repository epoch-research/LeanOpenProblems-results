import Submission.Chain.LongStage
import Submission.Chain.LongShape

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Forcing from a persistent long path (§4)

`long_force` proves the typed assertion on **every dense refinement**. The
rotation is simply `op`: if the persistent path is even and `j = k`, every
site has pattern color false, including when the interval starts at nonzero
`l`. `long` is the untyped interface for the stripped-chain proof.

* `LongLight`, `LongPrune`: negligible windows, the admissible three-pin
  cap, and simultaneous peeling for interior resampling and re-ending.
* `LongRoute`, `LongMenu`, `LongTransfer`: ordinary/reversed/shifted arcs,
  suffix pools, common-seed selection, and fresh path realization.
* `LongGuide`, `LongStage`, `LongShape`: lift powers while retaining the
  previous guide, using the original labels and primitive `Packing` type.
-/
namespace SC
open Finset Filter Long
open scoped Classical
noncomputable section

/-- Stronger typed conclusion in the refinement quantifiers of `World.Force`.
The induction hypothesis is applied *after* the next dense arc menu has been
chosen; persistence does not have to preserve any particular end tuple. -/
theorem long_force {j k : ℕ} {m : ℕ → ℕ} {l h : ℕ} {W : World} {G : Seq} {op : Bool}
    (hj : 3 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (hh : 0 < h) (hB : W.Bounded G)
    (hs : AllSmall W G (j-1)) (hp : Persistent W G (pathForm j) op) :
    W.Force G (chain k m l h) op := by
  let P := chain k m l h
  have hkp : 0<k := by omega
  have skeleton (n : ℕ) (hn : n<h) : StageForce W G P op (spine k l n) := by
    induction n with
    | zero =>
      rw [spine_zero]; apply star_force hB (site_ne_pin l l)
      · simp [P,site_mem_guard_roots_iff hkp]
      · exact pin_mem_guard_roots_iff.mpr (mem_roleSites.mpr (by omega))
      · exact chainSide_pin_not ..
    | succ n ih =>
      rw [spine_succ]
      exact advance hj hjk hB hs hp (ih (by omega)) (spine_attach hkp hn) (spine_closed _ _ _)
        (l+n) (by simp [P]) (by omega)
  have arms (I : Finset (ℕ×ℕ)) : I ⊆ allArms m l h → StageForce W G P op (decorated k l h I) := by
    induction I using Finset.induction_on with
    | empty => intro _; simpa [decorated,bulk_empty] using skeleton (h-1) (by omega)
    | @insert u I hnew ih =>
      intro hI; obtain ⟨hi,hsub⟩ := insert_subset_iff.mp hI; obtain ⟨i,a⟩ := u
      unfold decorated; rw [bulk_insert]
      exact advance hj hjk hB hs hp (ih hsub) (arm_attach hkp hi hnew) (decorated_closed _ _ _ _)
        i (by simp [P]) le_rfl
  intro H hH b
  filter_upwards [arms _ Subset.rfl H hH b] with i hi
  obtain ⟨f,hf⟩ := hi; obtain ⟨hv,he⟩ := stage_cover (m:=m) (l:=l) (h:=h) hkp
  exact hf.finish (chain_tree hk hh).1.1 hv he

/-- The persistent `3 ≤ j ≤ k` stage. No strip exponent or power avoidance
hypothesis is needed, and all old short roots remain shared across the rows. -/
theorem long {j k : ℕ} {m : ℕ → ℕ} {l h : ℕ} {W : World} {G : Seq} {op : Bool}
    (hj : 3 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (hh : 0 < h) (hD : W.Dense G) (hB : W.Bounded G)
    (hs : AllSmall W G (j-1)) (hp : Persistent W G (pathForm j) op) :
    ∀ b, ∀ᶠ i in W.u.toFilter, AnyOcc (chain k m l h) (G i) b := by
  intro b
  exact (long_force (m:=m) (l:=l) hj hjk hk hh hB hs hp G (ref_self hD) b).mono fun _ hi ↦ ⟨op,hi⟩

end
end SC
