import Submission.GainRectangle

/-! # Simultaneous five-record identities on unrestricted sets of sites

No finiteness of transcendence degree and no measurability or internality of a
derivation are required. The polynomial identities and strict gaps are compact in
finite subsets of the sites; the two roles can even range over the entire field.
-/

namespace Erdos104.GlobalRecords

open Filter GainDerivative
variable (K : Type*) [Field K]

/-- A filter sampling every prescribed finite roster. -/
noncomputable abbrev U := Ultrafilter.of (atTop : Filter (Finset (Site K)))

abbrev Sample := Germ (U K : Filter (Finset (Site K))) K
abbrev Over := AlgebraicClosure (Sample K)

/-- Collect finite-family witnesses in a common algebraically closed field. -/
noncomputable abbrev collect : (Finset (Site K) → K) →+* Over K :=
  (algebraMap (Sample K) (Over K)).comp (Germ.coeRingHom (U K : Filter (Finset (Site K))))

/-- The fixed embedding of actual (possibly already nonstandard) coordinates. -/
noncomputable abbrev diag : K →+* Over K :=
  (collect K).comp (Pi.constRingHom _ _)

instance over_charZero [CharZero K] : CharZero (Over K) :=
  charZero_of_injective_ringHom (diag K).injective

theorem collect_eq {f g : Finset (Site K) → K} :
    collect K f = collect K g ↔ ∀ᶠ s in (U K : Filter (Finset (Site K))), f s = g s :=
  (algebraMap (Sample K) (Over K)).injective.eq_iff.trans Germ.coe_eq

omit [Field K] in
theorem every (p : Site K) : ∀ᶠ s in (U K : Filter (Finset (Site K))), p ∈ s :=
  (eventually_finset_mem_atTop p).filter_mono (Ultrafilter.of_le _)

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] [Algebra k K]

/-- There is a single pair of unary record assignments satisfying the five-record polynomial
on every true high accurately gauged pair in the entire arbitrary extension. Their first two
coordinates are the diagonal embeddings of the actual positions and the true gaps stay nonzero.
In particular no initial finite-window selection is needed in order to define these records. -/
theorem all_sites :
    ∃ a b : Site K → Fin 5 → Over K,
      (∀ p, a p 0 = diag K p.z ∧ a p 1 = diag K p.w) ∧
      (∀ q, b q 0 = diag K q.z ∧ b q 1 = diag K q.w) ∧
      ∀ p q, Good k p q → residual (a p) (b q) = 0 ∧ logGap (a p) (b q) ≠ 0 := by
  classical
  choose a b ha hb hpair using fun s : Finset (Site K) ↦
    five_records (k:=k) (id : Site K → Site K) id s s
  let ar (p : Site K) (i : Fin 5) (s : Finset (Site K)) := a s p i
  let br (p : Site K) (i : Fin 5) (s : Finset (Site K)) := b s p i
  refine ⟨fun p ↦ collect K ∘ ar p, fun q ↦ collect K ∘ br q, ?_, ?_, ?_⟩
  · intro p
    constructor
    · exact (collect_eq K).mpr ((every K p).mono (fun s hs ↦ (ha s p hs).1))
    · exact (collect_eq K).mpr ((every K p).mono (fun s hs ↦ (ha s p hs).2))
  · intro p
    constructor
    · exact (collect_eq K).mpr ((every K p).mono (fun s hs ↦ (hb s p hs).1))
    · exact (collect_eq K).mpr ((every K p).mono (fun s hs ↦ (hb s p hs).2))
  · intro p q hg
    have h := ((every K p).and (every K q)).mono (fun s ⟨hp,hq⟩ ↦ hpair s p hp q hq hg)
    constructor
    · rw [residual_map, ←(collect K).map_zero]
      exact (collect_eq K).mpr (h.mono fun _ hi ↦ hi.1)
    · change (collect K) _ - (collect K) _ ≠ 0
      rw [←map_sub, ←(collect K).map_zero, ne_eq, collect_eq]
      exact Ultrafilter.eventually_not.mp (h.mono fun _ hi ↦ hi.2)

end Erdos104.GlobalRecords
