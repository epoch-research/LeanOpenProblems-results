import Submission.E101.Linear.BundleErgodic

/-! # Countable group laws given only modulo null sets

Even the base action can be given by measurable probability-preserving
versions. Change them simultaneously on one null set. On a strict base,
a projective change given by a.e. cocycle identities can likewise be made
strict without changing a single law. Do **not** independently redefine
individual maps off unrelated conull sets. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Set Filter Function
open scoped Classical
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- No standard Borel hypothesis here; null exceptional sets can be enlarged
to measurable null sets before taking the safe part of the orbit. -/
theorem strict_base (s : Cell → Ω → Ω) (mp : ∀ g, MeasurePreserving (s g) μ μ)
    (zero : ∀ᵐ z ∂μ, s 0 z = z) (add : ∀ g h : Cell, ∀ᵐ z ∂μ, s (g+h) z = s g (s h z)) :
    ∃ t : Cell → Ω → Ω, (∀ᵐ z ∂μ, ∀ g, t g z = s g z) ∧ (∀ g, MeasurePreserving (t g) μ μ) ∧
      (∀ z, t 0 z = z) ∧ ∀ g h z, t (g+h) z = t g (t h z) := by
  let P z := s 0 z = z ∧ ∀ g h, s (g+h) z = s g (s h z)
  have hp : ∀ᵐ z ∂μ, P z := zero.and (ae_all_iff.mpr fun g => ae_all_iff.mpr (add g))
  obtain ⟨N,hN,mN,nN⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let Good z := z ∉ N ∧ ∀ g, s g z ∉ N
  have mg : MeasurableSet {z | Good z} := (mN.mem.not.and (Measurable.forall fun g => (mN.mem.comp (mp g).measurable).not)).setOf
  have hn : ∀ᵐ z ∂μ, z ∉ N := by simpa only [ae_iff,not_not,ofPred_mem_eq] using nN
  have full : ∀ᵐ z ∂μ, Good z := hn.and (ae_all_iff.mpr fun g => (mp g).quasiMeasurePreserving.tendsto_ae hn)
  have ok z (h : Good z) : P z := by_contra fun n => h.1 (hN n)
  have forward g z (h : Good z) : Good (s g z) := ⟨h.2 g,fun a => (ok z h).2 a g ▸ h.2 (a+g)⟩
  let t g z := if Good z then s g z else z
  have eqn : ∀ᵐ z ∂μ, ∀ g, t g z = s g z := full.mono fun z hz g => if_pos hz
  refine ⟨t,eqn,fun g => ⟨(mp g).measurable.ite mg measurable_id,(Measure.map_congr (eqn.mono fun _ h => h g)).trans (mp g).map_eq⟩,
    fun z => ?_,fun g h z => ?_⟩
  · by_cases hz : Good z; · exact (if_pos hz).trans (ok z hz).1
    exact if_neg hz
  · by_cases hz : Good z
    · simp only [t,if_pos hz,if_pos (forward h z hz),(ok z hz).2]
    · simp [t,hz]

/-- Convenience constructor for the base typeclass, with no quotienting of
samples. Every old a.e. factor and cocycle statement can be transferred on
the common version-equality set. -/
abbrev actionOf (t : Cell → Ω → Ω) (zero : ∀ z, t 0 z = z) (add : ∀ g h z, t (g+h) z = t g (t h z)) : AddAction Cell Ω :=
  { vadd := t, zero_vadd := zero, add_vadd := add }

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]

theorem strict_change {G : Type*} [Group G] [MeasurableSpace G] (D : Bundle.ErgodicLaw μ) (u : Cell → Ω → G)
    (mu : ∀ g, Measurable (u g)) (zero : ∀ᵐ z ∂μ, u 0 z = 1)
    (add : ∀ g h : Cell, ∀ᵐ z ∂μ, u (g+h) z = u g (h +ᵥ z) * u h z) :
    ∃ v : Cell → Ω → G, (∀ g, Measurable (v g)) ∧ (∀ᵐ z ∂μ, ∀ g, v g z = u g z) ∧
    (∀ z, v 0 z = 1) ∧ ∀ g h z, v (g+h) z = v g (h +ᵥ z) * v h z := by
  obtain ⟨s,ms,full,inv,ok⟩ := Bundle.exists_invariant_good D (zero.and (ae_all_iff.mpr fun g => ae_all_iff.mpr (add g)))
  let v g z := if z ∈ s then u g z else 1
  refine ⟨v,fun g => (mu g).ite ms measurable_const,full.mono fun z hz _ => if_pos hz,fun z => ?_,fun g h z => ?_⟩
  · by_cases hz : z ∈ s; · exact (if_pos hz).trans (ok z hz).1
    exact if_neg hz
  · by_cases hz : z ∈ s
    · simp only [v,if_pos hz,if_pos ((inv h z).2 hz),(ok z hz).2]
    · simp [v,hz,mt (inv h z).1 hz]

end
end E101.Camera.Breadth
