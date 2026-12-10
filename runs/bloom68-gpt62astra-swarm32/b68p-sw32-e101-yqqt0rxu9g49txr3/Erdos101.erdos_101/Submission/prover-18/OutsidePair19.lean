import Submission.OrdinaryRosterAPI29

/-! An outside witness in every nonzero projection of a spanning ordinary chart.
The event is the *whole* good sample: no distinguished positive cell needs to be
carried through selection of a quotient component. No measurable choice of labels. -/
namespace E101OutsidePair19
open Erdos101.Ordinary29 MeasureTheory Set
variable {K V U Ω : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)

/-- For any full-span quartet layout with the true row relations, every proper
linear test sees at least two distinct slopes among its nonzero columns. This holds
also in quotient rank one and does NOT require independence of the quotient columns. -/
theorem exists_pair {ω : Ω} (raw : ℕ → V) {π : V →ₗ[K] U} (nonzero : π ≠ 0)
    (span : Submodule.span K (raw '' O.layout.line ω) = ⊤)
    (participates : ∀ i ∈ O.layout.line ω, ∃ e ∈ O.layout.event ω, ∃ k, O.layout.edge ω e k = i)
    (rows : ∀ e ∈ O.layout.event ω, ∀ i j k : Fin 4, i≠j → i≠k → j≠k →
      ∃ a b : Kˣ, raw (O.layout.edge ω e k) = (a:K) • raw (O.layout.edge ω e i) + (b:K) • raw (O.layout.edge ω e j)) :
    ∃ i ∈ O.layout.line ω, π (raw i) ≠ 0 ∧ ∃ j ∈ O.layout.line ω, π (raw j) ≠ 0 ∧ O.layout.m ω i < O.layout.m ω j := by
  classical
  obtain ⟨i,hi,hn⟩ : ∃ i ∈ O.layout.line ω, π (raw i) ≠ 0 := by
    by_contra! h
    apply nonzero
    apply LinearMap.ker_eq_top.mp; apply top_le_iff.mp; rw [← span]
    exact Submodule.span_le.mpr (by rintro _ ⟨j,hj,rfl⟩; exact h j hj)
  obtain ⟨e,he,k,hk⟩ := participates i hi
  obtain ⟨j,hj,hout⟩ : ∃ j : Fin 4, j ≠ k ∧ π (raw (O.layout.edge ω e j)) ≠ 0 := by
    by_contra! h
    obtain ⟨a,b,hab,hak,hbk⟩ : ∃ a b : Fin 4, a≠b ∧ a≠k ∧ b≠k := by
      fin_cases k
      · exact ⟨1,2,by decide⟩
      · exact ⟨0,2,by decide⟩
      · exact ⟨0,1,by decide⟩
      · exact ⟨0,1,by decide⟩
    obtain ⟨c,d,H⟩ := rows e he a b k hab hak hbk
    exact hn (by rw [← hk,H,map_add,map_smul,map_smul,h _ hak,h _ hbk,smul_zero,smul_zero,zero_add])
  have hjLive := O.layout.live ω e he j
  have tj := O.types ω e he j
  have tk := hk ▸ O.types ω e he k
  rcases lt_or_gt_of_ne hj with hjk|hkj
  · have hg := O.gap ω _ hjLive _ hi (by simpa only [tj,tk] using hjk)
    exact ⟨_,hjLive,hout,_,hi,hn,sub_pos.mp (O.gap_pos.trans_le hg)⟩
  · have hg := O.gap ω _ hi _ hjLive (by simpa only [tk,tj] using hkj)
    exact ⟨_,hi,hn,_,hjLive,hout,sub_pos.mp (O.gap_pos.trans_le hg)⟩

end E101OutsidePair19
