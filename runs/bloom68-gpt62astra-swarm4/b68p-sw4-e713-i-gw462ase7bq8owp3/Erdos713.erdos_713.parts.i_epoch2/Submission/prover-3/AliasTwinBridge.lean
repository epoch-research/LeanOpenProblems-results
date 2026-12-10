import Submission.Twins713.Bridge
import Submission.AliasFillSeq
import Submission.AliasDLift
import Submission.LatinExtract713.LimitSeq

/-! # The twin quotient of a trimmed critical host

`quotient_of_trimmed` gives the estimates on `J k := Twins.base C k`, whose
vertex type `Twins.baseType C k` may vary with `k`. `exists_quotient_of_trimmed`
exposes the varying finite types and graphs as existential witnesses.
`midpoint_absurd_trimmed` uses the spanning core of the same quotient: the
density is taken on the core, but the excess and sharp maximum degree are taken on `J`.
-/

namespace Erdos713.AliasTwinBridge
open Filter SimpleGraph
open scoped Classical Topology

/-- The twin quotient has a decidable adjacency test on full blocks. The
Latin terminal, stated for an arbitrary graph, uses classical decidability.
They compute the same maximum degree. -/
private theorem cap_for_terminal {R : ℕ → Type*} [∀ k, Fintype (R k)]
    (J : (k : ℕ) → SimpleGraph (R k)) (dec : ∀ k, DecidableRel (J k).Adj)
    (h : Tendsto (fun k ↦ (@SimpleGraph.maxDegree _ (J k) _ (dec k) : ℝ) /
      Real.sqrt (Fintype.card (R k))) atTop (𝓝 1)) :
    Tendsto (fun k ↦
      (@SimpleGraph.maxDegree _ (J k) _ (fun x y ↦ Classical.propDecidable ((J k).Adj x y)) : ℝ) /
      Real.sqrt (Fintype.card (R k))) atTop (𝓝 1) := by
  have hdec : dec = fun k x y ↦ Classical.propDecidable ((J k).Adj x y) := Subsingleton.elim _ _
  subst dec
  exact h

variable {n : ℕ → ℕ} (C : (k : ℕ) → SimpleGraph (Fin (n k)))
    (hn : Tendsto n atTop atTop)
    (hf : ∀ᶠ k in atTop, Alias.H.Free (C k))
    (hd : Tendsto (fun k ↦ Seq.density (C k)) atTop (𝓝 (Real.sqrt 2)))
    (he : Seq.Rare (n := n) (fun k ↦ Seq.exc (C k) 2) 2)
    (hΔ : Tendsto (fun k ↦ ((C k).maxDegree : ℝ) / Real.sqrt (n k)) atTop (𝓝 (Real.sqrt 2)))
    (hcap : ∀ k x, ((Seq.nbr (C k) x).card : ℝ) ≤ 2 * Real.sqrt (n k))

include hn hf hd he hΔ hcap

/-- The quotient has `2 * card / n → 1`, growing order, density tending to one,
rare ordered excess above one and normalized maximum degree tending to one.
Its full double is contained in the given host at every index. -/
theorem quotient_of_trimmed : Twins.BaseProperties C :=
  Twins.base_properties C hn hd he hΔ fun _ hδ ↦
    AliasFill.loose_rare_of_free C hn hd he (.of_forall hcap) hf hδ

/-- The same quotient with the witnesses exposed, without requiring a consumer
of this interface to unfold the representative subtype or choose an adjacency
test for it. No nonemptiness of `R k` is required. -/
theorem exists_quotient_of_trimmed :
    ∃ (R : ℕ → Type) (_ : ∀ k, Fintype (R k)) (J : (k : ℕ) → SimpleGraph (R k)),
      Tendsto (fun k ↦ 2 * (Fintype.card (R k) : ℝ) / (n k : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ Fintype.card (R k)) atTop atTop ∧
      Tendsto (fun k ↦ Seq.density (J k)) atTop (𝓝 1) ∧
      Seq.Rare (n := fun k ↦ Fintype.card (R k)) (fun k ↦ Seq.exc (J k) 1) 2 ∧
      Tendsto (fun k ↦ ((J k).maxDegree : ℝ) / Real.sqrt (Fintype.card (R k))) atTop (𝓝 1) ∧
      ∀ k, Alias.double (J k) ⊑ C k := by
  have Q := quotient_of_trimmed C hn hf hd he hΔ hcap
  refine ⟨Twins.baseType C, fun k ↦ inferInstanceAs (Fintype (Twins.baseType C k)),
    Twins.base C, Q.twice_order_ratio, Q.grows, Q.dense, Q.rare, ?_, Q.contained⟩
  exact cap_for_terminal (Twins.base C)
    (fun k ↦ inferInstanceAs (DecidableRel (Twins.base C k).Adj)) Q.cap

/-- No trimmed critical H-free sequence can have host orders asymptotic to
`4 * 4^(t k)`. The D-lift excludes a copy in the quotient core, whereas the
midpoint theorem forces a copy there. -/
theorem midpoint_absurd_trimmed {t : ℕ → ℕ}
    (horder : Tendsto (fun k ↦ (n k : ℝ) / (4 * (4 : ℝ) ^ t k)) atTop (𝓝 1)) : False := by
  obtain ⟨R, fR, J, hr, hm, hdJ, heJ, hΔJ, hsub⟩ :=
    exists_quotient_of_trimmed C hn hf hd he hΔ hcap
  have P := AliasDLift.prune_of_host J hm hdJ heJ hf (.of_forall hsub)
  have hcopy := LatinExtract.eventually_contains_seq_core hn hr horder
    (.of_forall P.le) P.dense heJ hΔJ
  obtain ⟨k, hfree, hD⟩ := (P.free.and hcopy).exists
  exact hfree hD

end Erdos713.AliasTwinBridge
