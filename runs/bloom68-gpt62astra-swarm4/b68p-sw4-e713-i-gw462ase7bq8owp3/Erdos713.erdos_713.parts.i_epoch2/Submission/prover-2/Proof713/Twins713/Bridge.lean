import Submission.Proof713.Seq713
import Submission.Proof713.Twins713.Threshold
import Submission.Proof713.Twins713.QuotientSeq

/-! # Extract the full doubled quotient of the critical, trimmed sequence -/

namespace Erdos713.Twins
open Filter Finset SimpleGraph
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V]

theorem cn_eq_common (G : SimpleGraph V) (x y : V) : cn G x y = Seq.common G x y := by
  ext; simp

theorem cg_eq_cd (G : SimpleGraph V) (x y : V) : cg G x y = Seq.cd G x y :=
  congrArg Finset.card (cn_eq_common G x y)

theorem excess_eq_exc (G : SimpleGraph V) (s : ℕ) : excess G s = Seq.exc G s := by
  simp only [excess, Seq.exc, Fintype.sum_prod_type, cg_eq_cd, ite_not]

theorem looseCount_eq_loose (G : SimpleGraph V) (δ : ℝ) : looseCount G δ = Seq.loose G δ :=
  congrArg Finset.card (loosePairs_eq_filter_inter G δ)

theorem flag_density (G : SimpleGraph V) :
    (#(flags G) : ℝ) / ((Fintype.card V : ℝ) * √(Fintype.card V)) = Seq.density G := by
  simp only [Seq.density, card_flags_eq_twice_edges, Nat.cast_mul, Nat.cast_ofNat]

variable {n : ℕ → ℕ}

/-- The vertex set of the extracted quotient at index `k` is definitionally a subtype
of `Fin (n k)`; it is not postulated nonempty at small indices. -/
abbrev selectedT (G : (k : ℕ) → SimpleGraph (Fin (n k))) :=
  Threshold.selected G fun k ↦ (G k).maxDegree
abbrev baseType (G : (k : ℕ) → SimpleGraph (Fin (n k))) (k : ℕ) :=
  Rep (seqMatching G (selectedT G) k)
abbrev base (G : (k : ℕ) → SimpleGraph (Fin (n k))) (k : ℕ) : SimpleGraph (baseType G k) :=
  seqQuotient G (selectedT G) k

/-- The double of the extracted graph lifts into the given host at every index. -/
theorem base_contained (G : (k : ℕ) → SimpleGraph (Fin (n k))) (k : ℕ) :
    Alias.double (base G k) ⊑ G k := seqQuotient_contained G _ k

/-- Output of twin extraction in the shared sequence API. -/
structure BaseProperties (G : (k : ℕ) → SimpleGraph (Fin (n k))) : Prop where
  twice_order_ratio : Tendsto (fun k ↦ 2 * (Fintype.card (baseType G k) : ℝ) / n k) atTop (𝓝 1)
  grows : Tendsto (fun k ↦ Fintype.card (baseType G k)) atTop atTop
  dense : Tendsto (fun k ↦ Seq.density (base G k)) atTop (𝓝 1)
  rare : Seq.Rare (n := fun k ↦ Fintype.card (baseType G k)) (fun k ↦ Seq.exc (base G k) 1) 2
  cap : Tendsto (fun k ↦ ((base G k).maxDegree : ℝ) / √(Fintype.card (baseType G k))) atTop (𝓝 1)
  contained : ∀ k, Alias.double (base G k) ⊑ G k

/-- Small `B₂`, near-equality of density and cap and negligible loose-root count
force an almost-spanning, almost extremal full double inside `G`. -/
theorem base_properties (G : (k : ℕ) → SimpleGraph (Fin (n k))) (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun k ↦ Seq.density (G k)) atTop (𝓝 (√2)))
    (he : Seq.Rare (n := n) (fun k ↦ Seq.exc (G k) 2) 2)
    (hcap : Tendsto (fun k ↦ ((G k).maxDegree : ℝ) / √(n k)) atTop (𝓝 (√2)))
    (hl : ∀ δ : ℝ, 0 < δ → Seq.Rare (n := n) (fun k ↦ Seq.loose (G k) δ) 2) :
    BaseProperties G := by
  let D := fun k ↦ (G k).maxDegree
  have hflag : ∀ k, (#(flags (G k)) : ℝ) / ((n k : ℝ)*√(n k)) = Seq.density (G k) :=
    fun k ↦ by simpa only [Fintype.card_fin] using flag_density (G k)
  have H : ThresholdHypotheses G D := ⟨hn, by simpa only [hflag] using hd, by
    simpa only [excess_eq_exc,Seq.Rare] using he, hcap,
    .of_forall (fun k x ↦ (G k).degree_le_maxDegree x), fun δ hδ ↦ by
    simpa only [looseCount_eq_loose, Seq.Rare] using hl δ hδ⟩
  have Q := quotient_sequence G D _ hn H.flags_lim H.excess_lim hcap H.selected_limits.1
    H.degree_le H.selected_limits.2
  refine ⟨Q.twice_order_ratio, Q.grows, ?_, ?_, Q.maxDegree_lim, base_contained G⟩
  · exact Q.flags_lim.congr (fun k ↦ flag_density (base G k))
  · simpa only [Seq.Rare, excess_eq_exc] using Q.excess_lim

#print axioms base_properties
end
end Erdos713.Twins
