import Submission.CorePack
import Submission.CoreAssemble
import Submission.PathBound
import Submission.CoreParam
import Submission.CostLogBound

/-! # Linear cycle and edge decompositions of cut-dense cores

A small reservoir routes a bounded-congestion path partition of its complement.
All residual crossing edges form a bipartite graph; for the residual internal
edges of the reservoir use the logarithmic bound on its smaller vertex set.
-/

namespace EG184
open SimpleGraph
open scoped Classical

private theorem core_clean_remainder {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t A : ℕ}
    (hG : CutDense G t) (ht : 1 ≤ t) (hA : 10^8 ≤ A) (hta : t ≤ A)
    (hlo : A^16 ≤ Fintype.card V) (hhi : Fintype.card V ≤ A^17)
    :
    ∃ R : Finset V, R.card ≤ Fintype.card V / A ∧
      ∃ K : SimpleGraph (R : Set V), cost G ≤ 6 * Fintype.card V + cost K := by
  obtain ⟨R, hR, route⟩ := hG.exists_core_routes ht A hA hta hlo hhi
  obtain ⟨r, a, b, p, F, hr, hFc, hp, he, hF, hFp, hpp, hcover⟩ :=
    exists_path_decomp (G.induce (↑Rᶜ : Set V))
  have hcard : Fintype.card (↑Rᶜ : Set V) ≤ Fintype.card V :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  let x (i : Fin r) := (a i : V)
  let y (i : Fin r) := (b i : V)
  have ends (i : Fin r) : x i ∉ R ∧ y i ∉ R ∧ x i ≠ y i :=
    ⟨Finset.mem_compl.mp (a i).property, Finset.mem_compl.mp (b i).property,
      Subtype.val_injective.ne (hp i).2⟩
  have load (v : V) : (Finset.univ.filter (fun i => x i = v)).card +
      (Finset.univ.filter (fun i => y i = v)).card ≤ 4 := by
    by_cases hv : v ∈ Rᶜ
    · let w : (↑Rᶜ : Set V) := ⟨v, hv⟩
      have ha (i) : x i = v ↔ a i = w := (@Subtype.ext_iff V _ (a i) w).symm
      have hb (i) : y i = v ↔ b i = w := (@Subtype.ext_iff V _ (b i) w).symm
      simpa only [ha, hb] using he w
    · have ha (i) : x i ≠ v := fun h => hv (h ▸ (a i).property)
      have hb (i) : y i ≠ v := fun h => hv (h ▸ (b i).property)
      simp [ha, hb]
  obtain ⟨q, hq, hqq⟩ := route r x y (by omega) ends load
  have hbip (H : SimpleGraph V) (h : ∃ c : V → Bool, ∀ {x y}, H.Adj x y → c x ≠ c y) :
      cost H ≤ 2 * Fintype.card V := by
    obtain ⟨D, hD, hc⟩ := (exists_parts_card_le_iff H _).mpr (exists_bip_decomposition H h)
    exact (cost_le hD).trans hc
  obtain ⟨K, hK⟩ := cost_core_assemble G R hbip r a b p F hp hF hFp hpp hcover q hq hqq
  exact ⟨R, hR, K, by omega⟩

/-- A sufficiently large core of inverse cut-density `t` costs at most seven pieces per vertex. -/
theorem cost_cutDense {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (hG : CutDense G t) (ht : 1 ≤ t)
    (hbase : (10^8)^16 ≤ Fintype.card V) (ht16 : t^16 ≤ Fintype.card V) :
    cost G ≤ 7*Fintype.card V := by
  obtain ⟨a, ha, hta, hlo, hhi, budget⟩ := exists_core_param_residual hbase ht16
  obtain ⟨R, hR, K, hK⟩ := core_clean_remainder hG ht ha hta hlo hhi
  have hsmall : cost K ≤ Fintype.card V := (cost_le_log_bound K).trans (by
    simpa only [Finset.coe_sort_coe, Fintype.card_coe] using budget _ hR)
  omega

end EG184
