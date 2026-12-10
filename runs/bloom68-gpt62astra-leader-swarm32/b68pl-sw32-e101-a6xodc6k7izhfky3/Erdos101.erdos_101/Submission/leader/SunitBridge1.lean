import Submission.AdelicGain15

namespace Erdos101.SunitBridge1

open IsDedekindDomain NumberField

theorem c4_le_one_of_mem_unit {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {ga gb gc gd : Kˣ}
    (h : ga * gd / (gb * gc) ∈ S.unit K) (v : FinitePlace K)
    (hv : v ∉ hS.toFinset.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) :
    v ((ga : K) * (gd : K) / ((gb : K) * (gc : K))) ≤ 1 := by
  have hout : v.maximalIdeal ∉ S := fun hin =>
    hv (Finset.mem_map.mpr ⟨v.maximalIdeal, hS.mem_toFinset.mpr hin, FinitePlace.mk_maximalIdeal v⟩)
  have hval := h v.maximalIdeal hout
  simp only [Units.val_div_eq_div_val, Units.val_mul] at hval
  apply le_of_eq
  rw [← FinitePlace.norm_embedding_eq v, FinitePlace.norm_embedding', hval, map_one, NNReal.coe_one]

end Erdos101.SunitBridge1
