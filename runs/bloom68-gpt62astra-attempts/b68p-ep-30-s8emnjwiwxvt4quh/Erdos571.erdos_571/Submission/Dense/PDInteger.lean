import Submission.Dense.PDWitness
import Submission.Extremal.F571OneNonroot

/-! Integer rooted densities, including the endpoint `α=1`. The legitimate
one-nonroot extraction is enough; no iteration through an isolated root and
no extraction from a general finite forbidden family is used. -/
namespace PP.PD
open SimpleGraph BC
noncomputable section
open Classical

/-- The one-nonroot (biclique-power) case of the KST series. The upper
bound holds for every positive `t`; the lower is supplied by `Witness.lower`
just as in the noninteger case. The base is fixed independently of `t`. -/
theorem integer_rooted (k : ℕ) (hk : 0 < k) : RootedAt (1/(k : ℝ)) := by
  obtain ⟨r,T,tree,he,hbal⟩ := Caterpillar.exists_balanced_tree (by decide : 0 < 1) hk
  have hc : k+1=r+1 := by simpa only [Vertex,Fintype.card_sum,Fintype.card_fin,he] using tree.card_edgeFinset
  refine ⟨r,1,k,T,⟨by decide,hk,tree.connected,tree.isBipartite,he,hbal,0,?_⟩,by norm_num⟩
  intro t ht
  simpa only [Family571.oneNonroot_extremal_eq T ht] using Family571.powerFamily_upper T tree he (by omega) hk ht

theorem integer_density (k : ℕ) (hk : 0 < k) : TargetAt (2-1/(k : ℝ)) := (integer_rooted k hk).target

theorem exponent_one : TargetAt 1 := by convert integer_density 1 one_pos using 1; norm_num

end
end PP.PD
