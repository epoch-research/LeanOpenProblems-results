import Submission.LowerFree
import Submission.LowerPadding

/-! The algebraic lower bound for the clean power of a bipartite shape. -/

namespace E571
open Lower

/-- A fixed clean power is absent in graphs of the required density for all
sufficiently large orders. No balance or non-isolation hypothesis is needed. -/
theorem shape_lower (T : Shape) (hu : 0 < Fintype.card T.U)
    (hue : Fintype.card T.U ≤ Fintype.card T.E) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), ¬ T.Copy t G ∧
        c * (n : ℝ) ^ (2 - (Fintype.card T.U : ℝ)/(Fintype.card T.E : ℝ)) ≤ G.edgeFinset.card := by
  classical
  obtain ⟨p,hp,t,ht,q₀,hfun⟩ := good_functions T hu hue
  let : Fact p.Prime := ⟨hp⟩
  let a := Fintype.card T.U
  let b := Fintype.card T.E
  have hb : 0 < b := hu.trans_le hue
  have hab : a ≤ b := hue
  let D := 2*p^b
  have hD : 0 < D := Nat.mul_pos (by decide) (Nat.pow_pos hp.pos)
  refine ⟨t,ht,((D : ℝ)^exponent a b)⁻¹, inv_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hD) _), ?_⟩
  filter_upwards [field_order hp.one_lt hb q₀ (Fintype.card (T.Vert t))] with n hn
  obtain ⟨k,hk,hbig,hsize,hfit,hratio⟩ := hn
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = p^k := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk
  obtain ⟨g,hfree⟩ := hfun F (hq ▸ hbig)
  let W := WV T.U (Tail T) F
  let G : SimpleGraph W := host g
  let : DecidableRel G.Adj := Classical.decRel _
  have hax : Fintype.card (Ax T.U (Tail T)) = b := by simp [Ax,Tail,b,Nat.add_sub_of_le hue]
  have hW : Fintype.card W = 2*(p^k)^b := by simp only [W, WV, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, hax, hq]
  have hG : G.edgeFinset.card = (p^k)^(b+(b-a)) := by
    rw [show G.edgeFinset.card = _ from card_host g, hq]
    congr 1
    change Fintype.card (Ax T.U (Tail T) ⊕ Tail T) = _
    rw [Fintype.card_sum, hax, Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := Fin n) (by simpa [hW] using hfit)
  refine ⟨G.map e, inferInstance, fun h => hfree (copy_of_padding T t G e (hW ▸ hsize) h), ?_⟩
  calc
    _ ≤ (((p^k)^(b+(b-a)) : ℕ) : ℝ) := compare_edges hab hb hD hratio
    _ = _ := by rw [SimpleGraph.card_edgeFinset_map, hG]

end E571
