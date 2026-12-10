import Submission.ExpansionLoss

/-! # Residual inside an expander core after routing

The surviving graph uses exactly the unused core edges. It is an induced subtype graph, so an
O(order) result there charges only the number of core vertices. -/
namespace Erdos184.ResidualCore
open SimpleGraph Finset
variable {V : Type*}

abbrev resid (G : SimpleGraph V) (C : Finset V) (E : Finset (Sym2 V)) : SimpleGraph C :=
  (G.deleteEdges (E : Set (Sym2 V))).induce (C : Set V)

def hom (G : SimpleGraph V) (C : Finset V) (E : Finset (Sym2 V)) : resid G C E →g G :=
  ⟨Subtype.val, fun h ↦ (SimpleGraph.deleteEdges_adj.mp h).1⟩

lemma hom_inj (G : SimpleGraph V) (C : Finset V) (E : Finset (Sym2 V)) :
    Function.Injective (hom G C E) := Subtype.val_injective

lemma image_edges (G : SimpleGraph V) (C : Finset V) (E : Finset (Sym2 V)) :
    Sym2.map (hom G C E) '' (resid G C E).edgeSet = (G.between C C).edgeSet \ (E : Set (Sym2 V)) := by
  let f : ↥C ↪ V := .subtype _
  change f.sym2Map '' (resid G C E).edgeSet = _
  rw [← SimpleGraph.edgeSet_map]
  ext z
  induction z using Sym2.ind with | h x y =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj, Set.mem_sdiff,
      SimpleGraph.between_adj, SetLike.mem_coe, or_self]
    constructor
    · rintro ⟨a,b,hab,hax,hby⟩
      have h' : G.Adj (f a) (f b) ∧ s(f a,f b) ∉ E := SimpleGraph.deleteEdges_adj.mp hab
      subst x; subst y
      exact ⟨⟨h'.1, a.property, b.property⟩, h'.2⟩
    · rintro ⟨⟨hxy,hx,hy⟩,hE⟩
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,SimpleGraph.deleteEdges_adj.mpr ⟨hxy,hE⟩,rfl,rfl⟩

/-- Exact updated expansion value for the residual core on its smaller vertex type. -/
theorem expands [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {s b : ℕ}
    (hg : ExpansionLoss.Expands G C s) (E : Finset (Sym2 V))
    (hle : ∀ x ∈ C, (E.filter (fun e ↦ x ∈ e)).card ≤ b) :
    ExpansionLoss.Expands (resid G C E) univ (s-b) :=
  ExpansionLoss.induce_univ <| ExpansionLoss.deleteEdges hg E hle

/-- Transport numerical growth hypotheses from the ambient graph to the possibly smaller core.
The denominator is enlarged by a factor four; any fixed safety exponent `R` is permitted. -/
theorem local_scale {n c s b A R : ℕ} (hs : n ≤ A*s) (hc : s ≤ c) (hcn : c ≤ n)
    (hpow : A^(2*R+1) ≤ n) (hA : 64 ≤ A) (hlog : Nat.log 2 n + 1 ≤ A)
    (hb : 2*b ≤ s) :
    64 ≤ 4*A ∧ Nat.log 2 c + 1 ≤ 4*A ∧ c ≤ (4*A)*(s-b) ∧ (4*A)^R ≤ c := by
  have hpos : 0 < A := by omega
  have hlog' := Nat.log_mono_right (b := 2) hcn
  have hb' : s ≤ 2*(s-b) := by omega
  have hs' := hs.trans <| Nat.mul_le_mul_left A hb'
  have hp : A^(2*R) ≤ c := by
    apply Nat.le_of_mul_le_mul_left (c := A) _ hpos
    calc A * A ^ (2*R) = A ^ (2*R+1) := (pow_succ' A (2*R)).symm
         _ ≤ n := hpow
         _ ≤ A*s := hs
         _ ≤ A*c := Nat.mul_le_mul_left A hc
  have h4a : 4*A ≤ A*A := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, by omega, by nlinarith, ?_⟩
  calc (4*A)^R ≤ (A*A)^R := Nat.pow_le_pow_left h4a R
       _ = A^(2*R) := by rw [pow_mul, pow_two]
       _ ≤ c := hp

end Erdos184.ResidualCore
