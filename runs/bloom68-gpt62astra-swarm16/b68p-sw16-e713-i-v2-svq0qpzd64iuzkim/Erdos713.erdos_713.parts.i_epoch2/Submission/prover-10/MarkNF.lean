import Submission.MarkProjection
import Submission.NonFano13

/-! A finite lower bound for the marked non-Fano graph at characteristic-two orders. -/

open SimpleGraph Finset Function

namespace Erdos713.Mark

abbrev NFI := {p : Fin 15 × Fin 15 // p ∈ E713.pairs}

def nfEnds (i : NFI) (s : Bool) : Fin 15 := if s then i.1.2 else i.1.1

abbrev MarkNF (d : ℕ) := H nfEnds d

lemma base_nf : base nfEnds = E713.NF := by
  have h (a b) : (∃ i, a = nfEnds i false ∧ b = nfEnds i true) ↔ (a,b) ∈ E713.pairs := by
    constructor
    · rintro ⟨⟨⟨x,y⟩,hi⟩,rfl,rfl⟩
      exact hi
    · intro hh
      exact ⟨⟨(a,b),hh⟩,rfl,rfl⟩
  ext x y
  simp only [base,E713.NF,fromRel_adj,h]

lemma nf_bip (d : ℕ) : (MarkNF d).IsBipartite :=
  bip (fun (u : Fin 15) ↦ decide (u < 7)) (by decide)

open scoped Classical in
lemma nf_edges (d : ℕ) : 2 ≤ (MarkNF d).edgeFinset.card := by
  classical
  let c (i : Fin 15) : Center (Fin 15) NFI := .unary i
  let e (i : Fin 15) : Sym2 (Vertex (Fin 15) NFI d) := s(Sum.inl (c i).root,Sum.inl (c i).tip)
  have he (i) : e i ∈ (MarkNF d).edgeFinset := mem_edgeFinset.mpr (Arc.adj (Arc.mark (c i)))
  refine one_lt_card.mpr ⟨e 0,he _,e 1,he _, ?_⟩
  simp [e, c, Center.root, Center.tip]

lemma orbit_uniqueJoin (K : Type*) [Field K] [CharP K 2] : UniqueJoin (E713.orbit K) := by
  intro a b x y h₁ h₂ h₃ h₄
  by_cases h : a = b
  · exact Or.inl h
  · exact Or.inr <| E713.pl_unique h (E713.orbit_inc h₁) (E713.orbit_inc h₃)
      (E713.orbit_inc h₂) (E713.orbit_inc h₄)

lemma nf_cloned_free (K : Type*) [Field K] [CharP K 2] (d : ℕ) :
    (MarkNF d).Free (cloned d (E713.orbit K)) :=
  free_cloned (orbit_uniqueJoin K) (base_nf ▸ E713.orbit_free)

open scoped Classical in
lemma degree_cloned {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (w : V × Fin d) :
    (cloned d G).degree w = G.degree w.1 * d := by
  classical
  have heq : (cloned d G).neighborFinset w = G.neighborFinset w.1 ×ˢ univ := by
    ext x
    simp [cloned]
  rw [← card_neighborFinset_eq_degree, heq, card_product, card_neighborFinset_eq_degree,
    card_univ,Fintype.card_fin]

/-- `q=2^k` gives `d*q²` vertices and at least `(q−1) d² q² /2` edges. -/
lemma nf_peak (d k : ℕ) (hk : k ≠ 0) :
    d ^ 2 * ((2 : ℕ)^k)^2 * (2^k - 1) ≤
      2 * extremalNumber (d * (2^k)^2) (MarkNF d) := by
  classical
  let K := GaloisField 2 k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2^k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk
  let J := cloned d (E713.orbit K)
  have hh (w : (K × K) × Fin d) : d * (2^k-1) ≤ J.degree w := by
    have h := Nat.sub_le_of_le_add (E713.deg_lb w.1)
    rw [hc] at h
    rw [degree_cloned, mul_comm ((E713.orbit K).degree _)]
    exact Nat.mul_le_mul_left d h
  have hs := sum_le_sum (s := (univ : Finset ((K × K) × Fin d))) (fun w _ ↦ hh w)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, hc, sum_degrees_eq_twice_card_edges] at hs
  have hJ := card_edgeFinset_le_extremalNumber (nf_cloned_free K d)
  rw [Fintype.card_prod,Fintype.card_prod,hc,Fintype.card_fin] at hJ
  have hc' : 2^k * 2^k * d = d * (2^k)^2 := by ring
  rw [hc'] at hJ
  simp only [Nat.cast_id] at hs
  calc
    d^2 * ((2:ℕ)^k)^2 * (2^k-1) = (2^k * 2^k * d) * (d * (2^k - 1)) := by ring
    _ ≤ _ := hs.trans (Nat.mul_le_mul_left 2 hJ)

end Erdos713.Mark

#print axioms Erdos713.Mark.nf_edges
#print axioms Erdos713.Mark.nf_peak
