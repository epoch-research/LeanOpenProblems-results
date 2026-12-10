import Submission.Compiler713.BareLift
import Submission.Compiler713.BinaryPeak
import Submission.Rigidity713.Dip

/-! # From robust capacity-28 bags to dyadic rigidity

All degrees used for trimming are degrees in the original base. We isolate low-degree
vertices, without changing the base's vertex type or requiring an iterative core. The
complete cross-tiles and robust intra-bag buses force the trimmed base to be an ordinary
linear split-Fano-free graph, to which the density rigidity theorem applies.
-/

open Finset SimpleGraph
open scoped Classical

namespace Compiler713.Bare

variable {m : ℕ}

/-- Keep an edge precisely when both its endpoints had degree at least 9 in `Y`. -/
noncomputable def trim9 (Y : SimpleGraph (Fin m)) [DecidableRel Y.Adj] : SimpleGraph (Fin m) where
  Adj u v := Y.Adj u v ∧ 9 ≤ Y.degree u ∧ 9 ≤ Y.degree v
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

theorem trim9_le (Y : SimpleGraph (Fin m)) [DecidableRel Y.Adj] : trim9 Y ≤ Y := fun _ _ h => h.1

/-- Each lost edge is incident to a vertex of degree at most 8. Counting such incidences
only overcounts the loss, including when a deleted edge has two low-degree endpoints. -/
theorem trim9_loss (Y : SimpleGraph (Fin m)) [DecidableRel Y.Adj] :
    Y.edgeFinset.card ≤ (trim9 Y).edgeFinset.card + 8*m := by
  let low := (univ : Finset (Fin m)).filter (fun v => Y.degree v < 9)
  let lost := low.biUnion (fun v => Y.incidenceFinset v)
  have cover : Y.edgeFinset ⊆ (trim9 Y).edgeFinset ∪ lost := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro he
      have uv : Y.Adj u v := Y.mem_edgeSet.mp (mem_edgeFinset.mp he)
      by_cases hu : Y.degree u < 9
      · exact mem_union_right _ <| mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩,
          (Y.mem_incidenceFinset _ _).mpr (Y.mk'_mem_incidenceSet_left_iff.mpr uv)⟩
      by_cases hv : Y.degree v < 9
      · exact mem_union_right _ <| mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩,
          (Y.mem_incidenceFinset _ _).mpr (Y.mk'_mem_incidenceSet_right_iff.mpr uv)⟩
      exact mem_union_left _ <| mem_edgeFinset.mpr <| (trim9 Y).mem_edgeSet.mpr
        (show (trim9 Y).Adj u v from ⟨uv, le_of_not_gt hu, le_of_not_gt hv⟩)
  have hl : low.card ≤ m := by simpa only [Fintype.card_fin] using low.card_le_univ
  have hbound : lost.card ≤ 8*m := calc
    _ ≤ ∑ v ∈ low, (Y.incidenceFinset v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ low, 8 := sum_le_sum fun v hv => by
      rw [Y.card_incidenceFinset_eq_degree]
      exact Nat.le_of_lt_succ (mem_filter.mp hv).2
    _ ≤ _ := by simp only [sum_const, smul_eq_mul]; omega
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left hbound _))

/-- Absorb an `8*m` error in the *edge count* (thus `16*m` in twice the edge count).
The threshold leaves room between the two fixed relative deficits. -/
private theorem dense_after_trim {E E' : ℕ} (hm : 10^250 ≤ m) (hloss : E ≤ E' + 8*m)
    (he : (1-1e-121)*(m:ℝ)*Real.sqrt m ≤ 2*(E:ℝ)) :
    ((10:ℝ)^120-1)*m*Real.sqrt m ≤ (10:ℝ)^120*2*(E':ℝ) := by
  have hm' : (10:ℝ)^250 ≤ m := by exact_mod_cast hm
  have hr : (10:ℝ)^125 ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (by
    calc ((10:ℝ)^125)^2 = 10^250 := by norm_num
         _ ≤ _ := hm')
  have hL : (E:ℝ) ≤ E' + 8*(m:ℝ) := by exact_mod_cast hloss
  have hm0 := Nat.cast_nonneg (α:=ℝ) m
  have hbudget := mul_le_mul_of_nonneg_left hr hm0
  linarith only [he, hL, hbudget, hm0]

/-- Throughout this window, `√m` lies between `1.4·2^k` and `1.5·2^k`.
It cannot be within the rigidity theorem's factor `10/9` of *any* dyadic power. -/
theorem no_close_power_in_dip (k : ℕ) (hlo : 1.99 * ((2:ℝ)^k)^2 ≤ m)
    (hhi : (m:ℝ) ≤ 2.01 * ((2:ℝ)^k)^2) :
    ¬ ∃ j : ℕ, 9 * Real.sqrt m ≤ 10 * (2:ℝ)^j ∧ 9 * (2:ℝ)^j ≤ 10 * Real.sqrt m := by
  rintro ⟨j, h₁, h₂⟩
  have hpos : 0 < (2:ℝ)^k := by positivity
  have hs := sq_nonneg ((2:ℝ)^k)
  have lower : 1.4 * (2:ℝ)^k ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hlo, hs])
  have upper : Real.sqrt m ≤ 1.5 * (2:ℝ)^k :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hhi, hs]⟩
  rcases le_or_gt j k with hj | hj
  · have hle : (2:ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) hj
    linarith only [h₁, lower, hle, hpos]
  · have hge : (2:ℝ)^(k+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj
    rw [pow_succ] at hge
    linarith only [h₂, upper, hge, hpos]

section Contraction

variable {V : Type*} (G : SimpleGraph V) (Y : SimpleGraph (Fin m)) [DecidableRel Y.Adj]
    (bag : Fin m × Fin 28 ↪ V)
    (hG : S.Free G)
    (cross : ∀ {i j : Fin m × Fin 28}, Y.Adj i.1 j.1 → G.Adj (bag i) (bag j))
    (rob : ∀ {i j : Fin m × Fin 28}, i.1=j.1 → i≠j → Robust G 57 K₀ (bag i) (bag j))

include hG cross rob

omit [DecidableRel Y.Adj] in
/-- Already the untrimmed base is split-Fano-free. -/
theorem contract_B_free : Rigidity713.B.Free Y := by
  intro bad
  obtain ⟨p, l, hsep, hinc⟩ := (logical_iff Y).mp bad
  let v : Point ⊕ Line ↪ Fin m := ⟨Sum.elim p l, by
    rintro (i|k) (j|s) h
    · exact congrArg Sum.inl (p.injective h)
    · exact (hsep i s h).elim
    · exact (hsep j k h.symm).elim
    · exact congrArg Sum.inr (l.injective h)⟩
  exact hG (from_B G Y bag cross rob v hinc)

/-- A square surviving the trim would have degree at least 9 at its first vertex *in
`Y`*, which is the degree required by `from_square`. -/
theorem contract_linear : Rigidity713.Linear (trim9 Y) := by
  apply (Rigidity713.linear_iff_C4free _).mpr
  rintro ⟨c⟩
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (@finSumFinEquiv 2 2).symm
  let a : Fin 4 ↪ Fin m := e.toEmbedding.trans c.toEmbedding
  have adj : ∀ i j : Fin 4, i.val<2 → 2≤j.val →
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (e i) (e j) := by
    dsimp only [e, completeBipartiteGraph]
    decide
  have sq (i j : Fin 4) (hi : i.val < 2) (hj : 2 ≤ j.val) : (trim9 Y).Adj (a i) (a j) :=
    c.toHom.map_adj (adj i j hi hj)
  exact hG (from_square G Y bag cross rob a (fun i j hi hj => (sq i j hi hj).1)
    (sq 0 2 (by decide) (by decide)).2.1)

/-- The loss and both ordinary forbidden-subgraph conditions, on the same `Fin m`. -/
theorem contract_trim : Rigidity713.B.Free (trim9 Y) ∧ Rigidity713.Linear (trim9 Y) ∧
    Y.edgeFinset.card ≤ (trim9 Y).edgeFinset.card + 8*m :=
  ⟨fun bad => contract_B_free G Y bag hG cross rob (bad.mono_right (trim9_le Y)),
    contract_linear G Y bag hG cross rob, trim9_loss Y⟩

/-- A near-dense contracted base must have order whose square root is near a dyadic power. -/
theorem contract_close_power (hm : 10^250 ≤ m)
    (he : (1-1e-121)*(m:ℝ)*Real.sqrt m ≤ 2*(Y.edgeFinset.card:ℝ)) :
    ∃ j : ℕ, 9 * Real.sqrt m ≤ 10 * (2:ℝ)^j ∧ 9 * (2:ℝ)^j ≤ 10 * Real.sqrt m := by
  obtain ⟨hf, hl, hL⟩ := contract_trim G Y bag hG cross rob
  exact Rigidity713.close_power_of_dense hf hl ((by norm_num : (10:ℕ)^120 ≤ 10^250).trans hm)
    (dense_after_trim hm hL he)

/-- The off-peak window contradicts near density. No assumption on the host order is
needed once its contracted base order has been bounded. -/
theorem contract_dip (k : ℕ) (hm : 10^250 ≤ m)
    (he : (1-1e-121)*(m:ℝ)*Real.sqrt m ≤ 2*(Y.edgeFinset.card:ℝ))
    (hlo : 1.99 * ((2:ℝ)^k)^2 ≤ m) (hhi : (m:ℝ) ≤ 2.01 * ((2:ℝ)^k)^2) : False :=
  no_close_power_in_dip k hlo hhi (contract_close_power G Y bag hG cross rob hm he)

/-- In particular a host of order `56·4^k` cannot have near-dense robust bags covering
at least 199/200 of its vertices. The embedding itself gives the upper bound on `m`. -/
theorem contract_dip56 [Fintype V] (k : ℕ) (hn : Fintype.card V = 56*4^k)
    (hq : 10^125 ≤ (2:ℕ)^k) (hcover : 199 * Fintype.card V ≤ 200 * (28*m))
    (he : (1-1e-121)*(m:ℝ)*Real.sqrt m ≤ 2*(Y.edgeFinset.card:ℝ)) : False := by
  have hn' : Fintype.card V = 56*((2:ℕ)^k)^2 := by
    rw [hn, show (4:ℕ) = 2^2 by decide, ← pow_mul, mul_comm 2 k, pow_mul]
  have hcap : m*28 ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding bag
  rw [hn'] at hcover hcap
  have h₁ : 199*((2:ℕ)^k)^2 ≤ 100*m := by omega
  have h₂ : m ≤ 2*((2:ℕ)^k)^2 := by omega
  have hm : (10:ℕ)^250 ≤ m := calc
    _ = ((10:ℕ)^125)^2 := by norm_num
    _ ≤ ((2:ℕ)^k)^2 := Nat.pow_le_pow_left hq _
    _ ≤ m := by omega
  have h₁' : 199*((2:ℝ)^k)^2 ≤ 100*(m:ℝ) := by exact_mod_cast h₁
  have h₂' : (m:ℝ) ≤ 2*((2:ℝ)^k)^2 := by exact_mod_cast h₂
  exact contract_dip G Y bag hG cross rob k hm he (by linarith only [h₁'])
    (by linarith only [h₂', sq_nonneg ((2:ℝ)^k)])

end Contraction
end Compiler713.Bare
