import Submission.TailForest
import Submission.ActivePaths

/-! The double-hop reduction for a target link of length at least twice the active red length. -/
namespace Erdos571.SP
open Filter Finset SimpleGraph Fintype
variable {S : HostSeq} {j k : ℕ}

lemma hostSeq_bipartite (S : HostSeq) (m : ℕ) : (S.G m).IsBipartite := by
  let c := S.color m
  refine isBipartite_iff_exists_isBipartiteWith.mpr ⟨{x | c x = true}, {x | c x = false},
    Set.disjoint_left.mpr (fun x h g => Bool.noConfusion (h.symm.trans g)),?_⟩
  intro x y h
  have hc : c x ≠ c y := S.proper _ _ _ h
  cases hx : c x <;> cases hy : c y <;> simp_all

open scoped Classical in
/-- On a clean abundant-path diagonal, a fixed finite forest of labelled anchor vertices with
any `k≥2j` links fitting its coloring embeds by disjoint labelled paths. No uniformity
across `j` is necessary, and the orientation may depend on the edge being linked. -/
theorem CleanSubseq.wide_links {W E : Type*} [Finite W] [Finite E] (P : CleanSubseq S j)
    (hb : S.Bounded) (hn : ∀ s, 0 < S.n s) (hD : Tendsto S.D atTop atTop)
    (hj : 2 ≤ j) (hjk : 2*j ≤ k)
    (F : SimpleGraph W) (hF : F.IsAcyclic) (src dst : E → W) (hne : ∀ e, src e ≠ dst e)
    (col : W → Bool) (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v)
    (hs : ∀ e, col (src e) = (if Even (k-2*j) then true else false)) (hd : ∀ e, col (dst e) = true) :
    ∀ᶠ m in atTop, ∃ g : W ↪ Fin (S.n (P.σ m)),
      (∀ ⦃u v⦄, F.Adj u v → (S.G (P.σ m)).Adj (g u) (g v)) ∧
      Nonempty (LinkSystem (S.G (P.σ m)) g src dst k) := by
  classical
  let := Fintype.ofFinite E
  let r := k-2*j
  let l := Nat.card E + 1
  let t : Fin (j+1) := ⟨1,by omega⟩
  have ht : t.val = 1 := rfl
  let C := (2*(P.C*(M P.A 1 * M P.A (j-1))))^l
  have hCn : 0 < C := Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos P.C_pos (Nat.mul_pos (one_le_M ..) (one_le_M ..))))
  have hCr : 0 < (C : ℝ) := by positivity
  let b := Nat.card W + Nat.card E*r + l
  have hel := P.eventually_kernel hb hn hD t (by rw [ht]; decide) (by rw [ht]; omega) (Nat.succ_pos (Nat.card E))
  have high : ∀ᶠ m in atTop, 0 < S.D (P.σ m) := (hD.comp P.strict.tendsto_atTop).eventually (eventually_gt_atTop 0)
  filter_upwards [hel, high, eventually_gt_atTop (2*b*C), eventually_ge_atTop (Nat.card W + Nat.card E * (r+2*j+4))] with m h hdpos hmass ha
  obtain ⟨v,X,Y,_hx,hX, hY,hy,hrich⟩ := h
  simp only [ht] at hY hy
  have hX' : X.card = l := hX
  obtain ⟨xx,hxx⟩ := card_pos.mp (by rw [hX']; dsimp [l]; omega)
  have hcard : Fintype.card E ≤ Fintype.card X := by simp [hX',l,Nat.card_eq_fintype_card]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let D := S.D (P.σ m)
  have hΔ := bounded_iff_maxDegree.mp hb (P.σ m)
  have hyd : Y.card ≤ D^(j-1) := (card_le_card hY).trans (card_pathEnds_le_of_maxDegree hΔ _ _)
  have hprop : 1/(C : ℝ) * ((D^(j-1) : ℕ):ℝ) ≤ Y.card := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hCr, mul_comm]
    exact_mod_cast hy
  have hmass' : (2:ℝ) * (Nat.card W + Nat.card E*r + X.card) < m * (1/(C:ℝ)) := by
    rw [← mul_div_assoc, mul_one, lt_div_iff₀ hCr, hX']
    exact_mod_cast hmass
  obtain ⟨T⟩ := exists_tailForest_embedding_of_rich_of_proportion (r:=r) (hostSeq_bipartite S _) X hj hΔ
    (hrich xx hxx) (Nat.pow_pos hdpos (n:=j-1)) hyd le_rfl hprop hmass' F hF src col hc
  have hlen : r+j+j = k := by dsimp [r]; omega
  have hsys : Nonempty (LinkSystem (S.G (P.σ m)) T.base src dst (r+j+j)) := by
    obtain ⟨L,_,_⟩ := T.complete_doubleRich dst (f.trans (Function.Embedding.subtype (·∈X)))
      (fun e => (f e).2) hne hs hd ha hrich
    exact ⟨L⟩
  exact ⟨T.base,fun {_ _} ha => T.base_adj ha,hlen ▸ hsys⟩

end Erdos571.SP
