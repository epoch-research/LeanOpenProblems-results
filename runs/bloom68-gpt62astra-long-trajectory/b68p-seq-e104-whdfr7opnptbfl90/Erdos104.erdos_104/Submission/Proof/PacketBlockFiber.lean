import Submission.Proof.PacketBlockWarren

/-! # Pay for the base dimension, not the ambient dimension
A polynomial barrier with a strict boundary gap on each witness region
lets us prescribe all its fiber partials independently on a small grid.
Thus each cut word has `t^f` distinct extensions, at cost `O_f(t deg H)`
in total cutting degree. The gradient need not have a simple zero.
-/
namespace PacketBlock
noncomputable section
open MvPolynomial Finset Set
open scoped Classical
variable {b f J I : Type*} [Fintype b] [Fintype f] [Fintype J] [Fintype I]

abbrev join (x : Pt b) (u : Pt f) : Pt (b ⊕ f) := Sum.elim x u

omit [Fintype b] [Fintype f] in
theorem continuous_join (x : Pt b) : Continuous (join (f := f) x) :=
  continuous_pi fun j => by cases j with | inl k => exact continuous_const | inr k => exact continuous_apply k

omit [Fintype b] [Fintype f] in
theorem slice_partial_zero (p : Pol (b ⊕ f)) (x : Pt b) (u : Pt f)
    (h : IsLocalMax (fun y => eval (join x y) p) u) (i : f) : eval (join x u) (pderiv (.inr i) p) = 0 := by
  let line (t : ℝ) := Function.update u i t
  have h₁ : line (u i) = u := Function.update_eq_self i u
  have h₂ : IsLocalMax (fun y => eval (join x y) p) (line (u i)) := h₁.symm ▸ h
  have h₃ := h₂.comp_continuous (show ContinuousAt line (u i) from (continuous_const.update i continuous_id).continuousAt)
  have eqn (t : ℝ) : join x (line t) = Function.update (join x u) (.inr i) t := by
    funext k; cases k with
    | inl j => simp [join,Function.update_of_ne]
    | inr j => by_cases hh : j = i <;> simp [join,line,hh,Function.update_of_ne]
  have hh : IsLocalMax (fun t => eval (Function.update (join x u) (.inr i) t) p) (u i) := by
    simpa only [Function.comp_def,eqn] using h₃
  exact (partial_deriv p (join x u) (.inr i)).deriv.symm.trans hh.deriv_eq_zero

/-- Explicit format factor; `d` is the base and `k` the lifted fiber dimension. -/
def boostFactor (d k E : ℕ) := (3 + 2*k*E + 4*(d+k))^(d+k)

/-- A finite set of sampled *distinct cut words*. Each `U a` preserves its
word, with a barrier on the compact enclosure `K a`. This is an internal lemma:
`PacketBlockLocus` constructs these enclosures from actual polynomial tests. -/
theorem barrier_count (q : J → Pol (b ⊕ f)) (x : I → Pt b) (u : I → Pt f)
    (hinj : Function.Injective (fun a => word q (join (x a) (u a))))
    (H : Pol (b ⊕ f)) {E : ℕ} (degH : H.totalDegree ≤ E)
    (K U : I → Set (Pt f)) (hK : ∀ a, IsCompact (K a)) (hU : ∀ a, IsOpen (U a))
    (hsub : ∀ a, U a ⊆ K a) (hz : ∀ a, u a ∈ K a)
    (hgap : ∀ a y, y ∈ K a \ U a → eval (join (x a) y) H < eval (join (x a) (u a)) H)
    (hword : ∀ a y, y ∈ U a → word q (join (x a) y) = word q (join (x a) (u a)))
    (hn : ∀ a y, y ∈ U a → ∀ j, eval (join (x a) y) (q j) ≠ 0) :
    Fintype.card I ≤ boostFactor (Fintype.card b) (Fintype.card f) E * (cost q + 1)^Fintype.card b := by
  let t := cost q + 1
  let grid := f → Fin t
  let L (g : grid) : Pol (b ⊕ f) := ∑ k, C ((g k).val : ℝ) * X (.inr k)
  let Z := I × grid
  have per (s : Z) := small_perturbation (hK s.1) (hU s.1) (hsub s.1) (hz s.1)
    (H.continuous_eval.comp (continuous_join (x s.1))) ((L s.2).continuous_eval.neg.comp (continuous_join (x s.1))) (hgap s.1)
  choose δ hd hδ using per
  obtain ⟨ε,he,hε⟩ := common_small δ hd
  choose y hy hm using fun s => hδ s ε he (hε s)
  let z (s : Z) := join (x s.1) (y s)
  have grad (s : Z) (k : f) : eval (z s) (pderiv (.inr k) H) = ε * (s.2 k).val := by
    have hh : IsLocalMax (fun y => eval (join (x s.1) y) (H - C ε * L s.2)) (y s) := by
      simpa [Function.comp_def,sub_eq_add_neg] using hm s
    have hdL : pderiv (.inr k) (L s.2) = C ((s.2 k).val : ℝ) := by
      simp only [L,map_sum,pderiv_C_mul]; rw [sum_eq_single k]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    have h := slice_partial_zero _ _ _ hh k
    simpa only [map_sub,pderiv_C_mul,hdL,map_mul,eval_C,sub_eq_zero] using h
  let A (p : f × Fin t) : Pol (b ⊕ f) := pderiv (.inr p.1) H - C (ε*((p.2.val:ℝ)+1/2))
  let G : J ⊕ (f × Fin t) → Pol (b ⊕ f) := Sum.elim q A
  have ha (s : Z) (k : f) (j : Fin t) : eval (z s) (A (k,j)) = ε*((s.2 k).val - (j.val:ℝ) - 1/2) := by
    simp only [A,map_sub,eval_C,grad]; ring
  have htst (s : Z) (k : f) (j : Fin t) : 0 < eval (z s) (A (k,j)) ↔ j < s.2 k := by
    rw [ha,mul_pos_iff_of_pos_left he]; change _ ↔ j.val < (s.2 k).val
    constructor
    · intro h; exact_mod_cast (show (j.val:ℝ) < (s.2 k).val by linarith)
    · intro h; have h' : (j.val:ℝ)+1 ≤ (s.2 k).val := by exact_mod_cast h
      linarith
  have hnon (s : Z) (j : J ⊕ (f × Fin t)) : eval (z s) (G j) ≠ 0 := by
    cases j with
    | inl j => exact hn _ _ (hy s) _
    | inr p =>
      rcases p with ⟨k,j⟩; rw [show G (.inr (k,j)) = A (k,j) from rfl,ha]
      apply mul_ne_zero he.ne'; by_cases h : j.val < (s.2 k).val
      · have h' : (j.val:ℝ)+1 ≤ (s.2 k).val := by exact_mod_cast h
        linarith
      · have h' : ((s.2 k).val:ℝ) ≤ j.val := by exact_mod_cast Nat.le_of_not_gt h
        linarith
  have hi : Function.Injective (fun s : Z => word G (z s)) := by
    intro a c h
    apply Prod.ext
    · apply hinj; dsimp only; rw [← hword _ _ (hy a),← hword _ _ (hy c)]
      exact funext fun j => congrFun h (.inl j)
    · funext k; apply le_antisymm <;> apply le_of_not_gt
      · intro hc; have h₁ := congrFun h (.inr (k,c.2 k))
        change decide (0 < eval (z a) (A _)) = decide (0 < eval (z c) (A _)) at h₁
        simp [htst,hc] at h₁
      · intro hc; have h₁ := congrFun h (.inr (k,a.2 k))
        change decide (0 < eval (z a) (A _)) = decide (0 < eval (z c) (A _)) at h₁
        simp [htst,hc] at h₁
  have hcost : cost G ≤ cost q + Fintype.card f * t * E := by
    simp only [cost,Fintype.sum_sum_type,G,Sum.elim_inl,Sum.elim_inr,Nat.add_le_add_iff_left]
    calc _ ≤ ∑ _ : f × Fin t, E := sum_le_sum fun p _ =>
            (totalDegree_sub ..).trans (max_le ((partial_degree _ H).trans degH) (by simp only [totalDegree_C]; omega))
         _ = _ := by simp
  let d := Fintype.card b
  let k := Fintype.card f
  let C₀ := 3 + 2*k*E + 4*(d+k)
  have hbase : 2*(cost G+2*Fintype.card (b ⊕ f))+1 ≤ C₀*t := by
    rw [Fintype.card_sum]; change _ ≤ (3+2*k*E+4*(d+k))*t
    change cost G ≤ cost q + k*t*E at hcost
    change 2*(cost G+2*(d+k))+1 ≤ _
    dsimp [t] at *; nlinarith only [hcost,Nat.zero_le (4*(d+k)*cost q),Nat.zero_le (cost q)]
  have h := (strict_count G z hnon hi).trans (Nat.pow_le_pow_left hbase _)
  change Fintype.card (I × (f → Fin t)) ≤ _ at h
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_sum,mul_pow,pow_add t] at h
  exact Nat.le_of_mul_le_mul_right (by simpa only [boostFactor,C₀,d,k,t,mul_assoc] using h) (Nat.pow_pos (Nat.succ_pos _))

end
end PacketBlock
