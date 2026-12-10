import Submission.Proof.Work.PositiveScreenFold11

/-! # Folding the two-sided screen in the original graph

The caller supplies one bounded geometric regular-window/receipt dispatch, not
an incidence induction hypothesis.  The two native walls can recur at any
strictly lower rank; external exits (notably an independently resectioned
safe scene) are not required to preserve the native chart or decrease rank.
All lists consist of original parent pairs.
-/
noncomputable section
namespace Erdos1083.PositiveScreenFold11
open Finset PolarForest32 PolarClaims5 FoldedForest Safe26
open scoped BigOperators Classical

variable {a b : ℕ} {F : Family a b} {i : F.ι} {ε η : ℝ}

theorem prior_paid {M : ℕ → Mask F} {H : Mask F} {r : ℕ} (external : Affordable F ε H)
    (lower : ∀ t < r, Affordable F ε (M t)) : Affordable F ε (Prior M H r) := by
  apply Affordable.anyOf
  intro k
  cases k with
  | none => exact external
  | some t => exact lower _ t.isLt

/-- The single f886 screen cut. Early/empty and packet branches use IDENTICAL
limits, also when no shore is cut in the former. -/
theorem captures {M : ℕ → Mask F} {H : Mask F} (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < ε)
    (geo : Geometry M H ε) (r : ℕ) : Captures F ε (M r) (Prior M H r) := by
  intro d τ hτ
  obtain ⟨K,chooseQ⟩ := geo r d
  obtain ⟨N,menu⟩ := uniform_menu F K.H K.J K.DX K.DY (by omega) (by omega) hp (mul_pos K.pos hτ)
  obtain ⟨q,dispatch⟩ := chooseQ N
  let z := limits N q.fmt q.slots K.ρ q.cost K.pos q.nonneg
  refine ⟨{z with Rmin := max N q.rmin},fun i hR E eligible hM => ?_⟩
  rcases dispatch i hR E eligible hM with h | h
  · obtain ⟨c⟩ := h
    refine ⟨{ ns := 0, strict := Fin.elim0, ns_le := Nat.zero_le _, nw := c.count,
              lower := c.chunk, nw_le := c.bound, eligible := c.sub, routed := c.route,
              cover := ?_, packing := ?_ }⟩
    · change 3/4*K.ρ*E.card ≤ q.cost * price a b (F.R i) ε + _ + ∑ k, ((c.chunk k).card : ℝ)
      calc _ ≤ (1:ℝ) * E.card := mul_le_mul_of_nonneg_right
              (by linarith only [K.le_one] : 3/4*K.ρ ≤ 1) (Nat.cast_nonneg _)
           _ = E.card := one_mul _
           _ ≤ _ := by simpa using c.cover
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      change 0 ≤ (3/4*K.ρ)*τ*price a b (F.R i) ε
      have ht := K.pos; exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · obtain ⟨c⟩ := h
    let v := captureReady K.pos q.nonneg q.full_nonneg q.pay menu c.shape ha hb c.hx c.hy c.xpos c.ypos
      ((le_max_left ..).trans hR) c.S c.eligible c.kept c.p c.y c.lowx c.lowy c.highx c.highy c.wallx c.wally
    exact ⟨{v with}⟩

/-- Fold the wall ranks, leaving no same-scale coefficient in a cell. -/
theorem ranked_affordable {M : ℕ → Mask F} {H : Mask F} (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < ε)
    (geo : Geometry M H ε) (external : Affordable F ε H) (bill : DirtyBill F ε) (r : ℕ) : Affordable F ε (M r) := by
  induction r using Nat.strong_induction_on with
  | h r ih => exact assemble (captures ha hb hp geo r) (prior_paid external ih) bill

theorem full_affordable {M : ℕ → Mask F} {H : Mask F} (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < ε)
    (geo : Geometry M H ε) (external : Affordable F ε H) (bill : DirtyBill F ε) (root : Initial M ε) :
    Affordable F ε (full F) := by
  obtain ⟨r,d,n,R,A,hA,root⟩ := root
  have paid := @ranked_affordable a b F ε M H ha hb hp geo external bill
  let target := anyOf (F := F) (fun z : Fin (r+1) => M z.val)
  have hpT : Affordable F ε target := Affordable.anyOf fun t => paid t.val
  apply assemble (L := target) _ hpT bill
  intro _ η hη
  let l : Limits := ⟨0,0,n,d,R,1,by norm_num,A,hA⟩
  refine ⟨l,?_⟩
  rintro i hR E _ (rfl : E = F.flags i)
  obtain ⟨x⟩ := root i hR
  refine ⟨{ns := 0, strict := Fin.elim0, ns_le := le_rfl, nw := x.count, lower := x.chunk, nw_le := x.bound,
           eligible := x.sub, routed := x.route, cover := ?_, packing := ?_}⟩
  · change 1 * _ ≤ A * _ + _ + _; simpa using x.cover
  · change _ ≤ 1 * η * price a b (F.R i) ε
    simpa [price] using mul_nonneg hη.le (Real.rpow_nonneg (Nat.cast_nonneg (F.R i)) (((a+b-1:ℕ):ℝ)+ε))

/-- Whole-claim consumer at the literal ordinary split family's budgets. -/
theorem split_of_geometry {Cn : CanonicalSystem} {d e f L : ℕ}
    {M : ℕ → Mask (splitFamily Cn d e f L)} {H : Mask (splitFamily Cn d e f L)}
    (ha : 2 ≤ d-e) (hb : 2 ≤ d-f) (hp : 0 < ε) (geo : Geometry M H ε)
    (external : Affordable _ ε H) (bill : DirtyBill (splitFamily Cn d e f L) ε) (root : Initial M ε) : SplitClaim Cn d e f L ε := by
  obtain ⟨K,hK,c⟩ := claim_of_affordable (full_affordable ha hb hp geo external bill root)
  refine ⟨K,hK,?_⟩
  intro V add mod fd Q hdim hpos hneg R hR X Y hX hY
  let A : Ambient := { V := V, Q := Q }
  exact c (⟨A,hdim,hpos,hneg,R,hR,X,Y,hX,hY⟩ : SplitInput Cn d e f L)

end Erdos1083.PositiveScreenFold11
