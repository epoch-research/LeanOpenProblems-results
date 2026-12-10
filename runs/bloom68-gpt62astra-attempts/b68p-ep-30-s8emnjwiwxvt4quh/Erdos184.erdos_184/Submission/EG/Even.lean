import Submission.EG.Coverage
import Submission.EG.Local
import Submission.EG.Loose
import Submission.EG.Orient
import Submission.EG.Rounding
import Submission.EG.Spacing
import Submission.EG.Splice
import Submission.EG.Stock
import Submission.EG.TrackCycle

/-!
# Linear cycle partitions of even graphs

Choose an ordered dyadic grid with small total vertex budgets. The local cut
routes fit within those budgets at *every* ancestor. The separate prefix
bounds on the endpoint stocks allow the cuts to be spliced using a maximum,
not a sum, of the loads along each branch. The resulting simple tracks each
have four increasing subsequences. The switch-score argument then converts
them into a partition into simple cycles.
-/

namespace EG184
open SimpleGraph Finset
open scoped Classical
universe u

private theorem assemble_routing {V : Type u} [Fintype V] (G : SimpleGraph V)
    (K : ℕ) (x : V → ℕ) (hx : Function.Injective x) (hb : ∀ v, x v < 2^K)
    (hev : ∀ v, Even (G.degree v)) :
    ∃ R : Routing G K x, ∀ l < K, ∀ a v,
      ((bStart (R.C l a) v + bEnd (R.C l a) v : ℕ) : ℝ) ≤ 38 + 10 * bill G x l v := by
  classical
  have rnd : ∀ (I A : Type u) [Fintype I] [Fintype A], RoundProp I A V := fun _ _ _ _ => rounding
  choose skip hgood hrec using fun l => exists_loose G x hx l rnd
  obtain ⟨d, hrev, hpairs, hpre, htot⟩ := exists_cut_orientation G K x hx hb hev skip
    (fun l _ => hgood l)
  choose cuts hvld hasset hcost using fun (l : ℕ) (hl : l < K) (a : ℕ) =>
    exists_local_cut G x hx d hrev l a (skip l) (hpairs l hl) (hrec l) rnd
  let C (l a : ℕ) : CutOutput V := if hl : l < K then cuts l hl a else ⟨0,0⟩
  have Vld (l : ℕ) (hl : l < K) (a : ℕ) : (C l a).Valid x l a := by
    simpa only [C, dif_pos hl] using hvld l hl a
  have assets (l : ℕ) (hl : l < K) (a : ℕ) : asset (C l a) = (cutArcs G x d l a).val := by
    simpa only [C, dif_pos hl] using hasset l hl a
  let Cv (l : ℕ) (v : V) := C l (cell x (l+1) v)
  have stock (l : ℕ) (hl : l < K) (v : V) := cut_stock G x d hrev l v (Cv l v)
    (Vld l hl _) (assets l hl _)
  have ends (v : V) (j : ℕ) (hj : j ≤ K) :
      (∑ l ∈ range j, ((endN (Cv l v).runs v : ℤ) - bStart (Cv l v) v)) =
        -(∑ l ∈ range j, if leftAt x l v then divAt G x d l v else 0) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun l hl => (stock l ((mem_range.mp hl).trans_le hj) v).1
  have starts (v : V) (j : ℕ) (hj : j ≤ K) :
      (∑ l ∈ range j, ((startN (Cv l v).runs v : ℤ) - bEnd (Cv l v) v)) =
        ∑ l ∈ range j, if leftAt x l v then 0 else divAt G x d l v :=
    sum_congr rfl fun l hl => (stock l ((mem_range.mp hl).trans_le hj) v).2
  let R : Routing G K x := {
    C := C
    valid := Vld
    coverage := cut_coverage G K x hx hb d hrev C assets
    endStock := fun v j hj => by
      rw [ends v j hj, abs_neg]
      exact (hpre v j hj).1
    startStock := fun v j hj => by
      rw [starts v j hj]
      exact (hpre v j hj).2
    balanced := fun v => by
      rw [ends v K le_rfl, starts v K le_rfl, neg_eq_iff_add_eq_zero, ← sum_add_distrib, ← htot v]
      apply sum_congr rfl
      intro l _
      split <;> simp_all }
  refine ⟨R, fun l hl a v => ?_⟩
  simpa only [R, C, dif_pos hl] using hcost l hl a v

/-- Uniform linear bound in the even-degree case. -/
theorem even_bound : ∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    (∀ v, Even (G.degree v)) → ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧ IsDecomposition G D ∧
        D.card ≤ c * Fintype.card V := by
  classical
  obtain ⟨B, hB⟩ := spacing_bound.{u}
  refine ⟨31 * (40 + 10 * B), ?_⟩
  intro V _ G hev
  obtain ⟨K,x,A,hx,hb,hpos,hlocal,hbudget⟩ := hB G
  obtain ⟨R,hR⟩ := assemble_routing G K x hx hb hev
  let f (v : V) : ℕ := ⌊38 + 10 * A v⌋₊
  have hf (l : ℕ) (hl : l < K) (v : V) :
      bStart (R.C l (cell x (l+1) v)) v + bEnd (R.C l (cell x (l+1) v)) v ≤ f v :=
    Nat.le_floor ((hR l hl _ v).trans (by linarith [hlocal l hl v]))
  obtain ⟨F, hnice, hpart, hbal, hcard⟩ := splice G K x hx hb R f hf
  obtain ⟨D, hcycle, hdec, hnum⟩ := track_cycle_bound G x F hnice hpart hbal
  have hsum : ((∑ v, (f v + 2) : ℕ) : ℝ) ≤ (40 + 10 * (B : ℝ)) * Fintype.card V := by
    push_cast
    calc
      _ ≤ ∑ v, (40 + 10 * A v) := by
        apply sum_le_sum
        intro v _
        have hf' : (f v : ℝ) ≤ 38 + 10 * A v := Nat.floor_le (by linarith [hpos v])
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        nlinarith [hbudget]
  have hs : ∑ v, (f v + 2) ≤ (40 + 10 * B) * Fintype.card V := by exact_mod_cast hsum
  refine ⟨D,hcycle,hdec,hnum.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hcard.trans hs)

end EG184
