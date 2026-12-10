import Submission.Core
import Submission.ThinRound

/-!
# Fixed-power graph thinning

`thinning` bounds the partition cost of the *deleted* edges, and the number
of *remaining* edges. Its constant is chosen before the graph. There is no
minimal-counterexample assumption. The circumference division used in the proof
is `EG.bag_division` from `Submission.Division`.

At integer scale `b`, cheap cuts are deferred. In each expanding piece a small
multiple transversal hits the predecessor neighborhoods of robust breadth-first
searches. It serves as a router. A row is a maximal chain of vertex-disjoint
long body paths joined through the router, then closed to one simple cycle.
The off-row graph is sparse by maximality and division. After four times the
piece order in rows, double counting bounds the entire residual. This gives
`Thin.thinScale`, with cost `4n` and residual `3 n b^99` when `n ≤ b^100`.

To bootstrap, remove cycles longer than `b^100`, divide the remainder and use
the base saving in every bag at scale `2b`. This multiplies the density exponent
by `99/100` in each of a fixed number of rounds.
-/
namespace EG
namespace Thin

private noncomputable def densityConst : ℝ := 6*(4004:ℝ)^99

private lemma one_le_const : 1 ≤ densityConst := by norm_num [densityConst]

private lemma iterate (j : ℕ) (S : VS) (E : ES) (hv : Valid S E) :
    ∃ J ⊆ E, (cost (E \ J) : ℝ) ≤ j*(densityConst+8)*S.card ∧
      (J.card : ℝ) ≤ densityConst*S.card*(S.card : ℝ)^((99/100 : ℝ)^j) := by
  by_cases hzero : S.card = 0
  · have hh := card_edges hv; rw [hzero] at hh
    have he : E = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨∅, by simp, by simp [he,hzero], by simp [hzero]⟩
  let n : ℝ := S.card
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast (by omega : 1 ≤ S.card)
  have hn₀ : 0 ≤ n := by linarith
  change ∃ J ⊆ E, (cost (E \ J) : ℝ) ≤ j*(densityConst+8)*n ∧ (J.card : ℝ) ≤ densityConst*n*n^((99/100 : ℝ)^j)
  induction j with
  | zero =>
    have hm : (E.card : ℝ) ≤ n*n := by dsimp [n]; exact_mod_cast card_edges hv
    refine ⟨E, Finset.Subset.rfl, by simp, ?_⟩
    simp only [pow_zero, Real.rpow_one]
    exact hm.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right one_le_const hn₀) hn₀)
  | succ j ih =>
    obtain ⟨F, hf, hFcost, hFsize⟩ := ih
    let q := (99/100 : ℝ)^j
    let v := n^(q/100)
    let b := 2000 + ⌈v⌉₊
    have hv₁ : 1 ≤ v := Real.one_le_rpow hn (by dsimp [q]; positivity)
    have hlow : v ≤ (b : ℝ) := by dsimp [b]; push_cast; linarith [Nat.le_ceil v]
    have hupp : (b : ℝ) ≤ 2002*v := by dsimp [b]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ v)]
    have h₁ : v^100 = n^q := by dsimp [v]; rw [← Real.rpow_mul_natCast hn₀]; congr 1; push_cast; ring
    have h₂ : v^99 = n^(q*(99/100)) := by dsimp [v]; rw [← Real.rpow_mul_natCast hn₀]; congr 1; push_cast; ring
    obtain ⟨J, hj, d, hpaid, hc, hres⟩ := round (b := b) (by dsimp [b]; omega) (validSub hv hf)
    have hpaid' : (d : ℝ)*(b:ℝ)^100 ≤ F.card := by exact_mod_cast hpaid
    have hd : (d:ℝ) ≤ densityConst*n := by
      apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (by linarith : 0 < n) q)).mp
      calc (d:ℝ)*n^q = d*v^100 := by rw [h₁]
           _ ≤ d*(b:ℝ)^100 := by gcongr
           _ ≤ F.card := hpaid'
           _ ≤ _ := hFsize
    refine ⟨J,hj.trans hf,?_,?_⟩
    · have hp : (cost (E \ J) : ℝ) ≤ cost (E \ F) + (cost (F \ J):ℝ) := by exact_mod_cast cost_chain hf hj
      have h₃ : (cost (F \ J):ℝ) ≤ d+8*n := by dsimp [n]; exact_mod_cast hc
      rw [Nat.cast_succ]; nlinarith only [hp,h₃,hd,hFcost]
    · have hr : (J.card:ℝ) ≤ 6*n*(2*(b:ℝ))^99 := by dsimp only [n]; exact_mod_cast hres
      have h₃ : 2*(b:ℝ) ≤ 4004*v := by linarith
      rw [pow_succ (99/100 : ℝ)]
      calc (J.card:ℝ) ≤ 6*n*(2*(b:ℝ))^99 := hr
           _ ≤ 6*n*(4004*v)^99 := by gcongr
           _ = densityConst*n*n^(q*(99/100)) := by rw [mul_pow, h₂]; unfold densityConst; ring

end Thin

/-- Positive-constant form of fixed-power thinning. -/
theorem thinning_pos (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : VS) (E : ES), Valid S E → ∃ J ⊆ E,
      (cost (E \ J) : ℝ) ≤ A*S.card ∧ (J.card : ℝ) ≤ A*(S.card : ℝ)^(1+δ) := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (99/100 : ℝ) < 1)
  let A := (j:ℝ)*(Thin.densityConst+8)+Thin.densityConst
  have hD := Thin.one_le_const
  have hbill : 0 ≤ (j:ℝ)*(Thin.densityConst+8) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have ha : Thin.densityConst ≤ A := by dsimp [A]; linarith
  refine ⟨A, by linarith, ?_⟩
  intro S E hv
  obtain ⟨J,hJ,hc,hr⟩ := Thin.iterate j S E hv
  refine ⟨J,hJ,hc.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (Nat.cast_nonneg _)), ?_⟩
  by_cases hz : S.card = 0
  · simpa [hz, Real.zero_rpow (by linarith : 1+δ ≠ 0)] using hr
  have hn : (1:ℝ) ≤ S.card := by exact_mod_cast (by omega : 1 ≤ S.card)
  have hn' : (0:ℝ) < S.card := by linarith
  rw [Real.rpow_add hn', Real.rpow_one, ← mul_assoc]
  exact hr.trans (mul_le_mul (mul_le_mul_of_nonneg_right ha hn'.le)
    (Real.rpow_le_rpow_of_exponent_le hn hj.le) (Real.rpow_nonneg hn'.le _) (by positivity))

/-- For each fixed `δ > 0`, uniformly over all finite valid simple graphs,
delete a subgraph of linear partition cost to leave `O(n^(1+δ))` edges. -/
theorem thinning (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ (S : VS) (E : ES), Valid S E → ∃ J ⊆ E,
      (cost (E \ J) : ℝ) ≤ A*S.card ∧ (J.card : ℝ) ≤ A*(S.card : ℝ)^(1+δ) := by
  obtain ⟨A, _, hA⟩ := thinning_pos δ hδ
  exact ⟨A, hA⟩

end EG
