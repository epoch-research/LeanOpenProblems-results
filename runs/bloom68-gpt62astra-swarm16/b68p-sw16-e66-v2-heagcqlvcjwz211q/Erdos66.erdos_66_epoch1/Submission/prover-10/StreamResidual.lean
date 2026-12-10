import Submission.StreamFarLD

/-! Uniform residual event for all actual targets of a stage. The near matching
and far-row estimates used here do not rely on grouping targets into profiles. -/
namespace Erdos66.Stream.Residual
open Finset Real SparseGraph SparseGraph.SelLaw ProductBernoulli
noncomputable section
variable (C : Configuration)
variable (U : Finset Key) (p : Key → ℝ) (hp : Legal p)

/-- A target at which one row count bound or the unweighted near trimming
bound fails. The graph `E` indexes *all* simple near supports. -/
def pointBad (n : ℕ) (far : Finset (ℕ × ℕ)) (E : Finset (Finset Key)) (q W : ℕ) :
    Set (Finset Key) :=
  (selLaw U p hp).NoTrim E id (4*q*q) ∪
    ⋃ ij ∈ far, {s | (4*q*q+q)*W < (C.selectedRow ij.1 ij.2 n s).card}

/-- The common exceptional set for all targets in this finite stage. -/
def bad (N : Finset ℕ) (far : ℕ → Finset (ℕ × ℕ)) (E : ℕ → Finset (Finset Key))
    (q W : ℕ) : Set (Finset Key) := ⋃ n ∈ N, pointBad C U p hp n (far n) (E n) q W

/-- Simple sum over the two endpoints of every near stage pair. Converts a
uniform per-row neighbor bound at the tenth power to the bound used for LD. -/
theorem near_cost {rows : Finset (ℕ × ℕ)} {E : Finset (Finset Key)} {n : ℕ}
    (hE : E ⊆ rows.biUnion (fun ij => C.supports ij.1 ij.2 n)) (he2 : ∀ e ∈ E, e.card = 2)
    (θ : ℕ → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hpl : ∀ ij ∈ rows, ∀ z ∈ C.rawPairs ij.1 ij.2 n, p (C.key ij.1 z.1) ≤ θ ij.1)
    (hpr : ∀ ij ∈ rows, ∀ z ∈ C.rawPairs ij.1 ij.2 n, p (C.key ij.2 z.2) ≤ θ ij.2)
    (X : ℝ) (hX : 1 ≤ X) (hrows : 2*(rows.card : ℝ) ≤ X^7)
    (hcl : ∀ ij ∈ rows, ∀ v, ((C.rawPairs ij.1 ij.2 n).filter (fun z => C.key ij.1 z.1 = v)).card * θ ij.2 ≤ (X^10)⁻¹)
    (hcr : ∀ ij ∈ rows, ∀ v, ((C.rawPairs ij.1 ij.2 n).filter (fun z => C.key ij.2 z.2 = v)).card * θ ij.1 ≤ (X^10)⁻¹)
    (v : Key) : (selLaw U p hp).neighbor E id v ≤ (X^3)⁻¹ := by
  have hpos : 0 < X := by linarith
  refine (C.near_neighbor_le rows E n hE he2 U p hp θ hθ hpl hpr v).trans ?_
  calc
    _ ≤ ∑ _ij ∈ rows, ((X^10)⁻¹ + (X^10)⁻¹) :=
      sum_le_sum (fun ij hij => add_le_add (hcl ij hij v) (hcr ij hij v))
    _ = (2*(rows.card:ℝ)) * (X^10)⁻¹ := by simp; ring
    _ ≤ (X^7) * (X^10)⁻¹ := mul_le_mul_of_nonneg_right hrows (by positivity)
    _ = (X^3)⁻¹ := by field_simp

/-- Tail probability of the uncompressed residual of one whole stage, valid
for any finite Bernoulli ground `U`, including ones much larger than `N`. -/
theorem stage_bound (N : Finset ℕ) (far : ℕ → Finset (ℕ × ℕ)) (E : ℕ → Finset (Finset Key))
    {X : ℝ} {L q W : ℕ} (hX : 1 ≤ X) (hq : 1 ≤ q)
    (he : ∀ n ∈ N, ∀ e ∈ E n, e.card ≤ 2)
    (hsz : ∀ n ∈ N, (((E n).biUnion id).card : ℝ) ≤ X^q)
    (hmean : ∀ n ∈ N, (∑ e ∈ E n, coeff p e) * 2 ≤ X)
    (hdeg : ∀ n ∈ N, ∀ v : Key, (selLaw U p hp).neighbor (E n) id v ≤ (X^3)⁻¹)
    (hL : ∀ n ∈ N, (far n).card ≤ L)
    (hfar : ∀ n ∈ N, ∀ ij ∈ far n,
      prob U p {s | (4*q*q+q)*W < (C.selectedRow ij.1 ij.2 n s).card} ≤ 3/(X^q)^2) :
    prob U p (bad C U p hp N far E q W) ≤ (N.card : ℝ) * (2+3*L) / (X^q)^2 := by
  classical
  let P := selLaw U p hp
  have hpoint n (hn : n ∈ N) : P.prob (pointBad C U p hp n (far n) (E n) q W) ≤
      (2+3*(L:ℝ))/(X^q)^2 := by
    have hnear := P.trim_small (E n) id ((E n).biUnion id) 2 q hX hq
      (fun e he => subset_biUnion_of_mem _ he) (he n hn)
      (Configuration.linear_of_card_two (E n) (he n hn)) (fun v => Or.inr (hdeg n hn v))
      (hsz n hn) (by exact hmean n hn)
    norm_num1 at hnear
    have hf : P.prob (⋃ ij ∈ far n, {s | (4*q*q+q)*W < (C.selectedRow ij.1 ij.2 n s).card}) ≤
        (L:ℝ) * (3/(X^q)^2) := calc
      _ ≤ _ := P.biUnion_le (far n) _
      _ ≤ ∑ _ij ∈ far n, (3/(X^q)^2) := sum_le_sum (hfar n hn)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL n hn) : ((far n).card:ℝ) ≤ L) (show 0 ≤ (3:ℝ)/(X^q)^2 by positivity)
    exact (P.union _ _).trans ((add_le_add hnear hf).trans_eq (by ring))
  exact (P.biUnion_le N _).trans ((sum_le_sum hpoint).trans_eq (by simp; ring))

/-- If the (weighted, fully activated) near count and all the actually
activated far counts cover the ordered representations, trimming supplies
the single matching used in `Certificate.Witness.selected_hi`. The factor
two allows for counting both orientations from just one stage ordering. -/
theorem pass {N : Finset ℕ} {far : ℕ → Finset (ℕ × ℕ)} {E : ℕ → Finset (Finset Key)}
    {q W n : ℕ} {s : Finset Key} (hn : n ∈ N)
    (hs : s ∉ bad C U p hp N far E q W)
    (extra : Finset Key → ℝ) (hwt : ∀ e ∈ E n, 1 + extra e ≤ W)
    {repr loop : ℝ}
    (huntrim : repr ≤ 2*(∑ e ∈ E n, (1+extra e)*hit e s) + loop +
      2*(∑ ij ∈ far n, ((C.selectedRow ij.1 ij.2 n s).card : ℝ))) :
    ∃ M ⊆ E n, (∀ e ∈ M, e ⊆ s) ∧ (M : Set (Finset Key)).PairwiseDisjoint id ∧
      repr ≤ 2*(∑ e ∈ M, (1+extra e)) +
        (loop + 2*(4*q*q:ℕ)*W + 2*((far n).card:ℝ)*((4*q*q+q)*W:ℕ)) := by
  classical
  let P := selLaw U p hp
  have hg : s ∉ pointBad C U p hp n (far n) (E n) q W := fun h =>
    hs (Set.mem_iUnion_of_mem n (Set.mem_iUnion_of_mem hn h))
  have hgood : s ∉ P.NoTrim (E n) id (4*q*q) := fun h => hg (Or.inl h)
  obtain ⟨M,hMc,hd,hdiff⟩ := not_not.mp hgood
  let A := P.chosen (E n) id s
  have hAE : A ⊆ E n := filter_subset _ _
  have hMA : M ⊆ A := hMc
  refine ⟨M,hMA.trans hAE,fun e he => (mem_filter.mp (show e ∈ (E n).filter _ from hMA he)).2,hd,?_⟩
  have hAm : ∑ e ∈ E n, (1+extra e)*hit e s = ∑ e ∈ A, (1+extra e) := by
    change _ = ∑ e ∈ (E n).filter (fun e => e ⊆ s), _
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    simp only [hit]; split_ifs <;> ring
  have hdiffw : ∑ e ∈ A \ M, (1+extra e) ≤ (4*q*q:ℕ)*(W:ℝ) := calc
    _ ≤ ∑ _e ∈ A \ M, (W:ℝ) := sum_le_sum (fun e he => hwt e (hAE (mem_sdiff.mp he).1))
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff : ((A \ M).card:ℝ) ≤ (4*q*q:ℕ)) (Nat.cast_nonneg W)
  have hparts := sum_sdiff hMA (f:=fun e => 1+extra e)
  have hF n' (hn' : n' ∈ far n) : (C.selectedRow n'.1 n'.2 n s).card ≤ (4*q*q+q)*W :=
    le_of_not_gt (fun h => hg (Or.inr (Set.mem_iUnion_of_mem n' (Set.mem_iUnion_of_mem hn' h))))
  have hfar : ∑ ij ∈ far n, ((C.selectedRow ij.1 ij.2 n s).card:ℝ) ≤
      ((far n).card:ℝ)*((4*q*q+q)*W:ℕ) := calc
    _ ≤ ∑ _ij ∈ far n, (((4*q*q+q)*W:ℕ):ℝ) := sum_le_sum (fun ij hij => Nat.cast_le.mpr (hF ij hij))
    _ = _ := by simp
  rw [hAm] at huntrim
  linarith

end
end Erdos66.Stream.Residual
