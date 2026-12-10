import Submission.Proof.MateGateCharts
import Submission.Proof.MateGateDegreeBase

/-! A conservative NUMERICAL total degree bound (no bound on heights).
This charges even a scalar multiplication in the three-quadratic algebra
at the full coefficient overhead. -/
namespace MateGate.Degree
noncomputable section
open Finset MvPolynomial SeedAmplify MateGate.Mask MateGate.Rad MateGate.Solve
open scoped Classical
attribute [local irreducible] cost

private theorem point8 (k : Fin 6) (b : Bool) : cost (point k b) ≤ 8 := by rw [point,base_cost]; simp
section Generic
variable {R : Type*} [CommRing R] (W : R → ℕ)
    (h2 : W 2 ≤ 7)
    (addW : ∀ {a b n}, W a ≤ n → W b ≤ n → W (a+b) ≤ n)
    (subW : ∀ {a b n}, W a ≤ n → W b ≤ n → W (a-b) ≤ n)
    (mulW : ∀ {a b n m}, W a ≤ n → W b ≤ m → W (a*b) ≤ n+m)
    (sqW : ∀ {a n}, W a ≤ n → W (a^2) ≤ 2*n)
    (sumW : ∀ (g : Fin 3 → R) {n : ℕ}, 7 ≤ n → (∀ i ∈ (univ : Finset (Fin 3)), W (g i) ≤ n) → W (∑ i,g i) ≤ n)
include addW subW mulW in
private theorem chord_generic (a b : V R) (half t : R) (ha : ∀ j, W (a j) ≤ 8) (hb : ∀ j, W (b j) ≤ 8)
    (hh : W half ≤ 7) (ht : W t ≤ 7) (j) : W (chord half a b t j) ≤ 22 := by
  cases j
  · exact mulW hh (subW ((addW (ha false) (hb false)).trans (by decide : 8≤15)) (mulW (subW (hb true) (ha true)) ht))
  · exact mulW hh (addW ((addW (ha true) (hb true)).trans (by decide : 8≤15)) (mulW (subW (hb false) (ha false)) ht))
include h2 subW mulW in
private theorem den_generic (c : Fin 3 → V R) (hc : ∀ i b, W (c i b) ≤ 22) : W (den c) ≤ 51 := by
  have e (i j b) := subW (hc i b) (hc j b)
  unfold den; exact mulW h2 (subW (mulW (e 1 0 false) (e 2 0 true)) (mulW (e 1 0 true) (e 2 0 false)))
include addW subW mulW sqW in
private theorem num_generic (c : Fin 3 → V R) (hc : ∀ i b, W (c i b) ≤ 22) (b) : W (num c b) ≤ 66 := by
  have n (i) : W (norm2 (c i)) ≤ 44 := addW (sqW (hc i false)) (sqW (hc i true))
  have d (i j) := subW (n i) (n j)
  have e (i j b) := subW (hc i b) (hc j b)
  cases b <;> dsimp only [num,vec,if_true,if_false,Bool.false_eq_true]
  · exact subW (mulW (d 1 0) (e 2 0 true)) (mulW (d 2 0) (e 1 0 true))
  · exact subW (mulW (e 1 0 false) (d 2 0)) (mulW (e 2 0 false) (d 1 0))

include h2 addW subW mulW sqW in
private theorem gap_generic (c : Fin 3 → V R) (hc : ∀ i b, W (c i b) ≤ 22) (x : V R) {m n : ℕ} (h : ∀ b, W (x b) ≤ m) (h1 : 66 ≤ n) (hh : 51+m ≤ n) :
    W (gap c x) ≤ 2*n := by
  have g (b : Bool) := sqW (subW ((num_generic W addW subW mulW sqW c hc b).trans h1) ((mulW (den_generic W h2 subW mulW c hc) (h b)).trans hh))
  unfold gap sqdist; exact addW (g false) (g true)
include h2 addW subW mulW sqW sumW in
private theorem defect_generic (c : Fin 3 → V R) (hc : ∀ i b, W (c i b) ≤ 22) : W (defect c) ≤ 292 := by
  unfold defect; apply sumW _ (by decide); intro i _
  exact sqW (subW (gap_generic W h2 addW subW mulW sqW c hc (c i) (hc i) (by decide : 66≤73) (by decide)) ((sqW (den_generic W h2 subW mulW c hc)).trans (by decide)))
end Generic
private theorem station22 (s : Sign) (i : Fin 3) (b : Bool) : cost (station s i b) ≤ 22 := by
  have h : cost half ≤ 7 := by rw [half,base_cost,totalDegree_C]
  have t : cost (Rad.flip (bit s i) (roots d i)) ≤ 7 := by rw [flip_cost,roots_cost]
  exact chord_generic cost (@add_cost) (@sub_cost) (@mul_cost) _ _ _ _ (point8 _) (point8 _) h t b
private theorem two7 : cost (2:Alg) ≤ 7 := by simpa only [Nat.cast_ofNat] using (nat_cost 2).le
private abbrev D51 := den_generic cost two7 (@sub_cost) (@mul_cost)
private abbrev N66 := num_generic cost (@add_cost) (@sub_cost) (@mul_cost) (@sq_cost)
private abbrev gapBound := gap_generic cost two7 (@add_cost) (@sub_cost) (@mul_cost) (@sq_cost)
private abbrev defectBound := defect_generic cost two7 (@add_cost) (@sub_cost) (@mul_cost) (@sq_cost) (fun g _ => sum_cost univ g)
private theorem avoid799 : cost (avoid point (station idSign)) ≤ 799 := by
  unfold avoid; apply (prod_cost univ _ (n := 132) (fun j _ => gapBound _ (station22 idSign) (point j) (point8 j) le_rfl (by decide))).trans; decide
private theorem mask3142 (A : Finset Sign) : cost (mask A) ≤ 3142 := by
  have sz : A.card ≤ 8 := A.card_le_univ
  unfold mask; apply (mul_cost avoid799 (prod_cost A _ (fun s _ => defectBound _ (station22 s)))).trans; omega

/-- Includes the zero-radicand and singular-determinant branches. -/
theorem raw_degree (A : Finset Sign) (b : Bool) : chartDegree A b ≤ 6401 := by
  unfold chartDegree raw; apply max_le
  · exact (trace_bound (moment A b)).trans (mul_cost (mul_cost (N66 _ (station22 idSign) b) (D51 _ (station22 idSign))) (sq_cost (mask3142 A)))
  · exact (trace_bound (mass A)).trans ((sq_cost (mul_cost (D51 _ (station22 idSign)) (mask3142 A))).trans (by decide))

private theorem sqChord_deg (i : Fin 3) : (sqChord i).totalDegree ≤ 2 := by
  have sub (a b : Input) : ((X a-X b : Poly)).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_add ..).trans (max_le ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (sub ..)))
    ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (sub ..))))
private theorem product_degree (s : Finset (Fin 3)) : (∏ j ∈ s,sqChord j).totalDegree ≤ s.card*2 :=
  (totalDegree_finsetProd ..).trans (by simpa using sum_le_sum (s := s) (fun i _ => sqChord_deg i))
private theorem common_deg : common.totalDegree ≤ 6 := product_degree univ
private theorem lifted_deg (j : Vars) : (lifted j).totalDegree ≤ 7 := by
  cases j with
  | inl j => exact (totalDegree_mul ..).trans (Nat.add_le_add common_deg (totalDegree_X _).le)
  | inr i =>
    have h4 : (4:Poly).totalDegree=0 := totalDegree_C (4:ℚ)
    have a : ((4:Poly)-sqChord i).totalDegree ≤ 2 := (totalDegree_sub ..).trans (max_le (by rw [h4]; decide) (sqChord_deg i))
    have b : (∏ j ∈ univ.erase i,sqChord j).totalDegree ≤ 4 := by simpa using product_degree (univ.erase i)
    exact (totalDegree_mul ..).trans ((Nat.add_le_add a b).trans (by decide))

theorem clear_degree (F : P) {n : ℕ} (h : F.totalDegree ≤ n) : (clear n F).totalDegree ≤ 7*n := by
  apply totalDegree_finsetSum_le; intro e he
  have hd := (le_totalDegree he).trans h; rw [Finsupp.sum_fintype _ _ (by simp)] at hd
  have prod : (∏ j,lifted j^e j).totalDegree ≤ (∑ j,e j)*7 := (totalDegree_finsetProd ..).trans (by
    rw [sum_mul]; exact sum_le_sum fun i _ => (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (lifted_deg i)))
  have term := (totalDegree_mul (C (F.coeff e) : Poly) _).trans (Nat.add_le_add (totalDegree_C _).le prod)
  exact (totalDegree_mul ..).trans ((Nat.add_le_add term ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ common_deg))).trans (by omega))

/-- Both literal Cartesian polynomials, not just the algebraic field degree. -/
theorem chart_bound {g : PChart} (hg : g ∈ charts) (b : Bool) : (g b).1.totalDegree ≤ 44807 ∧ (g b).2.totalDegree ≤ 44807 := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp hg
  have h := Nat.mul_le_mul_left 7 (raw_degree A b)
  exact ⟨(clear_degree _ (n := chartDegree A b) (le_max_left ..)).trans h,(clear_degree _ (n := chartDegree A b) (le_max_right ..)).trans h⟩
end
end MateGate.Degree
