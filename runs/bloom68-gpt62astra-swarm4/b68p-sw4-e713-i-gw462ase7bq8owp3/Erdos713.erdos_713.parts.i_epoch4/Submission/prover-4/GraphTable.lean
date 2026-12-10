import Submission.ChartMoments

/-! # Pencils and the size of a dense square-free host

At the sharp square-free density, almost all vertices have the right degree and share
neighbors with almost all vertices.  Three such vertices in a single pencil yield
a partial Latin square of density close to one.
-/

open Finset SimpleGraph
namespace E713.Scale

/-- A bad vertex pays for its incident edges by degree variance or missing joins. -/
private theorem charge_vertex {h k d b : ℝ} (hh : 0 < h) (hk : 0 < k) (hk1 : k ≤ 1)
    (hb : 0 ≤ b) (hbad : ¬ (d ≤ (1+k)*h ∧ b ≤ k*h^2)) :
    k^2*h*d ≤ 2 * (b + (d-h)^2) := by
  by_cases hd : d ≤ (1+k)*h
  · have bb : k*h^2 < b := lt_of_not_ge fun h' => hbad ⟨hd,h'⟩
    calc
      k^2*h*d ≤ k^2*h*((1+k)*h) := by gcongr
      _ = (k^2*(1+k))*h^2 := by ring
      _ ≤ (2*k)*h^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg h)
        calc k^2*(1+k) ≤ k^2*2 := by gcongr; linarith
             _ ≤ 2*k := by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hk1)]
      _ ≤ _ := by nlinarith [sq_nonneg (d-h)]
  · have gap : k*h ≤ d-h := by linarith [lt_of_not_ge hd]
    have dx : 0 ≤ d-h := (mul_nonneg hk.le hh.le).trans gap
    have a₁ := mul_le_mul_of_nonneg_right gap (mul_nonneg hk.le hh.le)
    have a₂ := mul_le_mul_of_nonneg_right gap dx
    have a₃ := mul_le_mul_of_nonneg_right hk1 (mul_nonneg (mul_nonneg hk.le hh.le) dx)
    nlinarith only [a₁,a₂,a₃,hb]

private theorem total_defect {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hsq : SqFree G) {h δ : ℝ} (hh : 1 ≤ h) (hh2 : h^2 = n) (hδ : 0 ≤ δ)
    (hbig : 1 ≤ δ*h) (hedges : (1-δ)*h^3 ≤ ∑ v, (G.degree v : ℝ)) :
    (∑ v, ((holes G v : ℝ) + ((G.degree v : ℝ)-h)^2)) ≤ 3*δ*h^4 := by
  have henergy : (∑ v, ((holes G v : ℝ) + (G.degree v : ℝ)^2)) ≤
      (n : ℝ)^2 + ∑ v, (G.degree v : ℝ) := by
    exact_mod_cast (show (∑ v, (holes G v + G.degree v^2)) ≤ n^2 + ∑ v, G.degree v from
      by simpa only [Fintype.card_fin] using holes_energy_le G hsq)
  have hx : (∑ v, ((holes G v : ℝ) + ((G.degree v : ℝ)-h)^2)) =
      (∑ v, ((holes G v : ℝ) + (G.degree v : ℝ)^2)) -
        (2*h)*(∑ v, (G.degree v : ℝ)) + (n:ℝ)*h^2 := by
    rw [show (n:ℝ)*h^2 = ∑ _ : Fin n, h^2 by simp, mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [hx]
  rw [← hh2] at henergy ⊢
  have hz := mul_le_mul_of_nonneg_left hedges (show 0 ≤ 2*h-1 by linarith)
  nlinarith only [henergy, hz,
    mul_le_mul_of_nonneg_right hbig (show 0 ≤ h^3 by positivity),
    mul_nonneg hδ (show 0 ≤ h^3 by positivity)]

private theorem triple_at_peak {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hsq : SqFree G) {h k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/10)
    (hh : 100 ≤ h) (hh2 : h^2 = n) (hbig : 100 ≤ k^2*h)
    (hedges : (1-k^2/100)*h^3 ≤ ∑ v, (G.degree v : ℝ)) :
    let S := univ.filter fun v => ((G.degree v : ℝ) ≤ (1+k)*h ∧ (holes G v : ℝ) ≤ k*h^2)
    ∃ l ∈ S, 3 ≤ (G.neighborFinset l ∩ S).card := by
  classical
  let S := univ.filter fun v => ((G.degree v : ℝ) ≤ (1+k)*h ∧ (holes G v : ℝ) ≤ k*h^2)
  change ∃ l ∈ S, _
  have hhpos : 0<h := by linarith
  have henergy := total_defect G hsq (h := h) (δ := k^2/100) (by linarith) hh2
    (by positivity) (by linarith) hedges
  have point_charge (v) (hv : v ∈ Sᶜ) : k^2*h*(G.degree v:ℝ) ≤
      2*((holes G v:ℝ)+((G.degree v:ℝ)-h)^2) := by
    apply charge_vertex hhpos hk (by linarith) (by positivity)
    simpa [S] using hv
  have charge : k^2*h*(∑ v ∈ Sᶜ,(G.degree v:ℝ)) ≤
      2 * (∑ v, ((holes G v : ℝ) + ((G.degree v : ℝ)-h)^2)) := calc
    _ = ∑ v ∈ Sᶜ,(k^2*h*(G.degree v:ℝ)) := mul_sum _ _ _
    _ ≤ ∑ v ∈ Sᶜ,2*((holes G v:ℝ)+((G.degree v:ℝ)-h)^2) := sum_le_sum point_charge
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  have lowbad : (∑ v ∈ Sᶜ,(G.degree v:ℝ)) ≤ 6/100*h^3 := by
    apply le_of_mul_le_mul_left (a := k^2*h) _ (by positivity)
    nlinarith only [charge,henergy]
  apply good_frame G S
  rw [Fintype.card_fin]
  have ksq : k^2 ≤ 1 := by nlinarith [mul_nonneg hk.le (show 0≤1-k by linarith)]
  have hfinal : 2 * (∑ v ∈ Sᶜ, (G.degree v:ℝ)) + 2 * (n:ℝ) < ∑ v, (G.degree v:ℝ) := by
    rw [←hh2]
    nlinarith only [lowbad,hedges,mul_le_mul_of_nonneg_right ksq (show 0 ≤ h^3 by positivity),
      mul_le_mul_of_nonneg_right hh (sq_nonneg h), sq_pos_of_pos hhpos]
  exact_mod_cast hfinal

/-- On the sharp square-free scale, avoidance of `B` gives a near-full Latin table
of order arbitrarily close to the square root of the number of vertices. -/
theorem graph_table {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      N ≤ n → SqFree G → B.Free G →
      (1-δ)*(n:ℝ)*Real.sqrt n ≤ 2*(G.edgeFinset.card:ℝ) →
      ∃ M : ℕ, ∃ T : Table M, Real.sqrt n ≤ M ∧ (M:ℝ) ≤ (1+η)*Real.sqrt n ∧
        (1-η)*(M:ℝ)^2 ≤ T.filled := by
  let k : ℝ := η/1000
  have hk : 0<k := by dsimp [k]; positivity
  have hk1 : k ≤ 1/10 := by dsimp [k]; linarith
  have hk2 : k^2 ≤ k := by nlinarith [mul_nonneg hk.le (show 0 ≤ 1-k by linarith)]
  let δ := k^2/100
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge ((1/δ)^2)
  refine ⟨δ,hδ,N,?_⟩
  intro n G _ hn hsq hB he
  let h := Real.sqrt n
  have hh2 : h^2 = n := Real.sq_sqrt (by positivity)
  have hh0 : 0≤h := Real.sqrt_nonneg _
  have hlarge : 1/δ ≤ h := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (le_trans hN (by exact_mod_cast hn))
  have hbig' := (div_le_iff₀ hδ).mp hlarge
  have hbig : 100 ≤ k^2*h := by dsimp only [δ] at hbig'; linarith
  have hk2h : k^2*h ≤ k*h := mul_le_mul_of_nonneg_right hk2 hh0
  have khh : k*h ≤ h := by nlinarith only [mul_le_mul_of_nonneg_right hk1 hh0, hh0]
  have hh : 100 ≤ h := by linarith
  have hedges : (1-k^2/100)*h^3 ≤ ∑ v, (G.degree v:ℝ) := by
    rw [←Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    push_cast
    calc (1-k^2/100)*h^3 = (1-δ)*(n:ℝ)*h := by rw [←hh2]; dsimp only [δ]; ring
         _ ≤ _ := he
  let S := univ.filter fun v => ((G.degree v : ℝ) ≤ (1+k)*h ∧ (holes G v:ℝ) ≤ k*h^2)
  obtain ⟨l,hlS,hl⟩ := triple_at_peak G hsq hk hk1 hh hh2 hbig hedges
  obtain ⟨X,hX,Y,hY,D,hD,hXY,hXD,hYD,hlX,hlY,hlD⟩ := three_neighbors G hl
  let M := ⌊(1+k)*h⌋₊
  let b := ⌊k*h^2⌋₊
  have dg {v} (hv : v∈S) : G.degree v ≤ M := Nat.le_floor (mem_filter.mp hv).2.1
  have bg {v} (hv : v∈S) : holes G v ≤ b := Nat.le_floor (mem_filter.mp hv).2.2
  obtain ⟨T,hc⟩ := frameChart G X Y D l hsq hB hXY hXD hYD hlX hlY hlD
    (dg hX) (dg hY) (dg hD) (dg hlS) (bg hX) (bg hY) (bg hD)
  have hMu : (M:ℝ) ≤ (1+k)*h := Nat.floor_le (by positivity)
  have hMl : h ≤ M := by linarith only [Nat.lt_floor_add_one ((1+k)*h),hk2h,hbig]
  have hb : (b:ℝ) ≤ k*h^2 := Nat.floor_le (by positivity)
  have hκ : 1000*k = η := by dsimp [k]; ring
  refine ⟨M,T,hMl,hMu.trans (by gcongr; linarith only [hκ,hk]), ?_⟩
  rw [Fintype.card_fin] at hc
  have hcr : (n:ℝ) ≤ (T.filled:ℝ) + 3*(b:ℝ) + 30*((M:ℝ)+1) := by exact_mod_cast hc
  have hh3 : 100*h ≤ k*h^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (hbig.trans hk2h) hh0]
  have hmrough : (M:ℝ)+1 ≤ 3*h := by nlinarith only [hMu,khh,hh]
  have hrem : (1-4*k)*h^2 ≤ T.filled := by nlinarith only [hcr,hh2,hb,hh3,hmrough,hh0]
  have hMSq : (M:ℝ)^2 ≤ (1+3*k)*h^2 := calc
    _ ≤ ((1+k)*h)^2 := by gcongr
    _ = (1+2*k + k^2)*h^2 := by ring
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (sq_nonneg h); linarith
  calc (1-η)*(M:ℝ)^2 ≤ (1-η)*((1+3*k)*h^2) := by gcongr; linarith
       _ = ((1-η)*(1+3*k))*h^2 := by ring
       _ ≤ (1-4*k)*h^2 := by gcongr; nlinarith [mul_nonneg hη.le hk.le]
       _ ≤ _ := hrem

end E713.Scale
