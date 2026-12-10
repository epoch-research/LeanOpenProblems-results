import Submission.Upper.DensLink

/-! # The exponent in two-sided link extraction -/

open SimpleGraph Finset Filter

namespace Erdos571.Densify

/-- An ordinary (unoriented, non-induced) extremal upper bound. -/
abbrev Upper {W : Type*} (H : SimpleGraph W) (p : ℝ) :=
  Asymptotics.IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ)) (fun n : ℕ ↦ (n : ℝ)^p)

/-- At degree scale `C*m^(1/(1+α))`, the three-path lower bound beats the
parent's `d^(2-α)` link edge threshold. -/
private theorem scale {α m d q κ K : ℝ} (hα : 0 ≤ α) (hm : 0 < m) (hd : 0 < d)
    (hq : d ≤ 8*q) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (h : (512*κ*K^(2-α)+1)^((1+α)⁻¹) * m^((1+α)⁻¹) ≤ d) :
    m * (κ*(K*d)^(2-α)) < q^3 := by
  have ha : 0 < 1+α := by linarith
  have hpos : 0 < 512*κ*K^(2-α)+1 := by positivity
  rw [← Real.mul_rpow hpos.le hm.le] at h
  have h' := Real.rpow_le_rpow (by positivity) h ha.le
  rw [Real.rpow_inv_rpow (by positivity) ha.ne'] at h'
  have h'' : 512*κ*K^(2-α)*m < d^(1+α) := by linarith only [h',hm]
  have := mul_lt_mul_of_pos_right h'' (Real.rpow_pos_of_pos hd (2-α))
  rw [← Real.rpow_add hd, show 1+α+(2-α) = (3:ℝ) by ring, show d^(3:ℝ) = d^(3:ℕ) from Real.rpow_natCast d 3] at this
  have hp := pow_le_pow_left₀ hd.le hq 3
  rw [Real.mul_rpow hK hd.le]
  linarith only [this, hp]

/-- A copy of `H` in a small bipartite link, even after excluding `L` vertices.
All constants are independent of the host. No oriented Zarankiewicz estimate is needed. -/
theorem force_link {W : Type*} {H : SimpleGraph W} {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 2)
    (hH : Upper H (2-α)) (K L : ℕ) : ∃ (C : ℝ) (D : ℕ),
    ∀ (m d : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (F : Finset (Fin m)),
      0 < m → F.card ≤ L → D ≤ d → C*(m : ℝ)^((1+α)⁻¹) ≤ d → d ≤ G.minDegree →
      G.maxDegree ≤ K*d → Nonempty (LinkedCopy H (G.induce (↑F : Set (Fin m))ᶜ)) := by
  classical
  obtain ⟨κ,hκ,hbound⟩ := hH.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound.bound
  let K' : ℝ := K + 1
  refine ⟨(512*κ*K'^(2-α)+1)^((1+α)⁻¹), 8*(N+L+1), ?_⟩
  intro m d G _ F hm hF hd hscale hlo hhi
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let q := d/4
  have hq : 0 < q := by dsimp [q]; omega
  have hqd : q ≤ d := Nat.div_le_self ..
  have hlow (v : Fin m) : 2*q + F.card + 1 ≤ G.degree v :=
    le_trans (by dsimp [q]; omega) (hlo.trans (G.minDegree_le_degree v))
  obtain ⟨x,y,A,B,hxy,hx,hy,hA,hB,hAB,hAF,hBF,hyA,hxB,hcard,hmass⟩ :=
    exists_dense_link G F hq hlow
  apply linked_of_cross G hxy hx hy hA hB hAB hAF hBF hyA hxB
  apply IsContained.of_extremalNumber_lt_card_edgeFinset
  let n := Fintype.card (A ⊕ B)
  have hn : n = A.card + B.card := by simp [n]
  have hnN : N ≤ n := by rw [hn,hcard]; dsimp [q]; omega
  have hex : (extremalNumber n H : ℝ) ≤ κ*(n : ℝ)^(2-α) := by
    simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      using hN n hnN
  have hnle : (n : ℝ) ≤ K' * d := by
    have hb := (card_le_card hB).trans ((G.card_neighborFinset_eq_degree y).le.trans
      ((G.degree_le_maxDegree y).trans hhi))
    dsimp [K']; rw [hn,hcard]; push_cast; exact_mod_cast (by nlinarith only [hb,hqd] : q + B.card ≤ (K+1)*d)
  have hq8 : d ≤ 8*q := by dsimp [q]; omega
  have hnum := scale (q := (q:ℝ)) hα (show 0 < (m:ℝ) by exact_mod_cast hm)
    (show 0 < (d:ℝ) by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hq8)
    hκ.le (show 0 ≤ K' by dsimp [K']; positivity) hscale
  have hm' : (q:ℝ)^3 ≤ (m:ℝ)*(G.interedges A B).card := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using hmass : q^3 ≤ m*(G.interedges A B).card)
  have hlinks : κ*(K'*d)^(2-α) < (G.interedges A B).card :=
    (mul_lt_mul_iff_right₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).mp (hnum.trans_le hm')
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hnle (by linarith : 0 ≤ 2-α)
  have hlt := (hex.trans (mul_le_mul_of_nonneg_left hpow hκ.le)).trans_lt hlinks
  exact (show extremalNumber n H < (G.interedges A B).card by exact_mod_cast hlt).trans_le
    (cross_edges G A B)

end Erdos571.Densify
