import Submission.Scratch.DiffuseTail
/-! # Uniform diffuseness of codegree rows of biclique-free graphs -/
open SimpleGraph Finset Filter
open scoped Classical
namespace Erdos713.Diffuse
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_codegree_le (u : V) {D : ℕ} (hd : G.maxDegree ≤ D) :
    ∑ z, codegree G u z ≤ D^2 := by
  classical
  let R (z v : V) := G.Adj z v
  have ha (z : V) : (G.neighborFinset u).bipartiteAbove R z =
      G.neighborFinset u ∩ G.neighborFinset z := by ext v; simp [R]
  have hb (v : V) : univ.bipartiteBelow R v = G.neighborFinset v := by
    ext z; simp [R,adj_comm]
  calc
    _ = ∑ z, #((G.neighborFinset u).bipartiteAbove R z) := by simp only [ha,codegree_eq_card_inter]
    _ = ∑ v ∈ G.neighborFinset u, #(univ.bipartiteBelow R v) := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _ ∈ G.neighborFinset u, D := by
      simp only [hb,card_neighborFinset_eq_degree]
      exact sum_le_sum fun v _ ↦ (G.degree_le_maxDegree v).trans hd
    _ ≤ _ := by
      simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,pow_two]
      exact Nat.mul_le_mul_right D ((G.degree_le_maxDegree u).trans hd)

lemma split_second (u : V) {D : ℕ} (hd : G.maxDegree ≤ D) (k : ℕ) :
    ∑ z, codegree G u z ^ 2 ≤ (k + #(heavy G u k))*D^2 := by
  classical
  have hle (z : V) : codegree G u z ≤ D := by
    calc
      _ = #(G.neighborFinset u ∩ G.neighborFinset z) := codegree_eq_card_inter G ..
      _ ≤ #(G.neighborFinset u) := card_le_card inter_subset_left
      _ ≤ _ := by simpa only [card_neighborFinset_eq_degree] using (G.degree_le_maxDegree u).trans hd
  calc
    _ ≤ ∑ z, (k * codegree G u z + if z ∈ heavy G u k then D^2 else 0) := by
      apply sum_le_sum
      intro z _
      by_cases hz : z ∈ heavy G u k
      · simpa only [if_pos hz] using (Nat.pow_le_pow_left (hle z) 2).trans (Nat.le_add_left _ _)
      · simp only [if_neg hz,add_zero,pow_two]
        exact Nat.mul_le_mul_right _ <| (lt_of_not_ge (mt (mem_heavy G).mpr hz)).le
    _ ≤ _ := by
      simp only [sum_add_distrib, ←mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left k (sum_codegree_le G u hd)) _

/-- Tail estimate without graph-order assumptions: for fixed `h,M`, as the degree
cap tends to infinity, the sum of squares along each row is eventually at most
`D³/M`, uniformly over graphs and row choices. -/
theorem co_row_scale (h M : ℕ) (hM : 0 < M) : ∃ D₀ : ℕ, ∀ D ≥ D₀,
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (completeBipartiteGraph (Fin h) (Fin h)).Free G → G.maxDegree ≤ D →
    ∀ u, M * ∑ z, codegree G u z ^ 2 ≤ D^3 := by
  refine ⟨4*M*(1+h + h*(4*M)^h)+12*M,?_⟩
  intro D hD V _ G _ hf hd u
  let B := D/(4*M)+1
  have hpos : 0 < 4*M := by omega
  have hsmall : h*(4*M)^h ≤ B := by
    have : 4*M*(h*(4*M)^h) ≤ D := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) (le_trans (Nat.le_add_right ..) hD)
      omega
    exact le_trans ((Nat.le_div_iff_mul_le hpos).mpr (Nat.mul_comm .. ▸ this)) (by simp [B])
  have hB : h ≤ B := by
    refine le_trans (b:=D/(4*M)) ((Nat.le_div_iff_mul_le hpos).mpr ?_) (by simp [B])
    rw [Nat.mul_comm]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (le_trans (Nat.le_add_right ..) hD)
    omega
  have hbnd : D ≤ 4*M*B := by
    have := Nat.lt_mul_div_succ D hpos
    simpa [B,Nat.mul_comm,Nat.add_assoc] using this.le
  have hmass := heavy_mul_pow_le G (Δ:=4*M*B) (k:=2*B) hf (hd.trans hbnd) (by omega) u
  simp only [Nat.mul_div_cancel_left _ (by decide : 0<2),mul_pow] at hmass
  have hH : #(heavy G u (2*B)) ≤ B := by
    apply le_trans _ hsmall
    refine Nat.le_of_mul_le_mul_right ?_ (by simp [B] : 0 < B^h)
    convert hmass using 1; ring
  have htheta : 3*M*B ≤ D := by
    have hmu := Nat.mul_div_le D (4*M)
    have hmul : (4*M)*(D/(4*M)) ≤ D := by simpa [Nat.mul_comm] using hmu
    dsimp [B]
    nlinarith [Nat.le_add_left (12*M) (4*M*(1+h+h*(4*M)^h))]
  calc
    _ ≤ M * ((2*B + #(heavy G u (2*B))) * D^2) := Nat.mul_le_mul_left _ (split_second G u hd _)
    _ ≤ M * ((2*B+B)*D^2) := by gcongr
    _ = (3*M*B)*D^2 := by ring
    _ ≤ D*D^2 := Nat.mul_le_mul_right _ htheta
    _ = D^3 := by ring

/-- The second moment divided by `n*sqrt n` vanishes uniformly for maximum
degree `O(sqrt n)`. The order parameter may be *any* external `n`; in particular
the same estimate works on a selected vertex subset or after edge thinning. -/
theorem eventually_co_rows (h : ℕ) {A ε : ℝ} (hA : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (completeBipartiteGraph (Fin h) (Fin h)).Free G →
    (G.maxDegree : ℝ) ≤ A * Real.sqrt n → ∀u,
      (∑ z, (codegree G u z : ℝ)^2) ≤ ε * (n:ℝ) * Real.sqrt n := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((A+2)^3 / ε)
  have hm : (A+2)^3 < (M:ℝ)*ε := (div_lt_iff₀ he).mp hM
  have hM' : 0 < M := by exact_mod_cast (show (0:ℝ) < M from lt_of_le_of_lt (by positivity) hM)
  obtain ⟨D₀,hD₀⟩ := co_row_scale h M hM'
  have hts : Tendsto (fun n : ℕ ↦ Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hts.eventually_ge_atTop (D₀:ℝ),hts.eventually_ge_atTop 1] with n hn hn1 V _ G _ hf hd u
  let D := ⌈(A+1)*Real.sqrt n⌉₊
  have hup : (A+1)*Real.sqrt n ≤ D := Nat.le_ceil _
  have hge : (D₀:ℝ) ≤ (D:ℝ) := hn.trans <| by nlinarith [mul_nonneg hA (Real.sqrt_nonneg n)]
  have hdd : (G.maxDegree : ℝ) ≤ D := hd.trans (by nlinarith [Real.sqrt_nonneg n])
  have hc := hD₀ D (by exact_mod_cast hge) G hf (by exact_mod_cast hdd) u
  have hc' : (M:ℝ) * (∑ z, (codegree G u z : ℝ)^2) ≤ (D:ℝ)^3 := by exact_mod_cast hc
  have hh : (D:ℝ) ≤ (A+2)*Real.sqrt n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (A+1)*Real.sqrt n by positivity)
    change (⌈(A+1)*Real.sqrt n⌉₊:ℝ) ≤ _
    linarith
  have hpower : (Real.sqrt (n:ℝ))^3 = (n:ℝ)*Real.sqrt n := by
    rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ (Nat.cast_pos.mpr hM')
  calc
    _ ≤ (D:ℝ)^3 := hc'
    _ ≤ ((A+2)*Real.sqrt n)^3 := by gcongr
    _ = (A+2)^3*((n:ℝ)*Real.sqrt n) := by rw [mul_pow,hpower]
    _ ≤ ((M:ℝ)*ε)*((n:ℝ)*Real.sqrt n) := by gcongr
    _ = _ := by ring

end Erdos713.Diffuse
#print axioms Erdos713.Diffuse.eventually_co_rows
