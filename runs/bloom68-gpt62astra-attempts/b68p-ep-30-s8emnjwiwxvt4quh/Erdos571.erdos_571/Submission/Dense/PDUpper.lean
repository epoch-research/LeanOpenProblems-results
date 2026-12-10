import Submission.Dense.PDCount
import Submission.Dense.PDJoin

/-! # The Erdős–Simonovits upper reduction, one pair of roots
The sparse estimate is an ordinary extremal number. The two centers are
chosen on an edge; their neighborhoods have total order `O_K(d)` and,
before center deletion, at least `d^3/(K*m)` directed edges. -/
namespace PP.PD
open SimpleGraph Finset PA Filter Asymptotics
noncomputable section
open Classical

abbrev Upper {W : Type} (H : SimpleGraph W) (s : ℝ) : Prop :=
  (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n => (n : ℝ)^s)

theorem Upper.of_contained {W Z : Type} {H : SimpleGraph W} {J : SimpleGraph Z} {s : ℝ}
    (up : Upper J s) (f : H ⊑ J) : Upper H s := by
  refine IsBigO.trans ?_ up
  apply IsBigO.of_bound 1; filter_upwards with n
  simpa using f.extremalNumber_le (n:=n)

/-- Change from an eventual extremal-number bound to a bound on a free
induced graph of *any* order `≤ M`. We need not pad by isolated vertices. -/
theorem Upper.on_le {W : Type} {H : SimpleGraph W} {s : ℝ} (up : Upper H s) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V), H.Free G →
      ∀ M : ℕ, 1 ≤ M → Fintype.card V ≤ M → (G.edgeFinset.card : ℝ) ≤ C*(M : ℝ)^s := by
  obtain ⟨C,hC,bound⟩ := isBigO_iff'.mp up
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound
  refine ⟨C+(N : ℝ)^2,by positivity,?_⟩
  intro V _ G hf M hM hm
  let n := Fintype.card V
  by_cases h : N ≤ n
  · have h' := hN n h
    simp only [Real.norm_natCast,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h'
    have hm' : (n : ℝ) ≤ M := by exact_mod_cast hm
    calc (G.edgeFinset.card : ℝ) ≤ (extremalNumber n H : ℝ) := by exact_mod_cast card_edgeFinset_le_extremalNumber hf
         _ ≤ _ := h'
         _ ≤ _ := by gcongr; linarith only [sq_nonneg (N : ℝ)]
  · have hcard : G.edgeFinset.card ≤ n*n := by
      have hh := arcs_le G univ univ; rw [arcs_univ,card_univ] at hh; dsimp [n]; omega
    have hnn : n*n ≤ N^2 := by rw [sq]; gcongr <;> omega
    calc (G.edgeFinset.card : ℝ) ≤ (N : ℝ)^2 := by exact_mod_cast hcard.trans hnn
         _ ≤ C+(N : ℝ)^2 := by linarith
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hM) hs)

private theorem scale_conflict {m d x A : ℝ} (hm : 0 < m) (hd : 0 < d) (hx : 0 < x) (hA : 0 ≤ A)
    (scale : (A+1)*m^(1/(1+x)) ≤ d) (cost : d^3 ≤ m*A*d^(2-x)) : False := by
  have h1x : 0 < 1+x := by linarith
  have hpow := Real.rpow_le_rpow (by positivity) scale h1x.le
  rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hm.le _),← Real.rpow_mul hm.le,
    one_div_mul_cancel h1x.ne',Real.rpow_one] at hpow
  have hfactor : A+1 ≤ (A+1)^(1+x) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ A+1) (by linarith : (1:ℝ) ≤ 1+x)
  have hlt : m*A < d^(1+x) := (by nlinarith only [hm] : m*A < (A+1)*m).trans_le
    ((mul_le_mul_of_nonneg_right hfactor hm.le).trans hpow)
  have h := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hd (2-x))
  rw [← Real.rpow_add hd,show 1+x+(2-x)=(3:ℕ) by push_cast; ring,Real.rpow_natCast] at h
  exact h.not_ge cost

/-- Ordinary copies of `H` in a trimmed opposite-neighborhood window
suffice to embed `J` in the ambient bipartite graph. -/
def WindowLift {W U : Type} (H : SimpleGraph W) (J : SimpleGraph U) : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {col : V → Bool}, Proper G col → ∀ {u v : V}, G.Adj u v →
    ∀ f : Copy H G, (∀ x, (G.Adj u (f x) ∨ G.Adj v (f x)) ∧ f x ≠ u ∧ f x ≠ v) → J ⊑ G

theorem upper_of_window {W U : Type} {H : SimpleGraph W} {F : SimpleGraph U} (lift : WindowLift H F)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (up : Upper H (2-x)) : Upper F (2-x/(1+x)) := by
  let y : ℝ := 1/(1+x)
  let s : ℝ := 2-x
  have hy : 0 < y := by dsimp [y]; positivity
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have he : 2-x/(1+x) = 1+y := by dsimp [y]; field_simp [(by linarith : (1:ℝ)+x ≠ 0)]; ring
  obtain ⟨C,hC,bound⟩ := up.on_le (by linarith)
  obtain ⟨K,hK,extract⟩ := almost_regular hy
  let A : ℝ := K*(4*K+2*C*(2*(K : ℝ))^s)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨M,hM,reg⟩ := extract (A+1) (by linarith) 1
  rw [he]; apply IsBigO.of_bound M
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Real.norm_natCast,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  nth_rw 1 [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by positivity)).mpr
  intro G _ hf; by_contra! many
  obtain ⟨Q,hd,scale⟩ := reg G (by rw [Fintype.card_fin]; omega) (by
    rw [Fintype.card_fin]; simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using many.le)
  obtain ⟨u,v,huv,hcount⟩ := dense_pair Q.graph Q.pos hd Q.lower Q.upper
  let S := window Q.graph u v
  let J := Q.graph.induce (S : Set (Fin Q.n))
  have hfree : H.Free J := by
    rintro ⟨f⟩; apply hf; apply IsContained.trans _ Q.incl.isContained
    let F := (Copy.induce Q.graph (S : Set (Fin Q.n))).comp f
    apply lift Q.proper huv F
    intro z; exact mem_window Q.graph (f z).property
  have hD : 1 ≤ 2*(K*Q.d) := by have := Nat.mul_pos hK hd; omega
  have hj := bound J hfree (2*(K*Q.d)) hD (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact window_size Q.graph (Q.upper u) (Q.upper v))
  have hgeom : Q.d^3 ≤ Q.n*K*(4*(K*Q.d)+2*J.edgeFinset.card) :=
    hcount.trans (Nat.mul_le_mul_left _ (arcs_le_window Q.graph Q.upper))
  have d1 : (1:ℝ) ≤ Q.d := by exact_mod_cast hd
  have dd : (Q.d:ℝ) ≤ (Q.d:ℝ)^s := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le d1 hs
  push_cast at hj
  rw [← mul_assoc,Real.mul_rpow (by positivity) (by positivity)] at hj
  have hgeom' : (Q.d:ℝ)^3 ≤ Q.n*K*(4*((K:ℝ)*Q.d)+2*(J.edgeFinset.card:ℝ)) := by exact_mod_cast hgeom
  apply scale_conflict (Nat.cast_pos.mpr Q.pos) (by positivity : (0:ℝ) < Q.d) hx hA scale
  calc (Q.d:ℝ)^3 ≤ _ := hgeom'
       _ ≤ Q.n*K*(4*((K:ℝ)*(Q.d:ℝ)^s)+2*(C*((2*(K:ℝ))^s*(Q.d:ℝ)^s))) := by gcongr; exact hj
       _ = Q.n*A*(Q.d:ℝ)^(2-x) := by dsimp [A,s]; ring

/-- **One-pair Erdős–Simonovits densification.** In reciprocal-defect
coordinates the operation is `1/x ↦ 1/x + 1`. The full pair is joined,
including all opposite-side old vertices, not only the nonroots. -/
theorem join_upper {W : Type} {H : SimpleGraph W} {c : W → Bool} (conn : H.Connected) (hc : Proper H c)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (up : Upper H (2-x)) : Upper (join H c) (2-x/(1+x)) :=
  upper_of_window (by intro V G col hp u v huv f hf; exact extend_copy conn hc hp huv f hf) hx hx1 up

end
end PP.PD
