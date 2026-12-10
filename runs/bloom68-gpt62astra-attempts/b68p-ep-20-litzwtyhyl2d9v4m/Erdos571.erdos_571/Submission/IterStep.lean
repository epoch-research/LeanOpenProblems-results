import Submission.IterEmbed

/-! The analytic induction step for all positive powers. -/
namespace E571.Iter
open SimpleGraph Filter Asymptotics

private lemma upper_sub {V W : Type} {H : SimpleGraph V} {J : SimpleGraph W} {z : ℝ}
    (f : H ⊑ J) (h : Upper J z) : Upper H z := by
  apply IsBigO.trans _ h
  apply isBigO_of_le; intro n
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le] using
    (show (extremalNumber n H : ℝ) ≤ extremalNumber n J by exact_mod_cast f.extremalNumber_le)

/-- Enlarge an eventual upper bound to a forcing constant for hosts of *all* orders. -/
private lemma upper_forces {W : Type} {H : SimpleGraph W} {z : ℝ} (hz : 0 ≤ z) (hu : Upper H z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      C*(Fintype.card V : ℝ)^(1+z) < G.edgeFinset.card → H ⊑ G := by
  obtain ⟨D,hD,N,hub⟩ : ∃ D > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, (extremalNumber n H : ℝ) ≤ D*(n:ℝ)^(1+z) := by
    simpa only [Upper,isBigO_iff',eventually_atTop,Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hu
  refine ⟨max D N, hD.trans_le (le_max_left ..),?_⟩
  intro V _ G _ h
  let n := Fintype.card V
  change max D N * (n:ℝ)^(1+z) < _ at h
  have hpow := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (1+z)
  by_cases hn : N ≤ n
  · apply IsContained.of_extremalNumber_lt_card_edgeFinset
    exact_mod_cast (hub n hn).trans_lt ((mul_le_mul_of_nonneg_right (le_max_left ..) hpow).trans_lt h)
  · have h₁ : (n:ℝ) ≤ (n:ℝ)^(1+z) := by
      by_cases hn₀ : n = 0
      · simpa [hn₀] using hpow
      · have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' (show (1:ℝ) ≤ 1+z by linarith)
    have h₂ : G.edgeFinset.card ≤ n^2 := G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow n 2)
    have h₃ : (n:ℝ) ≤ max D N := (show (n:ℝ) ≤ N by exact_mod_cast le_of_not_ge hn).trans (le_max_right ..)
    have h₄ : (G.edgeFinset.card : ℝ) ≤ max D N * (n:ℝ)^(1+z) := calc
      _ ≤ (n:ℝ)^2 := by exact_mod_cast h₂
      _ = (n:ℝ)*n := pow_two _
      _ ≤ _ := mul_le_mul h₃ h₁ (Nat.cast_nonneg _) (hD.trans_le (le_max_left ..)).le
    exact (h.not_ge h₄).elim

private lemma step_colored (A : Atom) (k p : ℕ) (hp : 0 < p) (hb : 0 < A.b) {z : ℝ} (hz : 0 ≤ z)
    (hu : Upper ((power A p).qgraph k) z) : CUpper (power (step A k) p) z := by
  obtain ⟨C,hC,hforce⟩ := upper_forces hz hu
  refine ⟨C,hC,?_⟩; intro V _ G _ col hc hd
  obtain ⟨f⟩ := hforce V G hd
  let e₀ : (power A p).E := (⟨0,hp⟩,⟨0,hb⟩)
  obtain ⟨flip,hflip⟩ := qrigid (power A p) k e₀ (fun x => col (f x)) (fun {_ _} h => hc (f.toHom.map_rel' h))
  refine ⟨f.comp (stepCopy A k p),flip,fun v => ?_⟩
  simpa only [Copy.comp_apply,stepCopy_color A k hp] using hflip (stepCopy A k p v)

lemma Witness.range {A : Atom} {y : ℝ} (h : Witness A y) : 0 ≤ y ∧ y < 1 := by
  have ha : 0 < (A.a : ℝ) := by exact_mod_cast h.apos
  have hab : (A.a : ℝ) ≤ A.b := by exact_mod_cast h.ab
  rw [h.rate]
  exact ⟨sub_nonneg.mpr ((div_le_one (ha.trans_le hab)).mpr hab), sub_lt_self _ (div_pos ha (ha.trans_le hab))⟩

/-- Both estimates propagate, but the colored estimate uses the *full* expanded
graph in the host before restriction to the canonical subpattern. -/
lemma stepWitness (hu : Transfer) {A : Atom} {y : ℝ} (w : Witness A y) (k : ℕ) :
    Witness (step A k) (1 / ((k:ℝ)+2-y)) := by
  obtain ⟨hy₀,hy⟩ := w.range
  have hb := w.apos.trans_le w.ab
  have qbound (p : ℕ) (hp : 0 < p) := hu (power A p) k y hy₀ hy (w.colored p hp)
  have hden : 0 < (k:ℝ)+2-y := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change 0 < A.a + k*A.b; exact Nat.add_pos_left w.apos _
  · simp [add_mul]
  · have hb' : 0 < (A.b : ℝ) := by exact_mod_cast hb
    have ha' : 0 < (A.a : ℝ) := by exact_mod_cast w.apos
    have hbnew : 0 < (A.a:ℝ) + (k+1:ℝ)*A.b := by positivity
    have ht : (k:ℝ)+2-y = ((A.a:ℝ)+(k+1:ℝ)*A.b)/A.b := by
      rw [w.rate]; field_simp; ring
    rw [ht,div_div_eq_mul_div,one_mul]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    field_simp [hbnew.ne']; ring
  · intro p hp; rw [← power_graph]; exact upper_sub ⟨stepCopy A k p⟩ (qbound p hp)
  · intro p hp; exact step_colored A k p hp hb (by positivity) (qbound p hp)

end E571.Iter
