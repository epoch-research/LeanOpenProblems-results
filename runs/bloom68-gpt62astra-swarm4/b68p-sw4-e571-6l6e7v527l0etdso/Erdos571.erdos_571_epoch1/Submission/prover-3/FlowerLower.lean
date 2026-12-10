import Submission.FlowerTransfer

namespace Erdos571.Flower
open Filter SimpleGraph Asymptotics

private lemma lower_all_sizes {V : Type} {H : SimpleGraph V} {a b : ℕ} (hb : 0 < b)
    (hlarge : ∀ᶠ j : ℕ in atTop,
      (((2 ^ (j+1))^b).choose 2 : ℕ) ≤ (2 ^ (j+1))^a * extremalNumber ((2^(j+1))^b) H) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ)/b)) =O[atTop] fun n ↦ (extremalNumber n H : ℝ) := by
  obtain ⟨j0,hj0⟩ := eventually_atTop.1 hlarge
  let D := 2 ^ b
  have hD : 1 < D := Nat.one_lt_pow hb.ne' (by decide)
  let x : ℝ := a / (b : ℝ)
  have hx : 0 ≤ x := div_nonneg (by positivity) (by positivity)
  refine isBigO_iff.mpr ⟨4 * (D : ℝ)^x, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (D^j0)] with n hn htime
  let j := Nat.log D n
  let q := 2^(j+1)
  let N := q^b
  have hN : N = D^(j+1) := by dsimp [N,q,D]; rw [← pow_mul, ← pow_mul, mul_comm]
  have hlow : n ≤ N := hN ▸ (Nat.lt_pow_succ_log_self hD n).le
  have hhigh : N ≤ D*n := by
    rw [hN, pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hs1 : N.choose 2 ≤ q^a * extremalNumber N H := hj0 j (Nat.le_log_of_pow_le hD htime)
  have hs2 := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hlow) hlow
  have hchooseN : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hlow)
  have hchoosen : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hqpos : (0 : ℝ) < q := by dsimp [q]; positivity
  have hqa : (0 : ℝ) < (q : ℝ)^a := by positivity
  have he : (n.choose 2 : ℝ) ≤ (q : ℝ)^a * (extremalNumber n H : ℝ) := by
    have h1 : (1:ℝ)/(q:ℝ)^a ≤ (extremalNumber N H : ℝ)/(N.choose 2) := by
      rw [div_le_div_iff₀ hqa hchooseN, one_mul, mul_comm]
      exact_mod_cast hs1
    have h2 := h1.trans hs2
    rwa [div_le_div_iff₀ hqa hchoosen, one_mul, mul_comm] at h2
  have hxmul : (b:ℝ)*x = a := by dsimp [x]; field_simp
  have hqx : (q:ℝ)^a ≤ (D:ℝ)^x * (n:ℝ)^x := by
    rw [← Real.mul_rpow (Nat.cast_nonneg D) (Nat.cast_nonneg n)]
    calc
      _ = ((N:ℝ)^x) := by
        rw [show (N:ℝ) = (q:ℝ)^b by norm_cast, ← Real.rpow_natCast_mul hqpos.le, hxmul,
          Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhigh) hx
  replace he := he.trans (mul_le_mul_of_nonneg_right hqx (Nat.cast_nonneg _))
  rw [Nat.cast_choose_two] at he
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by positivity
  have sqle : (n : ℝ)^2 ≤ 4 * ((D:ℝ)^x * (n:ℝ)^x * extremalNumber n H) := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) hn0.le]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn0.le _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n H))]
  change (n:ℝ)^(2-x) ≤ _
  rw [Real.rpow_sub hn0, Real.rpow_two, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
  linarith only [sqle]

/-- General lower bound for disjoint rooted powers: for a fixed number `r` of
roots, powers with sufficiently many distinct `a`-vertex petals contributing `b`
distinct edges each have extremal number at least a constant times `n^(2-a/b)`. -/
theorem exists_configuration_lower (r a b : ℕ) (hb : 0 < b) :
    ∃ t : ℕ, 0 < t ∧ ∀ {V : Type} {H : SimpleGraph V}, Configuration H r a b t →
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ)/b)) =O[atTop] fun n ↦ (extremalNumber n H : ℝ) := by
  classical
  obtain ⟨t,ht,hcol⟩ := exists_color_family r a b hb
  refine ⟨t,ht,fun {V H} config ↦ lower_all_sizes hb ?_⟩
  filter_upwards [hcol] with j hj
  obtain ⟨par,hpar⟩ := hj
  let F := GaloisField 2 (j+1)
  let : Fintype F := Fintype.ofFinite _
  have hF : Fintype.card F = 2^(j+1) := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (j+1) (by omega)
  obtain ⟨tag,h⟩ := exists_cell_large (edgeColor par)
  let G := cellGraph (edgeColor par) tag
  have hfree : H.Free G := fun ⟨f⟩ ↦ hpar tag ⟨config.map f⟩
  have hl := card_edgeFinset_le_extremalNumber hfree
  have h' : ((Fintype.card (FieldVector F b)).choose 2) ≤ Fintype.card (Fin a → F) *
      extremalNumber (Fintype.card (FieldVector F b)) H := h.trans (Nat.mul_le_mul_left _ hl)
  simpa [FieldVector, hF] using h'

end Erdos571.Flower
