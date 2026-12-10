import Submission.Erdos713.NearCell

/-! # Matrix inputs from the strong local cell sampler

Rows of the normalized adjacency kernel have mass exactly `degree/Δ`.
Together with the clipped record deficit and the ordered-chain telescoping
bound this yields the native normalized endpoint density lower bound.
-/
namespace E713.Wedge
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V]

abbrev adjM (D : SimpleGraph V) (Δ : ℝ) : Matrix V V ℝ := Matrix.of (adjWeight D Δ)

abbrev strongM (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V) :
    Matrix V V ℝ := Matrix.of (mass (strongRecord D K Δ pin near))

omit [Fintype V] [DecidableEq V] in
lemma adjM_nonneg (D : SimpleGraph V) {Δ : ℝ} (hd : 0 ≤ Δ) (a b : V) : 0 ≤ adjM D Δ a b :=
  div_nonneg (ind_nonneg ..) hd

omit [Fintype V] [DecidableEq V] in
lemma adjM_bound (D : SimpleGraph V) {Δ : ℝ} (hd : 0 ≤ Δ) (a b : V) : adjM D Δ a b ≤ 1/Δ :=
  div_le_div_of_nonneg_right (ind_le_one ..) hd

omit [Fintype V] [DecidableEq V] in
lemma adjM_swap (D : SimpleGraph V) (Δ : ℝ) (a b : V) : adjM D Δ a b = adjM D Δ b a := by
  simp only [adjM,Matrix.of_apply,adjWeight,ind_comm D a b]

omit [DecidableEq V] in
lemma adjM_row (D : SimpleGraph V) (Δ : ℝ) (a : V) : (∑ b, adjM D Δ a b) = D.degree a / Δ := by
  simp only [adjM,Matrix.of_apply,adjWeight,←sum_div,sum_ind]

omit [DecidableEq V] in
lemma adjM_col (D : SimpleGraph V) (Δ : ℝ) (a : V) : (∑ b, adjM D Δ b a) = D.degree a / Δ := by
  simp_rw [adjM_swap D Δ _ a, adjM_row]

lemma strongM_le_sq (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W)
    (near : W → Finset V) (a b : V) : strongM D K Δ pin near a b ≤ (adjM D Δ ^ 2) a b := by
  simpa only [sq,Matrix.mul_apply,adjM,Matrix.of_apply] using strongPair_le D K Δ pin near a b

/-- Matrix sum (`mTotal A / n` is the normalized average row mass). -/
def mTotal (A : Matrix V V ℝ) : ℝ := ∑ a, ∑ b, A a b

lemma row_pow_lower (S : Matrix V V ℝ) {a : ℝ} (hn : 0 ≤ a) (hs : ∀ i j, 0 ≤ S i j)
    (hl : ∀ i, a ≤ ∑ j, S i j) (m : ℕ) (i : V) : a^m ≤ ∑ j, (S^m) i j := by
  induction m generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ' S, pow_succ' a]
    simp only [Matrix.mul_apply]
    calc
      _ ≤ (∑ u, S i u) * a^m := mul_le_mul_of_nonneg_right (hl i) (pow_nonneg hn _)
      _ = ∑ u, S i u * a^m := sum_mul ..
      _ ≤ ∑ u, S i u * ∑ j, (S^m) u j := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u) (hs i u)
      _ = ∑ u, ∑ j, S i u * (S^m) u j := sum_congr rfl fun _ _ => mul_sum ..
      _ = _ := sum_comm

lemma mTotal_pow_lower [Nonempty V] (S : Matrix V V ℝ) {a : ℝ}
    (hn : 0 ≤ a) (hs : ∀ i j, 0 ≤ S i j) (hl : ∀ i, a ≤ ∑ j, S i j) (m : ℕ) :
    a^m ≤ mTotal (S ^ m) / Fintype.card V := by
  apply (le_div_iff₀ (show (0:ℝ)< Fintype.card V by positivity)).mpr
  simpa [mTotal, mul_comm] using sum_le_sum (s := univ) (fun i _ => row_pow_lower S hn hs hl m i)

omit [DecidableEq V] in
/-- Form of the actual endpoint mean for the `n * kernel` weighting. -/
lemma scaled_pair_mean [Nonempty V] (Q : Matrix V V ℝ) :
    ((∑ a, ∑ b, (Fintype.card V:ℝ) * Q a b) / ((Fintype.card V:ℝ)^2)) = mTotal Q / Fintype.card V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [←Finset.mul_sum, mTotal, sq]
  field_simp [hn]

/-- `defect`: normalized loss of `T` from `S²`; `chain`: no more than `k`
    copies of the one-cell loss accrue in the ordered chain. -/
lemma matrix_density_of_chain_loss [Nonempty V] (S T : Matrix V V ℝ) {a ε : ℝ} (k : ℕ)
    (ha : 0 ≤ a) (hs : ∀ i j, 0 ≤ S i j) (hl : ∀ i, a ≤ ∑ j, S i j)
    (defect : (mTotal (S^2) - mTotal T) / Fintype.card V ≤ ε)
    (chain : mTotal (S^(2*k+1)) - mTotal (T^k*S) ≤ k * (mTotal (S^2)-mTotal T)) :
    a^(2*k+1) - k*ε ≤ mTotal (T^k*S) / Fintype.card V := by
  have hn : 0 ≤ (Fintype.card V:ℝ) := Nat.cast_nonneg _
  have hc := div_le_div_of_nonneg_right chain hn
  rw [sub_div, mul_div_assoc] at hc
  have hd := mul_le_mul_of_nonneg_left defect (Nat.cast_nonneg k : (0:ℝ) ≤ _)
  linarith only [hc,hd,mTotal_pow_lower S ha hs hl (2*k+1)]

/-- Error in the normalized one-cell deficit bound. -/
def clipErr (n : ℝ) (r K J ℓ B : ℕ) (Δ : ℝ) : ℝ :=
  ((1+r+r*J : ℕ) : ℝ)/Δ + n/Δ^2 + centerFrac r J + ((4*K*ℓ*B : ℕ) : ℝ)/Δ

lemma strongM_defect [Nonempty V] (D : SimpleGraph V) {r K J : ℕ} {Δ : ℝ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) (pin : V → V → Finset W) (near : W → Finset V)
    {ℓ B : ℕ} (hp : ∀ x u, (pin x u).card ≤ ℓ) (hn : ∀ w, (near w).card ≤ B)
    (hΔ : ∀ u, (D.degree u : ℝ) ≤ Δ) (hpos : 0 < Δ) :
    (mTotal (adjM D Δ ^2) - mTotal (strongM D K Δ pin near)) / Fintype.card V ≤
      clipErr (Fintype.card V) r K J ℓ B Δ := by
  simpa only [clipErr, mTotal, sq,Matrix.mul_apply,adjM,Matrix.of_apply,strongM,sum_sub_distrib] using
    record_deficit (J := J) D H hK pin near hp hn hΔ hpos

section Parameters

lemma normalized_square_bound {c t Δ n : ℝ} (hc : 0 < c) (ht : 0 < t) (hd : 0 < Δ) (hn : 0 ≤ n)
    (hw : c*Real.sqrt (t*n) ≤ Δ) : n/Δ^2 ≤ 1/(c^2*t) := by
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) (mul_pos (sq_pos_of_pos hc) ht)).mpr
  calc
    n*(c^2*t) = (c*Real.sqrt (t*n))^2 := by rw [mul_pow, Real.sq_sqrt (mul_nonneg ht.le hn)]; ring
    _ ≤ Δ^2 := pow_le_pow_left₀ (by positivity) hw 2
    _ = 1*Δ^2 := (one_mul _).symm

/-- Finite quantitative hierarchy. The large blowup threshold does not
    depend on the link covers, the number of marks, or the near-set sizes.
    The cover bound then fixes `J`; local pin and near counts only affect
    the eventual vertex threshold. -/
lemma clipErr_scales {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ r : ℕ, ∃ J : ℕ, ∀ K ℓ B : ℕ,
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ Δ : ℝ, c * Real.sqrt ((t:ℝ)*n) ≤ Δ →
        clipErr n r K J ℓ B Δ ≤ ε := by
  let e := ε/3
  have hₑ : 0 < e := by dsimp [e]; positivity
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt (1 / (c^2 * e))
  have htp : 0 < t₀ := by exact_mod_cast (show (0:ℝ)<t₀ from lt_trans (by positivity) ht₀)
  refine ⟨t₀,htp,?_⟩; intro t htr r
  have ht : (0:ℝ)<t := by exact_mod_cast lt_of_lt_of_le htp htr
  have hscale : 1/(c^2*(t:ℝ)) ≤ e := by
    have := (div_le_iff₀ (mul_pos (sq_pos_of_pos hc) hₑ)).mp (ht₀.le.trans (show (t₀:ℝ) ≤ t by exact_mod_cast htr))
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hc) ht)).mpr
    linarith only [this]
  obtain ⟨J,hJ⟩ := exists_nat_gt (((2*(r+1) : ℕ) : ℝ)/e)
  have hfrac : centerFrac r J ≤ e := by
    apply (div_le_iff₀ (show (0:ℝ)<(J+1:ℕ) by positivity)).mpr
    have h := (div_le_iff₀ hₑ).mp hJ.le
    push_cast; push_cast at h; nlinarith only [h,hₑ.le]
  refine ⟨J,?_⟩; intro K ℓ B
  let C : ℝ := ((1+r+r*J : ℕ) : ℝ) + ((4*K*ℓ*B : ℕ) : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  let d₀ := C/e
  have hd₀ : 0 < d₀ := div_pos hC hₑ
  obtain ⟨N,hN⟩ := exists_nat_gt (d₀^2/(c^2*(t:ℝ)))
  have hNp : 0 < N := by exact_mod_cast (show (0:ℝ)<N from lt_trans (by positivity) hN)
  refine ⟨N,hNp,?_⟩; intro n hn Δ hh
  have hsq : d₀^2 ≤ (c*Real.sqrt ((t:ℝ)*n))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h := (div_le_iff₀ (mul_pos (sq_pos_of_pos hc) ht)).mp (hN.le.trans (show (N:ℝ) ≤ n by exact_mod_cast hn))
    linarith only [h]
  have hbig : d₀ ≤ Δ := (le_of_sq_le_sq hsq (by positivity)).trans hh
  have hpos := hd₀.trans_le hbig
  have hlin : C/Δ ≤ e := (div_le_iff₀ hpos).mpr (by linarith only [(div_le_iff₀ hₑ).mp hbig])
  have hs := (normalized_square_bound hc ht hpos (Nat.cast_nonneg _) hh).trans hscale
  dsimp only [C] at hlin
  rw [add_div] at hlin
  unfold clipErr; dsimp only [e] at hlin hs hfrac
  linarith only [hlin,hs,hfrac]

/-- A strictly positive, uniform density survives an arbitrary fixed chain
    length once the one-cell error is small enough. -/
lemma chain_slack {a E d : ℝ} (k : ℕ) (ha : 0 < a)
    (hE : E ≤ a^(2*k+1)/(2*((k:ℝ)+1))) (hd : a^(2*k+1) - k*E ≤ d) :
    a^(2*k+1)/2 ≤ d := by
  have h0 : 0 ≤ a^(2*k+1)/(2*((k:ℝ)+1)) := by positivity
  have hk := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg k : (0:ℝ) ≤ _)
  have hi := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ k+1 by linarith) h0
  have hr : ((k:ℝ)+1) * (a^(2*k+1)/(2*((k:ℝ)+1))) = a^(2*k+1)/2 := by field_simp
  linarith only [hd,hk,hi,hr]

end Parameters
end
end E713.Wedge
