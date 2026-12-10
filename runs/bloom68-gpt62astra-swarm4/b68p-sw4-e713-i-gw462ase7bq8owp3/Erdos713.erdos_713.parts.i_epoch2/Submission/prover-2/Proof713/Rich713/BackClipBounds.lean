import Submission.Proof713.Seq713

/-! Finite estimates for clipping using the degrees in the original ordinary graph.
All losses count ordered flags; thus density throughout is `2E/(n√n)`. -/

open SimpleGraph Finset Erdos713.Seq
open scoped Classical
noncomputable section
namespace Erdos713.BackHigh

variable {V : Type*} [Fintype V]

/-- Real-valued ordinary degree. -/
def d (G : SimpleGraph V) (x : V) : ℝ := (nbr G x).card

lemma d_nonneg (G : SimpleGraph V) (x : V) : 0 ≤ d G x := Nat.cast_nonneg _

lemma d_mono {A G : SimpleGraph V} (h : A ≤ G) (x : V) : d A x ≤ d G x := by
  unfold d; exact_mod_cast card_le_card (show nbr A x ⊆ nbr G x from fun _ hy => mem_nbr.mpr (h (mem_nbr.mp hy)))

lemma clip_le (G : SimpleGraph V) (D : ℝ) : clip G D ≤ G := fun _ _ h => h.1

lemma clip_cap (G : SimpleGraph V) {D : ℝ} (hD : 0 ≤ D) (x : V) : d (clip G D) x ≤ D := by
  by_cases h : d G x ≤ D
  · exact (d_mono (clip_le G D) x).trans h
  · have he : nbr (clip G D) x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy => h (mem_nbr.mp hy).2.1
    simpa [d, he] using hD

lemma clip_free (G : SimpleGraph V) (D : ℝ) (hf : Alias.H.Free G) : Alias.H.Free (clip G D) :=
  fun hc => hf (hc.mono_right (clip_le G D))

lemma clip_zero (G : SimpleGraph V) : clip G 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x y h
  have hd : 0 < d G x := Nat.cast_pos.mpr (card_pos.mpr ⟨y, mem_nbr.mpr h.1⟩)
  exact (not_lt_of_ge h.2.1 hd).elim

omit [Fintype V] in
lemma alias_free_bot : Alias.H.Free (⊥ : SimpleGraph V) := by
  apply free_bot (A := Alias.H)
  show Alias.H ≠ ⊥
  intro e
  have hc : Alias.H.Adj (Alias.pt (.a 0)) (Alias.ln (.w 0)) := by decide
  simp [e] at hc

lemma sum_d (G : SimpleGraph V) : (∑ x, d G x) = 2 * (G.edgeFinset.card : ℝ) := by
  simp only [d, nbr_card, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

lemma density_mono {A G : SimpleGraph V} (h : A ≤ G) : density A ≤ density G := by
  rw [density, density, ← sum_d, ← sum_d]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => d_mono h x) (by positivity)

private def flag (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0

private lemma sum_flag (G : SimpleGraph V) (x : V) : (∑ y, flag G x y) = d G x := by
  have h : (univ.filter (G.Adj x)) = nbr G x := by ext; simp
  rw [d, ← h, natCast_card_filter]; rfl

/-- An edge removed by clipping is charged to a high-degree endpoint.
With ordered flags this gives a factor of at most two. -/
lemma loss_le (G : SimpleGraph V) (D : ℝ) :
    (∑ x, d G x) - (∑ x, d (clip G D) x) ≤ 2 * ∑ x, if D < d G x then d G x else 0 := by
  let w (x y : V) := if D < d G x then flag G x y else 0
  have loc (x y : V) : flag G x y - flag (clip G D) x y ≤ w x y + w y x := by
    have E : (clip G D).Adj x y ↔ G.Adj x y ∧ d G x ≤ D ∧ d G y ≤ D := Iff.rfl
    by_cases hxy : G.Adj x y <;> by_cases hx : d G x ≤ D <;> by_cases hy : d G y ≤ D <;>
      simp [w, flag, E, hxy, G.adj_comm y x, hx, hy, not_lt_of_ge, lt_of_not_ge]
  have hw : (∑ x, ∑ y, w x y) = ∑ x, if D < d G x then d G x else 0 := by
    apply sum_congr rfl; intro x _; by_cases hx : D < d G x <;> simp [w, hx, sum_flag]
  have flip : (∑ x, ∑ y, w y x) = ∑ x, ∑ y, w x y := sum_comm
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => loc x y
  simpa only [sum_sub_distrib, sum_add_distrib, sum_flag, flip, hw, two_mul] using h

lemma moment_loss (G : SimpleGraph V) {D : ℝ} (hD : 0 ≤ D) :
    ((∑ x, d G x) - (∑ x, d (clip G D) x)) * D ≤ 2 * (sqdeg G : ℝ) := by
  have hs (x : V) : (if D < d G x then d G x else 0) * D ≤ (d G x)^2 := by
    split_ifs with h
    · simpa [sq] using mul_le_mul_of_nonneg_left h.le (d_nonneg G x)
    · simp [sq_nonneg]
  have h := mul_le_mul_of_nonneg_right (loss_le G D) hD
  rw [mul_assoc, sum_mul] at h
  apply h.trans; apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [sqdeg, d] using (sum_le_sum (s := univ) fun x _ => hs x)

/-- First and second moments of normalized degree, always dividing by the original order. -/
def z {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) : ℝ := d G x / Real.sqrt n

def dev {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := (∑ x, |z G x - Real.sqrt 2|) / n

def var₂ {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := (∑ x, (z G x - Real.sqrt 2)^2) / n

lemma density_eq_mean {n : ℕ} (G : SimpleGraph (Fin n)) : density G = (∑ x, z G x) / n := by
  simp only [density, Fintype.card_fin, ← sum_d, z, ← sum_div]; ring

lemma dev_le_sqrt_var {n : ℕ} (G : SimpleGraph (Fin n)) : dev G ≤ Real.sqrt (var₂ G) := by
  apply Real.le_sqrt_of_sq_le; simpa only [card_univ, Fintype.card_fin, sq_abs, dev, var₂] using
    (sum_div_card_sq_le_sum_sq_div_card (s := univ) (f := fun x => |z G x - Real.sqrt 2|))

private lemma wedges (G : SimpleGraph V) : (∑ x, ∑ y, cd G x y) = sqdeg G := by
  have eq (x y : V) : cd G x y = ∑ l ∈ nbr G x, if y ∈ nbr G l then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]; apply congrArg card; ext l; simp [G.adj_comm y]
  simp_rw [eq]
  calc
    _ = ∑ x, ∑ l ∈ nbr G x, (nbr G l).card := by
      apply sum_congr rfl; intro x _; rw [sum_comm]; simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
    _ = ∑ l, ∑ _x ∈ nbr G l, (nbr G l).card := by
      apply sum_comm'; intro x l; simp only [mem_univ, true_and, and_true, mem_nbr]; exact G.adj_comm x l
    _ = _ := by simp [sqdeg, sq]

lemma moment_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    (sqdeg G : ℝ) ≤ 2 * (n : ℝ)^2 + (∑ x, d G x) + exc G 2 := by
  have p (x y : Fin n) : cd G x y ≤
      2 + (if y = x then (nbr G x).card else 0) + (if x = y then 0 else cd G x y - 2) := by
    by_cases h : x = y
    · subst y; simp [cd, common]
    · simp [h, Ne.symm h]; omega
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => p x y
  rw [wedges] at h
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  have he : (∑ x, ∑ y, if x = y then 0 else cd G x y - 2) = exc G 2 := by
    unfold exc; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    by_cases ha : x = y <;> simp [ha]
  rw [he] at h
  push_cast [d]; exact_mod_cast (show sqdeg G ≤ 2*n^2 + (∑ x, (nbr G x).card) + exc G 2 by
    rwa [show 2*n^2 = n*(n*2) by ring])

lemma var_le {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < (n : ℝ)) :
    var₂ G ≤ 2 + density G / Real.sqrt n + (exc G 2 : ℝ) / (n : ℝ)^2 -
      2 * Real.sqrt 2 * density G + (Real.sqrt 2)^2 := by
  have hq := Real.sqrt_pos.mpr hn
  have hq2 := Real.sq_sqrt hn.le
  have he : (∑ x, (z G x)^2) / n = (sqdeg G : ℝ) / (n : ℝ)^2 := by
    simp only [z, div_pow, hq2, ← sum_div, d, sqdeg, Nat.cast_sum, Nat.cast_pow]; ring
  have hz : var₂ G = (∑ x, (z G x)^2) / n - 2 * Real.sqrt 2 * density G + (Real.sqrt 2)^2 := by
    rw [var₂, density_eq_mean]; simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
    simp [hn.ne', add_div, sub_div]; ring
  rw [hz, he]; gcongr
  have h := div_le_div_of_nonneg_right (moment_le G) (sq_nonneg (n : ℝ))
  convert h using 1
  rw [density, Fintype.card_fin, ← sum_d]; field_simp; rw [hq2]; ring

lemma diff_mul {n : ℕ} (A G : SimpleGraph (Fin n)) (hn : 0 < (n : ℝ)) :
    (density G - density A) * ((n : ℝ) * Real.sqrt n) = (∑ x, d G x) - (∑ x, d A x) := by
  have hq := Real.sqrt_pos.mpr hn
  rw [density, density, Fintype.card_fin, ← sum_d, ← sum_d]; field_simp

/-- At a cap `M√n`, the edge-density loss is bounded by the normalized second moment divided by M. -/
lemma coarse_loss {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < (n : ℝ)) {M C : ℝ} (hM : 0 < M)
    (hs : (sqdeg G : ℝ) ≤ C * n^2) :
    density G - density (clip G (M * Real.sqrt n)) ≤ 2*C/M := by
  apply (le_div_iff₀ hM).2
  apply le_of_mul_le_mul_right (a := (n : ℝ)^2) _ (sq_pos_of_pos hn)
  let A := clip G (M * Real.sqrt n)
  change (density G - density A) * M * (n : ℝ)^2 ≤ _
  calc _ = ((∑ x, d G x) - (∑ x, d A x)) * (M * Real.sqrt n) := by
             rw [← diff_mul A G hn]; ring_nf; rw [Real.sq_sqrt hn.le]; ring
       _ ≤ 2 * (sqdeg G : ℝ) := moment_loss G (by positivity)
       _ ≤ 2 * (C * n^2) := mul_le_mul_of_nonneg_left hs (by norm_num)
       _ = _ := by ring

lemma dev_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ dev G := by unfold dev; positivity

/-- Edge losses also bound the difference in normalized average absolute degree deviations. -/
lemma dev_transfer {n : ℕ} {A G : SimpleGraph (Fin n)} (h : A ≤ G) :
    dev G ≤ (density G - density A) + dev A := by
  have p (x : Fin n) : |z G x - Real.sqrt 2| ≤ (z G x - z A x) + |z A x - Real.sqrt 2| := by
    have hz : 0 ≤ z G x - z A x := sub_nonneg.mpr
      (div_le_div_of_nonneg_right (d_mono h x) (Real.sqrt_nonneg _))
    simpa only [sub_add_sub_cancel, abs_of_nonneg hz] using abs_add_le (z G x - z A x) (z A x - Real.sqrt 2)
  simp only [dev, density_eq_mean, ← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => p x) (Nat.cast_nonneg _)

/-- Once degrees concentrate in `L¹`, clipping using the degrees of the raw graph costs little.
This estimate does not involve the degrees of any auxiliary trimmed graph. -/
lemma sharp_loss {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < (n : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    density G - density (clip G ((Real.sqrt 2 + δ) * Real.sqrt n)) ≤
      2 * (1 + Real.sqrt 2 / δ) * dev G := by
  let r := Real.sqrt 2
  let q := Real.sqrt n
  have hq : 0 < q := Real.sqrt_pos.mpr hn
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have p (x : Fin n) : (if (r + δ)*q < d G x then d G x else 0) ≤
      (1 + r/δ) * |z G x - r| * q := by
    split_ifs with h
    · have hz : r+δ < z G x := (lt_div_iff₀ hq).2 h
      have h1 : r * δ ≤ r * (z G x - r) := mul_le_mul_of_nonneg_left (by linarith) hr
      have h2 : z G x ≤ (1+r/δ)*(z G x-r) := by field_simp; linarith
      rw [abs_of_nonneg (by linarith : 0 ≤ z G x-r)]
      exact (div_le_iff₀ hq).1 h2
    · positivity
  let A := clip G ((r + δ) * q)
  apply (le_of_mul_le_mul_right (a := (n : ℝ) * q) · (mul_pos hn hq))
  change (density G - density A) * ((n : ℝ)*q) ≤ _
  rw [diff_mul A G hn]
  calc _ ≤ 2 * ∑ x, if (r+δ)*q < d G x then d G x else 0 := loss_le G _
       _ ≤ 2 * ∑ x, (1+r/δ) * |z G x - r| * q := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => p x) (by norm_num)
       _ = _ := by rw [← sum_mul, ← mul_sum, dev]; dsimp [r]; field_simp

end Erdos713.BackHigh
