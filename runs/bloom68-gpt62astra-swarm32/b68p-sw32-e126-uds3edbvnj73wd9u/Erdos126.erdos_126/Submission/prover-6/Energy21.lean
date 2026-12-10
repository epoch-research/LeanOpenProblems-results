import FormalConjecturesUtil

/-!
# A valuation-window estimate for pairs of integers

Over a full Cartesian square the number of pairs with opposite labels in an
involution is at most the number with identical labels. On deleting the
diagonal one incurs a loss bounded by the cardinality of the vertex set.
Summing over prime power moduli gives the valuation-window estimate.
-/

open Finset
namespace Erdos126

private theorem indic_sum21 {α γ : Type*} [Fintype γ] [DecidableEq γ]
    (s : Finset α) (f : α → γ) (g : γ → γ) :
    (∑ x ∈ s, ∑ y ∈ s, if f y = g (f x) then (1 : ℝ) else 0) =
    ∑ r, ((s.filter (f · = r)).card : ℝ) * (s.filter (f · = g r)).card := by
  classical
  simp_rw [Finset.sum_boole]
  rw [← s.sum_fiberwise f]
  refine Fintype.sum_congr _ _ fun r => ?_
  calc
    (∑ x ∈ s with f x = r, ((s.filter (f · = g (f x))).card : ℝ)) =
        ∑ _x ∈ s with f _x = r, ((s.filter (f · = g r)).card : ℝ) := by
      exact Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = _ := by simp

theorem label_energy21 {α γ : Type*} [Fintype γ] [InvolutiveNeg γ] [DecidableEq γ]
    (B : Finset α) (f : α → γ) :
    -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag,
      ((if f z.2 = f z.1 then (1 : ℝ) else 0) -
       (if f z.2 = -f z.1 then 1 else 0)) := by
  classical
  let c : γ → ℝ := fun r => ((B.filter (f · = r)).card : ℝ)
  have hc : ∑ r, c r * c (-r) ≤ ∑ r, c r * c r := by
    have h := Finset.sum_le_sum (s := univ) (fun (r : γ) _ =>
      show 2*(c r*c (-r)) ≤ c r*c r + c (-r)*c (-r) by nlinarith [sq_nonneg (c r - c (-r))])
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    have hneg : (∑ r, c (-r)*c (-r)) = ∑ r, c r*c r :=
      Equiv.sum_comp (Equiv.neg γ) (fun r => c r*c r)
    rw [hneg] at h
    linarith
  let F (z : α × α) := (if f z.2 = f z.1 then (1 : ℝ) else 0) -
    (if f z.2 = -f z.1 then 1 else 0)
  have hf : 0 ≤ ∑ z ∈ B ×ˢ B, F z := by
    rw [Finset.sum_product]
    simp only [F, Finset.sum_sub_distrib]
    have h1 := indic_sum21 B f id
    simp only [id_eq] at h1
    rw [h1, indic_sum21 B f (fun r => -r)]
    exact sub_nonneg.mpr hc
  have hd : ∑ z ∈ B.diag, F z ≤ B.card := by
    rw [Finset.sum_diag]
    calc
      _ ≤ ∑ _x ∈ B, (1:ℝ) := Finset.sum_le_sum fun x _ => by
        change (if f x = f x then (1:ℝ) else 0) - (if f x = -f x then 1 else 0) ≤ 1
        rw [if_pos rfl]; split <;> norm_num
      _ = _ := by simp
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)] at hf
  change _ ≤ ∑ z ∈ B.offDiag, F z
  linarith

private theorem dvd_dist_iff21 (m x y : ℕ) :
    m ∣ Nat.dist x y ↔ (y : ZMod m) = (x : ZMod m) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h]; exact Nat.ModEq.comm
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]

private theorem dvd_sum_iff21 (m x y : ℕ) :
    m ∣ x+y ↔ (y : ZMod m) = -(x : ZMod m) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, eq_neg_iff_add_eq_zero]

private theorem pair_layer21 (B : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    -(B.card:ℝ) ≤ ∑ z ∈ B.offDiag,
      ((if m ∣ Nat.dist z.1 z.2 then (1 : ℝ) else 0) - (if m ∣ z.1+z.2 then 1 else 0)) := by
  let : NeZero m := ⟨hm.ne'⟩
  simpa only [dvd_dist_iff21, dvd_sum_iff21] using label_energy21 B (fun x : ℕ => (x : ZMod m))

private theorem sum_layer21 (p lo hi n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    (∑ k ∈ Ioc lo hi, if p^k ∣ n then (1 : ℝ) else 0) = ((min hi (n.factorization p) - lo : ℕ) : ℝ) := by
  rw [Finset.sum_boole]
  have : ((Ioc lo hi).filter (fun k => p^k ∣ n)) = Ioc lo (min hi (n.factorization p)) := by
    ext k; simp [Finset.mem_Ioc, hp.pow_dvd_iff_le_factorization hn, and_assoc]
  rw [this, Nat.card_Ioc]

/-- Per-prime off-diagonal energy in a range of exponents. The lower cutoff
holds for every element of the set and the upper need only hold for its sums. -/
theorem energy_window21 (B : Finset ℕ) (p lo hi : ℕ) (hp : p.Prime)
    (hl : ∀ x ∈ B, p^lo ∣ x)
    (hu : ∀ z ∈ B.offDiag, (z.1 + z.2).factorization p ≤ hi) :
    -(B.card : ℝ) * ((hi - lo : ℕ) : ℝ) ≤ ∑ z ∈ B.offDiag,
      (((Nat.dist z.1 z.2).factorization p : ℝ) - ((z.1 + z.2).factorization p : ℝ)) := by
  have h := Finset.sum_le_sum (s := Ioc lo hi) (fun k _ => pair_layer21 B (p^k) (pow_pos hp.pos _))
  rw [Finset.sum_comm] at h
  have h' : -(B.card : ℝ) * ((hi-lo : ℕ) : ℝ) ≤ ∑ z ∈ B.offDiag, ∑ k ∈ Ioc lo hi,
      ((if p^k ∣ Nat.dist z.1 z.2 then (1:ℝ) else 0) - (if p^k ∣ z.1+z.2 then 1 else 0)) := by
    simpa only [sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_comm] using h
  refine h'.trans <| Finset.sum_le_sum fun z hz => ?_
  obtain ⟨a,b⟩ := z
  obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hz
  have hsum : a+b ≠ 0 := by omega
  have hdiff : Nat.dist a b ≠ 0 := fun h => hab (Nat.eq_of_dist_eq_zero h)
  have hdl : p^lo ∣ Nat.dist a b := by
    rcases le_total a b with h|h
    · rw [Nat.dist_eq_sub_of_le h]; exact Nat.dvd_sub (hl _ hb) (hl _ ha)
    · rw [Nat.dist_eq_sub_of_le_right h]; exact Nat.dvd_sub (hl _ ha) (hl _ hb)
  have ldiff := (hp.pow_dvd_iff_le_factorization hdiff).mp hdl
  have lsum := (hp.pow_dvd_iff_le_factorization hsum).mp (dvd_add (hl _ ha) (hl _ hb))
  have hsu := hu _ hz
  change (a+b).factorization p ≤ hi at hsu
  simp only [Finset.sum_sub_distrib, sum_layer21 _ _ _ _ hp hdiff, sum_layer21 _ _ _ _ hp hsum,
    min_eq_right hsu]
  have h' : min hi ((Nat.dist a b).factorization p) - lo ≤ (Nat.dist a b).factorization p - lo :=
    Nat.sub_le_sub_right (min_le_right _ _) _
  rw [Nat.cast_sub lsum]
  have h'' := (Nat.cast_le (α := ℝ)).mpr h'
  rw [Nat.cast_sub ldiff] at h''
  linarith

end Erdos126
