import Submission.Algebra31

/-! Signed prime valuations of a set of pair sums: a diameter bound. -/

open Finset
namespace Erdos126

private theorem ord_log31 {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (n.factorization p : ℝ)*Real.log p ≤ Real.log n := by
  rw [← Real.log_pow]
  apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _)
  exact_mod_cast Nat.le_of_dvd hn (Nat.ordProj_dvd n p)

/-- The range of levels that need to be counted at a prime is controlled by
heights of just two pairs, regardless of the absolute sizes of the entries. -/
private theorem ord_range31 {p x y z : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (((x+y).factorization p - z.factorization p : ℕ) : ℝ) * Real.log p ≤ h31 x y + h31 x z := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have ht := Nat.gcd_pos_of_pos_left z hx
  have hgd : x.gcd y ∣ x+y := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have htd : x.gcd z ∣ x := Nat.gcd_dvd_left ..
  have hh : (x+y).factorization p - z.factorization p ≤
      ((x+y)/(x.gcd y)).factorization p + (x/(x.gcd z)).factorization p := by
    have h1 := ((Nat.factorization_le_iff_dvd hg.ne' hx.ne').mpr (Nat.gcd_dvd_left x y)) p
    have h2 := ((Nat.factorization_le_iff_dvd ht.ne' hz.ne').mpr (Nat.gcd_dvd_right x z)) p
    simp only [Nat.factorization_div hgd, Nat.factorization_div htd, Finsupp.tsub_apply]; omega
  have hu := ord_log31 hp (Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hg)
  have hv := ord_log31 hp (Nat.div_pos (Nat.le_of_dvd hx htd) ht)
  have hw := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr hh) (Real.log_natCast_nonneg p)
  push_cast only [Nat.cast_add,Nat.cast_div_charZero hgd,Nat.cast_div_charZero htd] at hu hv hw
  rw [add_mul] at hw
  unfold h31
  push_cast
  have hlog : Real.log ((x:ℝ)/(x.gcd z : ℝ)) ≤ Real.log (((x:ℝ)+z)/(x.gcd z : ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg z)) (Nat.cast_nonneg _)
  linarith

/-- The number of off-diagonal pairs in opposite residue classes modulo a
positive `m` exceeds the number in matching classes by at most `B.card`. -/
private theorem layer31 (B : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag, ((if m ∣ Nat.dist z.1 z.2 then (1:ℝ) else 0) -
      (if m ∣ z.1+z.2 then 1 else 0)) := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  let f (n : ℕ) : ZMod m := n
  let c (r : ZMod m) : ℝ := (B.filter (f · = r)).card
  let F (z : ℕ × ℕ) := (if f z.2 = f z.1 then (1:ℝ) else 0) - (if f z.2 = -f z.1 then 1 else 0)
  have hcnt (g : ZMod m → ZMod m) : (∑ x∈B, ∑ y∈B, if f y = g (f x) then (1:ℝ) else 0) =
      ∑ r, c r*c (g r) := by
    simp_rw [Finset.sum_boole]
    rw [← B.sum_fiberwise f]; apply Fintype.sum_congr
    intro r
    calc
      _ = ∑ _x ∈ B.filter (f · = r), c (g r) := by
        exact Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
      _ = _ := by simp [c]
  have hc := Finset.sum_le_sum (s:=univ) (fun (r : ZMod m) _ =>
    show 2*(c r*c (-r)) ≤ c r*c r+c (-r)*c (-r) by nlinarith [sq_nonneg (c r-c (-r))])
  have hneg : (∑ r, c (-r)*c (-r)) = ∑ r, c r*c r := Equiv.sum_comp (Equiv.neg _) (fun r => c r*c r)
  rw [← Finset.mul_sum, Finset.sum_add_distrib,hneg] at hc
  have hf : 0 ≤ ∑ z ∈ B ×ˢ B, F z := by
    rw [Finset.sum_product]; simp only [F,Finset.sum_sub_distrib]
    have hid := hcnt id; simp only [id_eq] at hid
    rw [hid,hcnt (fun r => -r)]; linarith
  have hd : ∑ z ∈ B.diag, F z ≤ B.card := by
    rw [Finset.sum_diag]
    calc
      _ ≤ ∑ _x ∈ B, (1:ℝ) := Finset.sum_le_sum fun x _ => by simp [F]; split <;> norm_num
      _ = _ := by simp
  rw [← Finset.diag_union_offDiag, Finset.sum_union B.disjoint_diag_offDiag] at hf
  have hdv (x y : ℕ) : m ∣ Nat.dist x y ↔ f y = f x := by
    dsimp [f]; rw [ZMod.natCast_eq_natCast_iff]
    rcases le_total x y with h|h
    · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h]; exact Nat.ModEq.comm
    · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
  have hsv (x y : ℕ) : m ∣ x+y ↔ f y = -f x := by
    dsimp [f]; rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,add_comm,eq_neg_iff_add_eq_zero]
  simp only [hdv, hsv]; change _ ≤ ∑ z ∈ B.offDiag, F z
  linarith

private theorem sum_layer31 (p lo hi n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    (∑ k ∈ Ioc lo hi, if p^k ∣ n then (1 : ℝ) else 0) = ((min hi (n.factorization p) - lo : ℕ) : ℝ) := by
  rw [Finset.sum_boole]
  have he : ((Ioc lo hi).filter (fun k => p^k ∣ n)) = Ioc lo (min hi (n.factorization p)) := by
    ext k; simp [Finset.mem_Ioc, hp.pow_dvd_iff_le_factorization hn, and_assoc]
  rw [he,Nat.card_Ioc]

/-- Summing `layer31` over the relevant valuation window. -/
private theorem window31 (B : Finset ℕ) (p lo hi : ℕ) (hp : p.Prime)
    (hl : ∀x∈B, p^lo ∣ x) (hu : ∀z∈B.offDiag, (z.1+z.2).factorization p ≤ hi) :
    -(B.card : ℝ) * ((hi-lo : ℕ) : ℝ) ≤ ∑ z ∈ B.offDiag,
      (((Nat.dist z.1 z.2).factorization p : ℝ) - (z.1+z.2).factorization p) := by
  have h := Finset.sum_le_sum (s:=Ioc lo hi) (fun k _ => layer31 B (p^k) (pow_pos hp.pos _))
  rw [Finset.sum_comm] at h
  have h' : -(B.card:ℝ)*((hi-lo:ℕ):ℝ) ≤ ∑ z ∈ B.offDiag, ∑ k ∈ Ioc lo hi,
      ((if p^k ∣ Nat.dist z.1 z.2 then (1:ℝ) else 0) - (if p^k ∣ z.1+z.2 then 1 else 0)) := by
    simpa only [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm] using h
  refine h'.trans (Finset.sum_le_sum fun ⟨a,b⟩ hz => ?_)
  obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hz
  have hs : a+b ≠ 0 := by omega
  have hd := (Nat.dist_pos_of_ne hab).ne'
  have hdl : p^lo ∣ Nat.dist a b := by
    rcases le_total a b with h|h
    · rw [Nat.dist_eq_sub_of_le h]; exact Nat.dvd_sub (hl _ hb) (hl _ ha)
    · rw [Nat.dist_eq_sub_of_le_right h]; exact Nat.dvd_sub (hl _ ha) (hl _ hb)
  have hdv := (hp.pow_dvd_iff_le_factorization hd).mp hdl
  have hsv := (hp.pow_dvd_iff_le_factorization hs).mp (dvd_add (hl _ ha) (hl _ hb))
  have hm : (a+b).factorization p ≤ hi := hu _ hz
  simp only [Finset.sum_sub_distrib, sum_layer31 _ _ _ _ hp hd, sum_layer31 _ _ _ _ hp hs, min_eq_right hm]
  have hh : min hi ((Nat.dist a b).factorization p) - lo ≤ (Nat.dist a b).factorization p - lo :=
    Nat.sub_le_sub_right (min_le_right _ _) _
  rw [Nat.cast_sub hsv]; have hhr := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_sub hdv] at hhr; linarith

noncomputable abbrev pE31 (p : ℕ) (z : ℕ×ℕ) : ℝ :=
  (((Nat.dist z.1 z.2).factorization p : ℝ) - (z.1+z.2).factorization p) * Real.log p

/-- The single-prime energy may only be negative by an amount linear in
cardinality, as opposed to the quadratic number of pairs. -/
theorem prime_energy31 {p : ℕ} {D : ℝ} {B : Finset ℕ} (hp : p.Prime) (hD : 0 ≤ D)
    (hpos : ∀ x ∈ B, 0 < x) (hbd : ∀a∈B,∀b∈B,h31 a b ≤ D) :
    -(B.card : ℝ)*(2*D) ≤ ∑ z ∈ B.offDiag, pE31 p z := by
  classical
  by_cases hn : B.offDiag.Nonempty
  · obtain ⟨⟨x,y⟩,hm,hmax⟩ := B.offDiag.exists_max_image (fun z => (z.1+z.2).factorization p) hn
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hm
    obtain ⟨v,hv,hmin⟩ := B.exists_min_image (fun z => z.factorization p) ⟨x,hx⟩
    have hh := ord_range31 hp (hpos _ hx) (hpos _ hy) (hpos _ hv)
    have hh' : ((((x+y).factorization p-v.factorization p : ℕ) : ℝ) * Real.log p) ≤ 2*D := by
      linarith only [hh,hbd _ hx _ hy,hbd _ hx _ hv]
    have hw := window31 B p (v.factorization p) ((x+y).factorization p) hp
      (fun z hz => (hp.pow_dvd_iff_le_factorization (hpos _ hz).ne').mpr (hmin _ hz)) hmax
    have hw' := mul_le_mul_of_nonneg_right hw (Real.log_natCast_nonneg p)
    rw [Finset.sum_mul] at hw'
    have hg := mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg B.card)
    unfold pE31; linarith only [hw', hg]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (by simpa using (Nat.cast_nonneg B.card : (0:ℝ) ≤ B.card)) (by linarith)

end Erdos126
