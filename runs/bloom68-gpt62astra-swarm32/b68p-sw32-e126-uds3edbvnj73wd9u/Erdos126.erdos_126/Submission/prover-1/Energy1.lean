import Submission.Row1

/-! # Single-prime control of signed energy by deleting maximally opposite pairs -/

namespace Erdos126

private lemma minvals_le_dist1 {p a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hne : b ≠ c) :
    min ((a+b).factorization p) ((a+c).factorization p) ≤ (Nat.dist b c).factorization p := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
  have hb : p^k ∣ a+b := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _)
  have hc : p^k ∣ a+c := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _)
  rcases le_total b c with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hc hb
  · rw [Nat.dist_eq_sub_of_le_right h]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hb hc

private lemma sum_offDiag_insert1 (W : ℕ → ℕ → ℝ) (hcom : ∀ a b, W a b = W b a)
    {B : Finset ℕ} {x : ℕ} (hn : x ∉ B) :
    ∑ u ∈ (insert x B).offDiag, W u.1 u.2 = (∑ u ∈ B.offDiag, W u.1 u.2) + 2 * ∑ z ∈ B, W x z := by
  classical
  rw [Finset.offDiag_insert hn, Finset.sum_union (by grind [Finset.disjoint_left]),
    Finset.sum_union (by grind [Finset.disjoint_left])]
  simp only [Finset.sum_product, Finset.sum_singleton]
  simp_rw [hcom _ x]; ring

private theorem deletion1 {p : ℕ} (hp : p.Prime) (B : Finset ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hpos : ∀ b ∈ B, 0 < b) (hcap : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → opp1 x y p ≤ L) :
    -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag, step1 z p := by
  classical
  let W := fun a b => step1 (a,b) p
  have hcomm : ∀ a b, W a b = W b a := fun a b => by simp [W, step1, Nat.dist_comm a b, add_comm a b]
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : B.offDiag.Nonempty
    · obtain ⟨⟨x,y⟩, hxy, hmax⟩ := B.offDiag.exists_max_image (fun z => (z.1+z.2).factorization p) he
      obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
      let C := (B.erase x).erase y
      have hCx : x ∉ C := by simp [C]
      have hCy : y ∉ C := by simp [C]
      have hCB : C ⊆ B := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have hCBl : C ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hCB,fun h => hCx (h ▸ hx)⟩
      have hxYC : x ∉ insert y C := by simp [hne,hCx]
      have heq : insert x (insert y C) = B := by
        dsimp [C]; rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm,hy⟩), Finset.insert_erase hx]
      have ihC := ih C hCBl (fun z hz => hpos z (hCB hz))
        (fun z hz w hw hzw => hcap z (hCB hz) w (hCB hw) hzw)
      have hl := Real.log_natCast_nonneg p
      have hmut : -L ≤ W x y := by
        have hm : min ((2*x).factorization p) ((x+y).factorization p) ≤ (Nat.dist x y).factorization p := by
          simpa only [two_mul] using minvals_le_dist1 (a := x) hp (hpos x hx) hne
        have ht : ((x+y).factorization p : ℝ) ≤
            (((x+y).factorization p - (2*x).factorization p : ℕ) : ℝ) + (Nat.dist x y).factorization p := by
          exact_mod_cast (show (x+y).factorization p ≤ _ from by omega)
        have hw := hcap x hx y hy hne
        dsimp [opp1] at hw
        dsimp [W,step1]; nlinarith [mul_nonneg (sub_nonneg.mpr ht) hl]
      have hcross (z : ℕ) (hz : z ∈ C) : 0 ≤ W x z + W y z := by
        have hxz : x ≠ z := by rintro rfl; exact hCx hz
        have hyz : y ≠ z := by rintro rfl; exact hCy hz
        have hxzm := hmax (x,z) (Finset.mem_offDiag.mpr ⟨hx,hCB hz,hxz⟩)
        have hyzm := hmax (y,z) (Finset.mem_offDiag.mpr ⟨hy,hCB hz,hyz⟩)
        change (x+z).factorization p ≤ (x+y).factorization p at hxzm
        change (y+z).factorization p ≤ (x+y).factorization p at hyzm
        have hm₁ : (y+z).factorization p ≤ (Nat.dist x z).factorization p := by
          have h := minvals_le_dist1 (a := y) hp (hpos y hy) hxz
          rwa [add_comm y x, min_eq_right hyzm] at h
        have hm₂ : (x+z).factorization p ≤ (Nat.dist y z).factorization p := by
          have h := minvals_le_dist1 (a := x) hp (hpos x hx) hyz
          rwa [min_eq_right hxzm] at h
        dsimp [W,step1]; rw [← add_mul]; apply mul_nonneg _ hl
        have h₁ := (Nat.cast_le (α := ℝ)).mpr hm₁
        have h₂ := (Nat.cast_le (α := ℝ)).mpr hm₂
        linarith
      have hsum := Finset.sum_nonneg hcross
      rw [Finset.sum_add_distrib] at hsum
      change -(B.card:ℝ)*L ≤ ∑ z ∈ B.offDiag, W z.1 z.2
      change -(C.card:ℝ)*L ≤ ∑ z ∈ C.offDiag, W z.1 z.2 at ihC
      rw [← heq, sum_offDiag_insert1 W hcomm hxYC, sum_offDiag_insert1 W hcomm hCy,
        Finset.sum_insert hCy, Finset.card_insert_of_notMem hxYC, Finset.card_insert_of_notMem hCy]
      push_cast; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hL

private theorem opp1_cap {a b p : ℕ} (hp : p.Prime) (ha : 0 < a) :
    opp1 a b p ≤ Real.log 2 + height1 a b := by
  let g := a.gcd b
  let z := a+b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hz : 0 < z := by dsimp [z]; omega
  have hd : g ∣ z := Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hd' : g ∣ 2*a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  have hp0 : 0 < z/g := Nat.div_pos (Nat.le_of_dvd hz hd) hg
  have ht : z.factorization p - (2*a).factorization p ≤ (z/g).factorization p := by
    have h := ((Nat.factorization_le_iff_dvd hg.ne' (by positivity)).mpr hd') p
    simp only [Nat.factorization_div hd,Finsupp.tsub_apply]
    omega
  have he : ((z/g).factorization p : ℝ)*Real.log p ≤ Real.log (z/g : ℕ) := by
    rw [← Real.log_pow]; apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _)
    exact_mod_cast Nat.le_of_dvd hp0 (Nat.ordProj_dvd _ _)
  calc
    opp1 a b p ≤ ((z/g).factorization p : ℝ)*Real.log p :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (Real.log_natCast_nonneg _)
    _ ≤ Real.log (z/g : ℕ) := he
    _ ≤ _ := by
      have hm : 0 < max a b := ha.trans_le (le_max_left ..)
      have hm' : 0 < (max a b : ℕ) / (g:ℝ) := by positivity
      unfold height1
      rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hm'.ne', ← mul_div_assoc, Nat.cast_div_charZero hd]
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (show z ≤ 2*max a b by dsimp [z]; omega)

/-- Uniform diameter-dependent lower bound for the off-diagonal signed energy. -/
theorem energy1 {B : Finset ℕ} {q : ℕ} {D : ℝ} (hq : q.Prime) (hD : Real.log 2 ≤ D)
    (hpos : ∀ x ∈ B, 0 < x) (hd : ∀ x ∈ B, ∀ y ∈ B, height1 x y ≤ D) :
    -(B.card:ℝ) * (3*D) ≤ ∑ z ∈ B.offDiag, step1 z q := by
  have h0 : 0 ≤ D := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hD
  apply deletion1 hq B (by positivity) hpos
  intro x hx y hy _
  linarith only [opp1_cap (b := y) hq (hpos x hx),hd x hx y hy,hD,h0]

end Erdos126
