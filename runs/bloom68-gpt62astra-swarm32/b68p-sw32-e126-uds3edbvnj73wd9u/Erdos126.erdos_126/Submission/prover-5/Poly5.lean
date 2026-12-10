import Submission.Energy21
import Submission.Height1
import Submission.Opp20
import Submission.Range11
import Submission.Collect5

/-! The projective diameter controls each valuation window, and an opposite class
at one of two diametral anchors covers each member. -/

namespace Erdos126.Collect5

private theorem bound_energy {B : Finset ℕ} {p : ℕ} {D : ℝ} (hp : p.Prime)
    (hD : Real.log 2 ≤ D) (hpos : ∀ a ∈ B, 0 < a)
    (hdiam : ∀ a ∈ B, ∀ b ∈ B, height1 a b ≤ D) :
    -(B.card : ℝ) * (3*D) ≤ ∑ z ∈ B.offDiag, W p z.1 z.2 := by
  rcases B.offDiag.eq_empty_or_nonempty with h|h
  · rw [h, Finset.sum_empty]
    have hD' : 0 ≤ D := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hD
    exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  · obtain ⟨⟨x,y⟩,hxy,hmax⟩ := B.offDiag.exists_max_image (fun z : ℕ×ℕ => (z.1+z.2).factorization p) h
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
    obtain ⟨z,hz,hmin⟩ := B.exists_min_image (fun a => a.factorization p) ⟨x,hx⟩
    have h' := energy_window21 B p (z.factorization p) ((x+y).factorization p) hp
      (fun a ha => (hp.pow_dvd_iff_le_factorization (hpos _ ha).ne').mpr (hmin _ ha)) hmax
    have h'' := mul_le_mul_of_nonneg_right h' (Real.log_natCast_nonneg p)
    rw [Finset.sum_mul, mul_assoc] at h''
    refine le_trans (mul_le_mul_of_nonpos_left ?_ (by simp)) h''
    have h1 := ordRange11 hp (hpos _ hx) (hpos _ hy) (hpos _ hz)
    change _ ≤ Real.log 2 + height1 x y + height1 x z at h1
    linarith [hdiam x hx y hy, hdiam x hx z hz]

theorem card_poly_pos {A S : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hpr : ∀ p ∈ S, p.Prime)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) : A.card ≤ 50*(S.card+1)^3 := by
  by_cases hsz : 2 ≤ A.card
  · obtain ⟨u,hu,v,hv,hD,hmax,hanc⟩ := height1_anchors hpos hsz
    let D := height1 u v
    let P : Finset ℕ := {u,v}
    have hPA : P ⊆ A := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact hu
      · simpa only [Finset.mem_singleton.mp h] using hv
    apply cover (D := D) ((Real.log_pos (by norm_num : (1 : ℝ)<2)).trans_le hD) hpos hpr hPA Finset.card_le_two
    · intro b hb
      obtain ⟨a,ha,hab,hfar⟩ := hanc b hb
      have haA := hPA ha
      obtain ⟨p,hp,hl⟩ := largeOpp20 (hpos _ haA) (hpos _ hb) hab (hS _ haA _ hb hab)
      have hg := Nat.gcd_pos_of_pos_left b (hpos _ haA)
      have hg' : a.gcd b ∣ a+b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      have h' : height1 a b ≤ Real.log (((a+b)/a.gcd b : ℕ) : ℝ) := by
        rw [height1, Nat.cast_div_charZero hg', Nat.cast_add]
        apply Real.log_le_log (div_pos (Nat.cast_pos.mpr ((hpos _ haA).trans_le (le_max_left ..))) (Nat.cast_pos.mpr hg))
        exact div_le_div_of_nonneg_right (by exact_mod_cast (show max a b ≤ a+b by omega)) (Nat.cast_nonneg _)
      refine ⟨a,ha,p,hp,?_⟩
      have hn : 0 ≤ (S.card:ℝ) * V p a b := by unfold V; positivity
      dsimp only [V] at hn ⊢
      dsimp only [D]
      linarith
    · intro b hb c hc hbc
      exact (dist_sum_strict20 (hpos _ hb) (hpos _ hc) hbc (hS _ hb _ hc hbc)).le
    · intro B hB q hq
      exact bound_energy (hpr _ hq) hD (fun a ha => hpos _ (hB ha)) (fun a ha b hb => hmax _ (hB ha) _ (hB hb))
  · have : 0 < (S.card+1)^3 := by positivity
    omega

theorem card_poly (A : Finset ℕ) : A.card ≤ 51*(((∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card)+1)^3 := by
  let M := ∏ z ∈ A.offDiag, (z.1+z.2)
  let S := M.primeFactors
  let B := A.erase 0
  have hM : M ≠ 0 := by
    unfold M
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    have h := (Finset.mem_offDiag.mp hz).2.2
    omega
  have hpos : ∀ b ∈ B, 0 < b := fun b hb => Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
  have hS : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ S := by
    intro a ha b hb hne
    apply Nat.primeFactors_mono _ hM
    exact Finset.dvd_prod_of_mem (fun z : ℕ×ℕ => z.1+z.2)
      ((Finset.mem_offDiag (x := (a,b))).mpr ⟨(Finset.mem_erase.mp ha).2,(Finset.mem_erase.mp hb).2,hne⟩)
  have hB := card_poly_pos hpos (S := S) (fun _ => Nat.prime_of_mem_primeFactors) hS
  have hz : A.card ≤ B.card + 1 := by
    by_cases h : 0 ∈ A
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [B, Finset.erase_eq_of_notMem h]
  change A.card ≤ 51*(S.card+1)^3
  have : 0 < (S.card+1)^3 := by positivity
  omega

end Erdos126.Collect5
