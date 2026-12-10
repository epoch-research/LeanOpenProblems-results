import Submission.RawEnergy4
import Submission.Arith10
import Submission.Support4
import Submission.Buckets4

/-!
# Counting the vertices of a restricted-sum clique
-/
namespace Erdos126

private theorem primitive_poly4 (A S : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hg : A.gcd id = 1)
    (hpr : ∀ p ∈ S, p.Prime)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    (A.card : ℝ) ≤ 6 * ((S.card : ℝ) + 1)^5 := by
  classical
  obtain hA| hA := A.eq_empty_or_nonempty
  · simp [hA]; positivity
  let M := A.max' hA
  have hM : M ∈ A := A.max'_mem _
  have hmA : ∀ x ∈ A, x ≤ M := fun x hx => A.le_max' x hx
  have hn : ∀ p ∈ S, ∃ a ∈ A, ¬p ∣ a := by
    intro p hp
    by_contra! h
    have hd : p ∣ A.gcd id := Finset.dvd_gcd (fun a ha => h a ha)
    rw [hg] at hd
    exact (hpr p hp).not_dvd_one hd
  obtain ⟨P, hPA, hpc, hcov⟩ := pivot_cover_log A S M hM hpos hpr hn hs
  let L := Real.log (2*M : ℕ)
  have hL : 0 < L := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 2*M by have := hpos M hM; omega)
  let den : ℝ := 2 * ((S.card:ℝ)+1) * (S.card+2:ℝ)
  let T : ℝ := L / den
  have hden : 0 < den := by dsimp [den]; positivity
  have hT : 0 < T := div_pos hL hden
  let w (p a b : ℕ) : ℝ := (((a+b).factorization p - (2*a).factorization p : ℕ):ℝ) * Real.log p
  let K (xy : ℕ × ℕ) (p : ℕ) : ℝ := (((Nat.dist xy.1 xy.2).factorization p : ℝ) -
    ((xy.1 + xy.2).factorization p : ℝ)) * Real.log p
  have hcover (b) (hb : b ∈ A) (hb' : b ∉ P) : ∃ a ∈ P, ∃ p ∈ S, T ≤ w p a b := by
    obtain ⟨a,ha,hh⟩ := hcov b hb hb'
    obtain ⟨p,hp,hbig⟩ := large_excess_prime10 (hpos _ (hPA ha)) (hpos _ hb)
      (show a ≠ b by rintro rfl; exact hb' ha) (hs _ (hPA ha) _ hb (by rintro rfl; exact hb' ha))
    have hh' : L ≤ (S.card + 2:ℝ)*Real.log (↑((a+b)/(a.gcd b)):ℝ) := by
      simpa only [L,Nat.cast_mul,Nat.cast_ofNat] using hh
    refine ⟨a,ha,p,hp,(div_le_iff₀ hden).mpr ?_⟩
    have hw : 0 ≤ w p a b := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    change Real.log (↑((a+b)/(a.gcd b)):ℝ) ≤ 2 * (S.card : ℝ) * w p a b at hbig
    apply hh'.trans
    calc _ ≤ (S.card + 2:ℝ) * (2*S.card*w p a b) := mul_le_mul_of_nonneg_left hbig (by positivity)
         _ ≤ w p a b * den := by dsimp [den]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) hw]
  have hcell (a) (ha : a ∈ P) (p) (hp : p ∈ S) (B : Finset ℕ) (hBA : B ⊆ A)
      (hw : ∀ b ∈ B, T ≤ w p a b) :
      (B.card : ℝ) * T ≤ T + S.card * L := by
    apply aggregate_bucket6 K hp hL.le hT.le
    · intro xy hxy
      obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
      exact (signed_weight_neg10 (hpos _ (hBA hx)) (hpos _ (hBA hy)) hne
        (hs _ (hBA hx) _ (hBA hy) hne)).le
    · intro xy hxy
      obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
      exact opp_trans31 (hpr p hp) (hpos _ (hPA ha)) (hpos _ (hBA hx)) hne hT (hw _ hx) (hw _ hy)
    · exact fun q hq _ => energy4 (hpr _ hq) (fun b hb => ⟨hpos _ (hBA hb), hmA b (hBA hb)⟩)
  have htotal := raw_star_cover24 hT.le hcover hcell
  have hLT : den * T = L := mul_div_cancel₀ L (ne_of_gt hden)
  rw [← hLT] at htotal
  have hnum : (A.card:ℝ) ≤ P.card + P.card * S.card * (1 + S.card * den) := by
    apply (mul_le_mul_iff_of_pos_right hT).mp
    exact htotal.trans_eq (by ring)
  calc
    _ ≤ (S.card + 1:ℝ) + (S.card + 1:ℝ) * S.card * (1 + S.card * den) := hnum.trans (by gcongr <;> exact_mod_cast hpc)
    _ ≤ _ := by
      dsimp [den]
      apply sub_nonneg.mp
      ring_nf
      positivity

theorem polynomial4 (A : Finset ℕ) : (A.card : ℝ) ≤ 7 * (((sumPrimes A).card : ℝ)+1)^5 := by
  have hpr : 1 ≤ (((sumPrimes A).card : ℝ)+1)^5 := by
    apply one_le_pow₀; linarith [Nat.cast_nonneg (α:=ℝ) (sumPrimes A).card]
  by_cases hA : 2 ≤ A.card
  · obtain ⟨B,hc,hp,hg,hs⟩ := exists_primitive_for_sumPrimes A hA
    have hh := primitive_poly4 B _ hp hg (fun _ h => prime_mem_sumPrimes h) hs
    have hc' : (A.card : ℝ) ≤ B.card + 1 := by exact_mod_cast hc
    linarith
  · have h : (A.card : ℝ) ≤ 1 := by exact_mod_cast (show A.card ≤ 1 by omega)
    linarith

end Erdos126
