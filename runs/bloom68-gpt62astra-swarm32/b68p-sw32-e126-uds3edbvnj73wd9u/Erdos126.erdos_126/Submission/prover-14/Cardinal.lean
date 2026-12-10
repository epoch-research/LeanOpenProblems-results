import Submission.Bucket
import Submission.Pivots
import Submission.Primitive

/-! Pivot and residue classes give a polynomial bound in the number of primes. -/
namespace Erdos126

theorem primitive_poly (A S : Finset ℕ) (hpos : ∀ b ∈ A, 0<b) (hg : A.gcd id = 1)
    (hpr : ∀ p ∈ S, Nat.Prime p) (hsm : ∀ a∈A, ∀ b∈A, a≠b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 6 * (S.card+1)^5 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp
  let M := A.max' hne
  have hMA : M ∈ A := A.max'_mem hne
  have hmax : ∀ b∈A, b≤M := fun b hb => A.le_max' b hb
  have hnorm : ∀ p∈S, ∃ b∈A, ¬p∣b := by
    intro p hp
    by_contra! hc
    have hd : p ∣ A.gcd id := Finset.dvd_gcd hc
    rw [hg, Nat.dvd_one] at hd
    exact (hpr p hp).ne_one hd
  obtain ⟨P,hPA,hcP,hcover⟩ := pivot_cover_log A S M hMA hpos hpr hnorm hsm
  let s := S.card
  let D := 2*(s+2)*(s+1)
  let L := Real.log (2*M:ℕ)
  let T := L / D
  have hD : (0:ℝ)<D := by dsimp [D]; positivity
  have hL : 0<L := Real.log_pos (by exact_mod_cast (by have := hpos _ hMA; omega : 1<2*M))
  have hT : 0<T := div_pos hL hD
  have hTD : T * (D:ℝ) = L := div_mul_cancel₀ _ hD.ne'
  let K := 1+s*D
  let B : ℕ × ℕ → Finset ℕ := fun i => A.filter fun b => T ≤ excess i.1 b i.2
  have hcB (i : ℕ × ℕ) (hi : i ∈ P ×ˢ S) : (B i).card ≤ K := by
    rcases i with ⟨a,p⟩
    obtain ⟨ha,hp⟩ := Finset.mem_product.mp hi
    have hBA : B (a,p) ⊆ A := Finset.filter_subset ..
    have hineq := bucket_card (B:=B (a,p)) (S:=S) (M:=M) (a:=a) (p:=p) (T:=T)
      (fun b hb => ⟨hpos _ (hBA hb), hmax _ (hBA hb)⟩) (hpos _ (hPA ha)) hpr
      (fun b hb c hc => hsm _ (hBA hb) _ (hBA hc)) hp hT (fun b hb => (Finset.mem_filter.mp hb).2)
    change ((B (a,p)).card:ℝ)*T ≤ T+s*L at hineq
    have hk : (K:ℝ) = 1+(s:ℝ)*D := by simp [K]
    have hreal : ((B (a,p)).card:ℝ) ≤ K := by
      apply (mul_le_mul_iff_left₀ hT).mp
      rw [hk, ← hTD] at *
      linarith only [hineq]
    exact_mod_cast hreal
  have hsub : A ⊆ P ∪ (P ×ˢ S).biUnion B := by
    intro b hb
    by_cases hbp : b∈P
    · exact Finset.mem_union_left _ hbp
    obtain ⟨a,ha,hfar⟩ := hcover b hb hbp
    have hab : a ≠ b := fun e => hbp (e ▸ ha)
    obtain ⟨p,hp,hbig⟩ := exists_large_excess (hpos _ (hPA ha)) (hpos _ hb) hab (hsm _ (hPA ha) _ hb hab)
    have hposw : 0 ≤ excess a b p := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    have hfar' : L ≤ ((s:ℝ)+2)*Real.log (↑((a+b)/(a.gcd b)):ℝ) := by simpa only [L,s,Nat.cast_mul,Nat.cast_ofNat] using hfar
    have hbweight : T ≤ excess a b p := by
      apply (div_le_iff₀ hD).mpr
      have hu := mul_le_mul_of_nonneg_left hbig (show (0 : ℝ) ≤ (s : ℝ) + 2 by positivity)
      change _ ≤ ((s:ℝ)+2) * (2*s*excess a b p) at hu
      calc L ≤ ((s:ℝ)+2) * (2*s*excess a b p) := hfar'.trans hu
           _ ≤ excess a b p * D := by
             dsimp [D]; push_cast
             nlinarith only [mul_nonneg (show 0 ≤ (s:ℝ)+2 by positivity) hposw]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a,p), Finset.mem_product.mpr ⟨ha,hp⟩,
      Finset.mem_filter.mpr ⟨hb,hbweight⟩⟩)
  have hcard : A.card ≤ P.card + (P ×ˢ S).card*K := by
    calc A.card ≤ (P ∪ (P ×ˢ S).biUnion B).card := Finset.card_le_card hsub
         _ ≤ P.card + ((P ×ˢ S).biUnion B).card := Finset.card_union_le ..
         _ ≤ P.card + ∑ i ∈ P ×ˢ S, (B i).card := Nat.add_le_add_left Finset.card_biUnion_le _
         _ ≤ P.card + ∑ _i ∈ P ×ˢ S, K := Nat.add_le_add_left (Finset.sum_le_sum hcB) _
         _ = _ := by simp
  rw [Finset.card_product] at hcard
  calc A.card ≤ P.card + P.card * s * K := hcard
       _ ≤ (s+1) + (s+1) * s * K := by gcongr
       _ ≤ _ := by dsimp [K,D,s]; ring_nf; omega

lemma all_poly (A : Finset ℕ) : A.card ≤ 7*((sumPrimes A).card+1)^5 := by
  have h := sumPrimes_card_reduction (F:=fun s => 6*(s+1)^5) primitive_poly A
  have hpos : 0 < ((sumPrimes A).card+1)^5 := by positivity
  omega

end Erdos126
