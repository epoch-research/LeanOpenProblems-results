import Submission.Clusters27
import Submission.Assemble27
import Submission.RawEnergy4
import Submission.Primitive
import Submission.Pivots

/-! Bounding the cardinality by a polynomial in the number of distinct primes. -/
namespace Erdos126

private def rawPoly (s : ℕ) : ℕ := (s+2) + ((s+2)*s)*(1+4*(s+2)^2*s)

private lemma primitive_card_bound (A S : Finset ℕ) (hpos : ∀a∈A, 0<a) (hg : A.gcd id = 1)
    (hpr : ∀p∈S, p.Prime) (hs : ∀a∈A,∀b∈A,a≠b → (a+b).primeFactors ⊆ S) :
    A.card ≤ rawPoly S.card := by
  rcases A.eq_empty_or_nonempty with he | hne
  · simp [he]
  let M := A.max' hne
  have hm : M ∈ A := A.max'_mem hne
  have hmpos := hpos M hm
  have hnorm : ∀ p ∈ S, ∃ a ∈ A, ¬p ∣ a := by
    intro p hp
    by_contra! h
    exact (hpr _ hp).not_dvd_one (hg ▸ (Finset.dvd_gcd (s := A) (f := id) h))
  obtain ⟨P,hPA,hP,hcover⟩ := pivot_cover_log A S M hm hpos hpr hnorm hs
  let K := 4*(S.card+2)^2
  have hK : 0 < K := by dsimp [K]; positivity
  let H := Real.log ((2*M : ℕ):ℝ)
  have hH : 0 < H := Real.log_pos (by exact_mod_cast (show 1 < 2*M by omega))
  have hfar : ∀ b ∈ A, b ∉ P → ∃ a ∈ P, ∃ p ∈ S, H ≤ (K:ℝ)*w27 p a b := by
    intro b hb hbP
    obtain ⟨a,ha,hanc⟩ := hcover b hb hbP
    have hapos := hpos a (hPA ha)
    have hab : a ≠ b := by rintro rfl; exact hbP ha
    obtain ⟨p,hp,hw⟩ := far_prime27 hapos (hpos b hb) hab (hs _ (hPA ha) _ hb hab)
    refine ⟨a,ha,p,hp,?_⟩
    have hd : a.gcd b ∣ a+b := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    have hg0 := Nat.gcd_pos_of_pos_left b hapos
    rw [Nat.cast_div hd (by exact_mod_cast hg0.ne')] at hanc
    have hw0 : 0 ≤ w27 p a b := by unfold w27; positivity
    calc
      H ≤ (S.card+2:ℝ)*Real.log (((a+b : ℕ):ℝ)/a.gcd b) := by simpa [H] using hanc
      _ ≤ (S.card+2:ℝ)*(2*S.card*w27 p a b) := by gcongr
      _ = ((S.card+2:ℝ)*(2*S.card)) * w27 p a b := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hw0
        dsimp [K]; push_cast; nlinarith [sq_nonneg (S.card:ℝ), Nat.cast_nonneg (α := ℝ) S.card]
  have habound := assemble27 hH hK w27 hfar (by
    intro a ha p hp B hBA T hT hw
    apply cluster27 (a := a) (p := p) (hpos a (hPA ha)) (fun b hb => hpos b (hBA hb))
      (hpr p hp) hp hT hH.le (fun b hb c hc => hs b (hBA hb) c (hBA hc)) _ hw
    intro q hq
    exact energy4 (hpr q hq) (fun b hb => ⟨hpos b (hBA hb), A.le_max' b (hBA hb)⟩))
  apply habound.trans
  dsimp [rawPoly,K]
  have : P.card ≤ S.card + 2 := by omega
  gcongr

/-- A uniform polynomial estimate, independent of the sizes of the integers in `A`. -/
theorem poly_card_bound (A : Finset ℕ) : A.card ≤ 200*((sumPrimes A).card+1)^5 := by
  have h := sumPrimes_card_reduction primitive_card_bound A
  exact h.trans (poly27 _ _ le_rfl)

end Erdos126
