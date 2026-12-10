import Submission.IterStep

/-! Denominator descent and the conditional reduction for Erdős 571. -/
namespace E571
open Filter Asymptotics SimpleGraph

namespace Iter

/-- `L = (q-1)/p = ceil(q/p)-1`, `k=L-1`. The predecessor is `t/p`, where
`t/p = k+2-q/p`. This integer version needs no reduced-fraction hypothesis. -/
private lemma predecessor {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∃ k t : ℕ, t < p ∧ (k+2)*p = q+t := by
  let L := (q-1)/p
  let r := (q-1)%p
  have hL : 0 < L := Nat.div_pos (by omega) hp
  have hr : r < p := Nat.mod_lt _ hp
  have he : r + L*p = q-1 := by simpa only [r,L,mul_comm] using Nat.mod_add_div (q-1) p
  refine ⟨L-1,p-1-r,by omega,?_⟩
  rw [show L-1+2 = L+1 by omega,add_mul,one_mul]; omega

/-- Every fraction in `[0,1)` is generated from the star exponent by the transfer
maps. The recursive call uses denominator `p`, strictly smaller than `q`. -/
lemma fractionWitness (hu : Transfer) (q p : ℕ) (hpq : p < q) : ∃ A : Atom, Witness A ((p:ℝ)/q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hp : p = 0
    · exact ⟨seed,by simpa [hp] using seedWitness⟩
    obtain ⟨k,t,ht,he⟩ := predecessor (Nat.pos_of_ne_zero hp) hpq
    obtain ⟨A,w⟩ := ih p hpq t ht
    have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
    have hmul : ((k:ℝ)+2)*p = q+t := by exact_mod_cast he
    have hden : (k:ℝ)+2-(t:ℝ)/p = (q:ℝ)/p := by field_simp; linarith only [hmul]
    exact ⟨step A k,by simpa only [hden,div_div_eq_mul_div,one_mul] using stepWitness hu w k⟩

lemma rationalWitness (hu : Transfer) (y : ℚ) (hy₀ : 0 ≤ y) (hy : y < 1) :
    ∃ A : Atom, Witness A (y:ℝ) := by
  have hn : (y.num.toNat : ℝ) = y.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hy₀)
  have hf : (y.num.toNat:ℝ)/y.den = y := by rw [hn,Rat.cast_def]
  have hd : 0 < (y.den:ℝ) := by exact_mod_cast y.den_pos
  have hlt : (y.num.toNat:ℝ)/y.den < 1 := hf.trans_lt (by exact_mod_cast hy)
  rw [← hf]
  exact fractionWitness hu y.den y.num.toNat (by exact_mod_cast (div_lt_one hd).mp hlt)

end Iter

/-- Conditional reduction: transfer gives the upper estimate at every positive power,
and algebraic lower supplies a *single* positive power at which the estimates match. -/
theorem of_transfer_lower (hu : Transfer) (hl : AlgebraicLower) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta Filter.atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα₀ hα
  let y := α-1
  obtain ⟨A,w⟩ := Iter.rationalWitness hu y (by dsimp [y]; linarith) (by dsimp [y]; linarith)
  obtain ⟨p,hp,hlo⟩ := hl A w.apos w.ab
  rw [← w.rate] at hlo
  let J := A.graph p
  let e := Fintype.equivFin (A.PV p)
  let G := J.map e
  let iso : J ≃g G := Iso.map e J
  refine ⟨_,G,Colorable.of_hom iso.symm.toHom (Iter.power_bipartite A p),?_⟩
  have he (n : ℕ) : extremalNumber n G = extremalNumber n J := extremalNumber_congr_right iso.symm
  have hrate : (α:ℝ) = 1+(y:ℝ) := by simp only [y,Rat.cast_sub,Rat.cast_one]; ring
  simp only [he,hrate]
  exact ⟨w.upper p hp,hlo⟩

end E571
