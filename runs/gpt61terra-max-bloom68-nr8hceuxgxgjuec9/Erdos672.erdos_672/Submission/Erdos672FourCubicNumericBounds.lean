import Submission.Erdos672FourCubicSizeSieve
/-!
# Quantitative bounds for the primitive four-term cubic case

Combining the checked auxiliary-prime quadratic sieve with the exact
square identities shows that any hypothetical cubic root is at least
`81811884`, and the last term of the progression exceeds `860225`.
The bounds apply to every exponent divisible by three.  They are necessary
conditions, not a proof that the remaining cubic case is impossible.
-/
namespace Erdos672FourCubicNumericBounds
open Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicSquareSystem Erdos672FourCubicGlobalReduction
  Erdos672FourCubicQuadraticSieve Erdos672FourCubicSizeSieve
  Erdos672FourCubicExponent
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem mixed_root_size (a b c e d : ℕ) (hd : 0<d)
    (hodd : ¬2∣a*e) (hcop : (a*e).Coprime (b*c))
    (ha3 : ((a*e:ℕ):ZMod 3)=2)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3)
    (hstep : d+3*a^3=2*e^3 ∨ d+2*e^3=3*a^3) :
    81811884 ≤ 6*(a*e)*(b*c) := by
  have hchars := mixed_quotient_characters a b c e hcop h1 h2
  obtain ⟨⟨ha7,_⟩,⟨ha13,_⟩,⟨ha19,_⟩,ha31,ha43,ha61,_,_,_,ha109,ha229⟩ := hchars
  have hA : 2393 ≤ a*e :=
    lower_bound_from_characters (a*e) hodd ha3 (by simpa only [Nat.cast_mul] using ha7)
      (by simpa only [Nat.cast_mul] using ha13) (by simpa only [Nat.cast_mul] using ha19)
      (by simpa only [Nat.cast_mul] using ha31) (by simpa only [Nat.cast_mul] using ha43)
      (by simpa only [Nat.cast_mul] using ha61) (by simpa only [Nat.cast_mul] using ha109)
      (by simpa only [Nat.cast_mul] using ha229)
  have hT := (mixed_square_identities a b c e d h1 h2 hstep).2
  have hratio := fifty_A_lt_twentyone_B (a*e) (b*c) d (by omega) hd hT
  have hB : 5698 ≤ b*c := by omega
  calc
    81811884=6*2393*5698 := by norm_num
    _ ≤ 6*(a*e)*(b*c) := by gcongr

/-- A primitive positive four-term cube product has cube root at least 81811884. -/
theorem cube_product_root_lower_bound {n d q : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) : 81811884 ≤ q := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop (by decide : 3∣3) hp with h | h
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have h2' : n+2*d=c^3 := by simpa using h2
    obtain ⟨hodd,hcopAB,_,_,hA3,_⟩ := increasing_root_structure hcop h0 h1 h2' h3
    have heq1 : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
    have heq2 : 9*a^3+c^3=8*b^3 := by nlinarith only [h0,h1,h2']
    have hstep : d+3*a^3=2*e^3 := by nlinarith only [h0,h3]
    have hh : product4 n d=(6*(a*e)*(b*c))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(a*e)*(b*c) :=
      Nat.pow_left_injective (by decide : (3:ℕ)≠0) (hp.symm.trans hh)
    rw [hq]
    exact mixed_root_size a b c e d hd hodd hcopAB hA3 heq1 heq2 (Or.inl hstep)
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have h1' : n+d=b^3 := by simpa using h1
    obtain ⟨hodd,hcopAB,_,_,hA3,_⟩ := decreasing_root_structure hcop h0 h1' h2 h3
    have heq1 : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
    have heq2 : 9*e^3+b^3=8*c^3 := by nlinarith only [h1',h2,h3]
    have hstep : d+2*a^3=3*e^3 := by nlinarith only [h0,h3]
    have hh : product4 n d=(6*(e*a)*(c*b))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(e*a)*(c*b) :=
      Nat.pow_left_injective (by decide : (3:ℕ)≠0) (hp.symm.trans hh)
    rw [hq]
    exact mixed_root_size e c b a d hd hodd hcopAB hA3 heq1 heq2 (Or.inr hstep)

/-- The same bound applies to every multiple-of-three exponent; the last
term of a hypothetical progression is larger than 860225. -/
theorem multiple_three_root_and_last_bounds {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (hl : 3∣l) (hp : product4 n d=q^l) :
    81811884 ≤ q ∧ 860225 < n+3*d := by
  have hl3 := (product4_multiple_three_exponent_eq_three hn hd hcop hl hp).1
  have hp3 : product4 n d=q^3 := by simpa [hl3] using hp
  have hq := cube_product_root_lower_bound hn hd hcop hp3
  have hprod : product4 n d ≤ (n+3*d)^4 := by
    unfold product4
    calc
      n*(n+d)*(n+2*d)*(n+3*d) ≤ (n+3*d)*(n+3*d)*(n+3*d)*(n+3*d) := by gcongr <;> omega
      _ = (n+3*d)^4 := by ring
  have hqpow : (81811884:ℕ)^3 ≤ q^3 := Nat.pow_le_pow_left hq 3
  have hnum : (860225:ℕ)^4 < (81811884:ℕ)^3 := by norm_num
  refine ⟨hq,?_⟩
  by_contra! hlast
  have hlastpow : (n+3*d)^4 ≤ (860225:ℕ)^4 := Nat.pow_le_pow_left hlast 4
  rw [hp3] at hprod
  omega

/-- Consequently every primitive positive progression with last term at
most 860225 is excluded for all exponents divisible by three. -/
theorem product4_not_multiple_three_of_last_le {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (hl : 3∣l) (hlast : n+3*d ≤ 860225) : product4 n d ≠ q^l := by
  intro hp
  have hh := (multiple_three_root_and_last_bounds hn hd hcop hl hp).2
  omega

#print axioms cube_product_root_lower_bound
#print axioms multiple_three_root_and_last_bounds
#print axioms product4_not_multiple_three_of_last_le
end Erdos672FourCubicNumericBounds
