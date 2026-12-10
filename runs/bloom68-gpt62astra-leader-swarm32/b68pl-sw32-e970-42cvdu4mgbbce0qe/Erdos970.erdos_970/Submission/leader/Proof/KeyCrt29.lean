import Submission.Proof.HostFreeze29
import Submission.Proof.L23

/-! Arithmetic support and unit facts for the actual high/low occupied cells.
The nonmatching and matching portions use *all* multiplicities of both parents. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.KeyCrt29
open Finset HostFreeze29
open scoped Classical
noncomputable section

/-- Any legal unary cofactor (without the size slab) is positive,
matched, and has every prime divisor in the query set. -/
theorem rest_on {C : Palette} {D : Arm} {P : Finset ℕ} (hD : D.allowed ⊆ (P : Set ℕ))
    {j K X n : ℕ} (hn : n ∈ restBank C D j K X) : On C.F n ∧ On (↑P : Set ℕ) n := by
  obtain ⟨_,h,hf⟩ := mem_filter.mp hn
  exact ⟨h.mono (fun _ h ↦ h.1), hf.1.2.mono hD⟩

/-- Works for a designated tag and the baseline dummy one alike. -/
theorem tag_on {C : Palette} {D : Arm} {P : Finset ℕ} (hD : D.allowed ⊆ (P : Set ℕ))
    {j K p : ℕ} (hp : p ∈ tagBank C D j K) : On C.F p ∧ On (↑P : Set ℕ) p := by
  obtain ⟨hb,hf⟩ := mem_filter.mp hp
  have H : Shape C D 1 p 1 := ⟨On.one _, hb, On.one _⟩
  exact ⟨H.tagMatched, hf.1.2.mono hD⟩

/-- The off bank tests the entire parent j*K, hence K (including both gcd
layers) is supported on P. Neither layer has to be coprime to the OTHER arm. -/
theorem off_on {C : Palette} {D : Arm} {P : Finset ℕ} (hD : D.allowed ⊆ (P : Set ℕ))
    {j K X E : ℕ} (he : E ∈ offBank C D j K X) :
    On (↑P : Set ℕ) K ∧ On C.Fᶜ E ∧ On (↑P : Set ℕ) E := by
  obtain ⟨_,hb,h,hf,_⟩ := mem_filter.mp he
  exact ⟨(On.mul_iff.mp hb.2).2.mono hD,h,hf.1.2.mono hD⟩

theorem pure_of_on {P : Finset ℕ} {F : Set ℕ} {n : ℕ} (hp : On (↑P : Set ℕ) n) (hf : On F n) :
    ∀ p ∈ n.primeFactors, p∈P ∧ p∈F := by
  intro p h
  obtain ⟨h1,h2⟩ := Nat.mem_primeFactors_of_ne_zero hp.1.ne' |>.mp h
  exact ⟨hp.2 _ h1 h2,hf.2 _ h1 h2⟩

theorem on_of_dvd {P : Set ℕ} {m n : ℕ} (hn : On P n) (h : m∣n) : On P m :=
  ⟨Nat.pos_of_dvd_of_pos h hn.1, fun p hp hd ↦ hn.2 p hp (hd.trans h)⟩

/-- A literal `.pairBank` gives both independent factors, and the original
parent upper bound; no `Clean` (or positivity proof for j) needed. -/
theorem pair_factors {C : Palette} {D : Arm} {j K X E p n : ℕ}
    (h : (p,n) ∈ pairBank C D j K X E) :
    p ∈ tagBank C D j K ∧ n ∈ restBank C D j K X ∧ E*(p*n) ≤ X := by
  obtain ⟨hmem,sl⟩ := mem_filter.mp h
  obtain ⟨hp,hn⟩ := mem_product.mp hmem
  exact ⟨hp,hn,sl.1⟩

/-- All primary divisors of the frozen g*r² lie in the query set because
we have checked g*r (not just E) in `offBank`. -/
theorem layer_on {P : Set ℕ} {g r : ℕ} (hr : On P (g*r)) : On P (g*r^2) := by
  have h := On.mul_iff.mp hr
  simpa [pow_two,mul_assoc] using On.mul_iff.mpr (And.intro hr h.2)

private theorem part_on {F P : Set ℕ} {n : ℕ} (h : On P n) : On P (part F n) :=
  on_of_dvd h ⟨_, (part_split F h.1).symm.trans (mul_comm _ _)⟩

structure Legal (P : Finset ℕ) (F : Set ℕ) (v w S M : ℕ) : Prop where
  hw : w ∈ Icc 1 M
  hs : S ∈ Icc 1 M
  off : CRT23.Pure P Fᶜ w
  good : CRT23.Pure P F S
  unit : S.Coprime (v*w)

section
variable {C : Palette} {D D' : Arm} {P : Finset ℕ}
    {j k g r X E E' p n p' t v : ℕ} {A b : ℤ}

/-- Both the numerator unit required by the direct/analytic counts and the
combined matching-factor unit on absolutely every axis-bank combination.
For the latter no mixed Slab or joint exclusion is imposed. -/
theorem arithmetic (data : CRT23.Data v A b P C.F)
    (hD : D.allowed ⊆ (P : Set ℕ)) (hD' : D'.allowed ⊆ (P : Set ℕ))
    (he : E ∈ offBank C D j (g*r) X) (he' : E' ∈ offBank C D' k (g*r) X)
    (hp : p ∈ tagBank C D j (g*r)) (hn : n ∈ restBank C D j (g*r) X)
    (hp' : p' ∈ tagBank C D' k (g*r)) (ht : t ∈ restBank C D' k (g*r) X) :
    let w := offMod C g r E E'
    let S := matchMod C g r p n p' t
    0<w ∧ 0<S ∧ CRT23.Pure P C.Fᶜ w ∧ CRT23.Pure P C.F S ∧
      IsCoprime (A-(v:ℤ)*b) ((v*w:ℕ):ℤ) ∧ S.Coprime (v*w) := by
  dsimp only
  obtain ⟨hK,hE0,hE1⟩ := off_on hD he
  obtain ⟨_,hE0',hE1'⟩ := off_on hD' he'
  obtain ⟨hP0,hP1⟩ := tag_on hD hp
  obtain ⟨hP0',hP1'⟩ := tag_on hD' hp'
  obtain ⟨hN0,hN1⟩ := rest_on hD hn
  obtain ⟨hN0',hN1'⟩ := rest_on hD' ht
  have hB := layer_on hK
  have off (W : Set ℕ) (hb : On W (part C.Fᶜ (g*r^2))) (hE : On W E) (hE' : On W E') :
      On W (offMod C g r E E') := On.mul_iff.mpr ⟨On.mul_iff.mpr ⟨hb,hE⟩,hE'⟩
  have good (W : Set ℕ) (hb : On W (part C.F (g*r^2)))
      (hp : On W p) (hn : On W n) (hp' : On W p') (ht : On W t) :
      On W (matchMod C g r p n p' t) := On.mul_iff.mpr ⟨On.mul_iff.mpr ⟨On.mul_iff.mpr
        ⟨On.mul_iff.mpr ⟨hb,hp⟩,hn⟩,hp'⟩,ht⟩
  have how := off C.Fᶜ (on_part ..) hE0 hE0'
  have how' := off (↑P : Set ℕ) (part_on hB) hE1 hE1'
  have hos := good C.F (on_part ..) hP0 hN0 hP0' hN0'
  have hos' := good (↑P : Set ℕ) (part_on hB) hP1 hN1 hP1' hN1'
  have hw := pure_of_on how' how
  have hs := pure_of_on hos' hos
  exact ⟨how.1,hos.1,hw,hs,CRT23.off_unit data how.1 hw,
    Nat.coprime_mul_iff_right.mpr ⟨CRT23.good_unit data hos.1 hs, hos.coprime how (fun _ hf hn ↦ hn hf)⟩⟩

/-- From the two actually occupied cutoffs, the *entire* (not radicalized)
modulus is ≤R², hence each primary part is inside the single global lift. -/
theorem pair_legal (data : CRT23.Data v A b P C.F)
    (hD : D.allowed ⊆ (P : Set ℕ)) (hD' : D'.allowed ⊆ (P : Set ℕ))
    {R M : ℕ} (hM : R^2 ≤ M)
    (he : E ∈ offBank C D j (g*r) (R/(g*r))) (he' : E' ∈ offBank C D' k (g*r) (R/(g*r)))
    (hl : (p,n) ∈ pairBank C D j (g*r) (R/(g*r)) E)
    (hr : (p',t) ∈ pairBank C D' k (g*r) (R/(g*r)) E') :
    Legal P C.F v (offMod C g r E E') (matchMod C g r p n p' t) M := by
  obtain ⟨hp,hn,hl⟩ := pair_factors hl
  obtain ⟨hp',ht,hr⟩ := pair_factors hr
  obtain ⟨hw,hs,hw',hs',_,hu⟩ := arithmetic data hD hD' he he' hp hn hp' ht
  have hgr := (off_on hD he).1.1
  have hg := Nat.pos_of_mul_pos_right hgr
  have hbound : offMod C g r E E' * matchMod C g r p n p' t ≤ M := by
    rw [←modulus_eq C hg (Nat.pos_of_mul_pos_left hgr)]
    calc
      _ ≤ g*(g*r^2*(E*p*n)*(E'*p'*t)) := Nat.le_mul_of_pos_left _ hg
      _ = ((E*(p*n))*(g*r))*((E'*(p'*t))*(g*r)) := by ring
      _ ≤ R*R := Nat.mul_le_mul (Nat.mul_le_of_le_div _ _ _ hl) (Nat.mul_le_of_le_div _ _ _ hr)
      _ ≤ M := (pow_two R ▸ hM)
  exact ⟨mem_Icc.mpr ⟨hw,(Nat.le_mul_of_pos_right _ hs).trans hbound⟩,
    mem_Icc.mpr ⟨hs,(Nat.le_mul_of_pos_left _ hw).trans hbound⟩,hw',hs',hu⟩

/-- First obtain `pair_legal` on the two Slab tests; this is the direct
integer-row kernel with its *clipped* anchor and the precise center 0. -/
theorem Legal.clipped {M w S H : ℕ} {F : Set ℕ} (h : Legal P F v w S M)
    (data : CRT23.Data v A b P F) (L : CRT23.Lift M v A b P F) (hv : 0<v) :
    Masked23.clippedErr 1 H (CRT23.anchor 1 A v) (w*S) L.c =
      (((Ioc 0 (H:ℤ)).filter (fun x ↦ (w:ℤ)∣x-b ∧ (S:ℤ)∣v*x-A ∧ (v:ℤ)*x≠A)).card:ℝ) -
        H / ((w:ℝ)*S) := by
  simpa [add_comm] using CRT23.clipped_join data L 1 H h.hw h.hs h.off h.good hv

/-- Non-direct: no exceptional-site error is charged per pair, even at
trivial period when the height route applies. -/
theorem Legal.full {M w S H : ℕ} {F : Set ℕ} (h : Legal P F v w S M)
    (data : CRT23.Data v A b P F) (L : CRT23.Lift M v A b P F) (hv : 0<v)
    (hroute : v*w ≠ 1 ∨ (v:ℤ)*H < max |A| |(v:ℤ)*H-A|) :
    Masked23.clippedErr 1 H (CRT23.anchor 1 A v) (w*S) L.c =
      (((Ioc 0 (H:ℤ)).filter (fun x ↦ (w:ℤ)∣x-b ∧ (S:ℤ)∣v*x-A)).card:ℝ) -
        H / ((w:ℝ)*S) := by
  apply Eq.trans (CRT23.full_join_of_period_or_far data L 1 H h.hw h.hs h.off h.good hv ?_)
  · simp [add_comm]
  · simpa [add_comm] using hroute

end
end
end Erdos970.KeyCrt29
#print axioms Erdos970.KeyCrt29.pair_legal
#print axioms Erdos970.KeyCrt29.Legal.clipped
#print axioms Erdos970.KeyCrt29.Legal.full
