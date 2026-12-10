import Submission.Proof66.Work66.LocalCollisionSlot

/-! # Nonregular counts for scalar-hashed coefficient slots -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Slot

open Finset Erdos66.LocalCollision

section FinCoef

variable {J P : ℕ} [Fact P.Prime] {T : Type*}

open scoped Classical in
/-- Uniform scalar-hash bound in ordinary natural coefficient-sum strips and
natural sign classes. This is deliberately independent of every slot definition. -/
abbrev HashInStrips (d : Fin J → ℕ) (sign : Fin J → Fin J → ℕ)
    (θ : Fin J → Fin J → ZMod P) (H : ZMod P → T) (k : ℕ) : Prop :=
  ∀ (B : Finset (Fin J)) (v : Fin J → Fin J) (h b : ℕ),
    (∀ i ∈ B, d i + d (v i) = h) → (∀ i ∈ B, sign i (v i) = b) → ∀ μ V : ZMod P, V ≠ 0 →
    (B.filter fun i ↦ H (μ + θ i (v i) * V) = H (μ - θ i (v i) * V)).card ≤ k

open scoped Classical in
/-- Within one strip of fixed coefficient sum, the hypotheses use the cleared
slope identity, with no denominators, and natural sign classes in `{0,1}`. -/
theorem card_not_regular_fin {d : Fin J → ℕ} {sign : Fin J → Fin J → ℕ}
    {θ : Fin J → Fin J → ZMod P} {H : ZMod P → T} {η M : ZMod P} {k : ℕ}
    (hd : ∀ i, (d i : ZMod P) ≠ 0) (hs : ∀ i j, (d i : ZMod P) + d j ≠ 0)
    (hsign : ∀ i j, sign i j ≤ 1) (hη : η ≠ 0) (hM : M ≠ 0)
    (hθ : ∀ i j, θ i j ^ 2 * d i * η^(sign i j) = M^2 * (d j : ZMod P))
    (hH : HashInStrips d sign θ H k) (l : E66.Slot) (hp : l.p = P)
    (hl : ∀ i : Fin J, ∀ x < P, (l.val i.val x : ZMod P) = (x:ZMod P)^2 / d i)
    (hc : ∀ i : Fin J, ∀ x < P, ∀ y < P, l.col i.val x = l.col i.val y →
      H ((x:ZMod P)/d i) = H ((y:ZMod P)/d i))
    (I : Finset (Fin J)) (v : Fin J → Fin J) (h : ℕ) (hstrip : ∀ i ∈ I, d i + d (v i) = h)
    (sx sy : ℕ) : (I.filter fun i ↦ ¬l.regular i.val (v i).val sx sy).card ≤ 2*k := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  let χ (i : Fin J) := decide (sign i (v i) = 1)
  have hχ (i) : (χ i).toNat = sign i (v i) := by
    have h1 := hsign i (v i)
    by_cases heq : sign i (v i)=1
    · simp [χ, heq]
    · have he0 : sign i (v i)=0 := by omega
      simp [χ, he0]
  have hs' {i} (hi : i ∈ I) : (d i : ZMod P) + d (v i) = h := by
    simpa using congr_arg (Nat.cast : ℕ → ZMod P) (hstrip i hi)
  obtain ⟨i0,hi0⟩ := hne
  refine card_not_regular_le_of_code l hp I Fin.val (fun i ↦ (v i).val) (fun i ↦ (d i : ZMod P))
      (fun i ↦ (d (v i) : ZMod P)) H (fun i ↦ θ i (v i)) χ (fun b ↦ M^2 / η^b.toNat)
      sx sy h (k := k) (fun i _ ↦ hl i) (fun i _ ↦ hl (v i)) (fun i _ ↦ hc i)
      (by rw [← hs' hi0]; exact hs _ _) (fun i _ ↦ hd i) (fun i _ ↦ hd (v i))
      (fun _ hi ↦ hs' hi) (fun _ _ ↦ div_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hη)) ?_ ?_
  · intro i _
    rw [hχ, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hη)]
    exact hθ i (v i)
  · intro b V hV
    let B := classSet I χ b
    exact hH B v h b.toNat (fun i hi ↦ hstrip i (mem_filter.mp hi).1)
      (fun i hi ↦ (hχ i).symm.trans <| congr_arg Bool.toNat (mem_filter.mp hi).2)
      (sx/h) V hV

end FinCoef

section Antidiagonal

/-- The partner `a-i` as a bounded tag when possible. Outside its strip the
choice of partner does not matter. No nonemptiness assumption on `Fin J`. -/
def stripPartner {J : ℕ} (a : ℕ) (i : Fin J) : Fin J :=
  if h : a-i.val < J then ⟨a-i.val,h⟩ else i

/-- The valid left tags in the true (not modular) antidiagonal of tag sum `a`. -/
def stripDomain (J a : ℕ) : Finset (Fin J) := univ.filter fun i ↦ i.val ≤ a ∧ a-i.val < J

theorem strip_sum {J a : ℕ} {i : Fin J} (hi : i ∈ stripDomain J a) :
    i.val + (stripPartner a i).val = a := by
  obtain ⟨_,hp⟩ := (mem_filter.mp hi).2
  simp [stripPartner,hp]; omega

open scoped Classical in
/-- A bound indexed by left tags in the true coefficient strip controls the
usual set of ordered natural tag pairs with that sum, without any factor lost. -/
theorem card_bad_nat_pairs_le_fin (l : E66.Slot) {J a sx sy k : ℕ}
    (h : ((stripDomain J a).filter fun i ↦ ¬ l.regular i.val (stripPartner a i).val sx sy).card ≤ k) :
    (((range J) ×ˢ (range J)).filter fun z ↦ z.1+z.2=a ∧ ¬l.regular z.1 z.2 sx sy).card ≤ k := by
  classical
  refine le_trans ?_ h
  apply card_le_card_of_surjOn (fun i : Fin J ↦ (i.val,(stripPartner a i).val))
  rintro ⟨x,y⟩ hy
  obtain ⟨⟨hxJ, hyJ⟩, hsum, hn⟩ : (x<J ∧ y<J) ∧ x+y=a ∧ ¬l.regular x y sx sy := by simpa using hy
  have hy' : a-x=y := by omega
  let i : Fin J := ⟨x, hxJ⟩
  have hv : (stripPartner a i).val = y := by simp [stripPartner,i,hy',hyJ]
  refine ⟨i, mem_filter.mpr ⟨?_, by simpa [hv,i] using hn⟩, Prod.ext rfl hv⟩
  simp [stripDomain, i, hy', hyJ]
  omega

open scoped Classical in
/-- Equivalent upper bound in the natural left-tag representation of a strip. -/
theorem card_bad_nat_left_le_pairs (l : E66.Slot) {J a sx sy k : ℕ}
    (h : (((range J) ×ˢ (range J)).filter fun z ↦ z.1+z.2=a ∧ ¬l.regular z.1 z.2 sx sy).card ≤ k) :
    ((range J).filter fun u ↦ u ≤ a ∧ a-u < J ∧ ¬l.regular u (a-u) sx sy).card ≤ k := by
  classical
  refine le_trans ?_ h
  apply card_le_card_of_injOn (fun u ↦ (u,a-u))
  · intro u hu
    obtain ⟨hJ,ha,hJ',hn⟩ : u < J ∧ u ≤ a ∧ a-u < J ∧ ¬l.regular u (a-u) sx sy := by simpa using hu
    simp [hJ, hJ', hn]; omega
  · exact fun _ _ _ _ h ↦ (Prod.mk_inj.mp h).1

end Antidiagonal

end E66.Slot
