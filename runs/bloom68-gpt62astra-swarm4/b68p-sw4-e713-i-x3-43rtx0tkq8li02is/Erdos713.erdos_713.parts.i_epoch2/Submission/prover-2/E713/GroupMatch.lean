import Submission.E713.GroupMetric
import Submission.E713.GroupCount

/-! Large partial matchings of the separated set of permutations. -/
open Finset
open scoped Classical
namespace E713.Latin
namespace GroupRounding
open RoundCount
noncomputable section
variable {X : Type*} [Fintype X]

/-- An element of the ambient permutation group approximately acts on `S`: outside a
fraction `ε`, its left action is `ε`-close to the indicated bijection of `S`. -/
def Matches (S : Finset (Equiv.Perm X)) (g : Equiv.Perm X) (ε : ℝ) : Prop :=
  ∃ f : Equiv.Perm S, Large ε (fun x : S => dh (g*x.val) (f x).val ≤ ε)

theorem Matches.mul {S : Finset (Equiv.Perm X)} {g h : Equiv.Perm X} {ε δ : ℝ}
    (hg : Matches S g ε) (hh : Matches S h δ) : Matches S (g*h) (ε+δ) := by
  obtain ⟨f,hf⟩ := hg
  obtain ⟨u,hu⟩ := hh
  refine ⟨f*u, ((hf.precomp u).conj hu).imp ?_⟩
  intro x ⟨h1,h2⟩
  change dh ((g*h)*x.val) (f (u x)).val ≤ ε+δ
  rw [mul_assoc]
  have htri := dh_triangle (g*(h*x.val)) (g*(u x).val) (f (u x)).val
  rw [dh_mul_left] at htri
  linarith only [htri,h1,h2]

theorem Matches.inv {S : Finset (Equiv.Perm X)} {g : Equiv.Perm X} {ε : ℝ}
    (hg : Matches S g ε) : Matches S g⁻¹ ε := by
  obtain ⟨f,hf⟩ := hg
  refine ⟨f.symm, (hf.precomp f.symm).imp ?_⟩
  intro x hx
  rw [dh_inv_left, dh_comm]
  simpa using hx

/-- Extend the nearest matches of a good left multiplier to a permutation of `S`. -/
theorem matches_of_good {S : Finset (Equiv.Perm X)} {b : Equiv.Perm X} {η : ℝ}
    (hsmall : η < 1/1000)
    (hsep : ∀ a∈S, ∀ c∈S, a≠c → 1-η ≤ dh a c)
    (h : (1-η)*(S.card : ℝ) ≤ (S.filter fun x => ∃ y∈S, dh (b*x) y ≤ η).card) :
    Matches S b η := by
  let ok (x : Equiv.Perm X) := ∃ y∈S, dh (b*x) y ≤ η
  let D := S.filter ok
  let i : D → S := fun x => ⟨x.val, (mem_filter.mp x.property).1⟩
  have hm (x : D) : ok x.val := (mem_filter.mp x.property).2
  choose t ht1 ht2 using hm
  let j : D → S := fun x => ⟨t x, ht1 x⟩
  have hi : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun z : S => z.val) e)
  have hj : Function.Injective j := by
    intro x y exy
    by_contra hne
    have hs := hsep x.val (i x).property y.val (i y).property (fun e => hne (Subtype.ext e))
    have e : t x = t y := congrArg Subtype.val exy
    have ht := dh_triangle (b*x.val) (t x) (b*y.val)
    rw [dh_mul_left, dh_comm (t x), e] at ht
    linarith only [ht, hs, ht2 x, ht2 y, hsmall, show dh (b*x.val) (t y) ≤ η from e ▸ ht2 x]
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair i j hi hj
  have hl : Large η (fun x : S => ok x.val) := by
    unfold Large
    rw [Fintype.card_coe, on_finset]
    convert h using 3
    ext x
    simp only [mem_filter, ok]
  refine ⟨f, hl.imp ?_⟩
  intro x hx
  let z : D := ⟨x.val, mem_filter.mpr ⟨x.property,hx⟩⟩
  have e : f x = j z := hf z
  rw [e]
  exact ht2 z

/-- Reading off two matches at a common input gives the gap in the distance spectrum. -/
theorem dichotomy {S : Finset (Equiv.Perm X)} [Nonempty S] {η : ℝ}
    (hsmall : η < 1/1000) (hsep : ∀ a∈S, ∀ c∈S, a≠c → 1-η ≤ dh a c)
    {p q : Equiv.Perm X} (hp : Matches S p (2*η)) (hq : Matches S q (2*η)) :
    dh p q ≤ 4*η ∨ 1-5*η ≤ dh p q := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨u,hu⟩ := hq
  obtain ⟨x,hx,hy⟩ := (hf.conj hu).exists_mem (by linarith)
  change dh (p*x.val) (f x).val ≤ 2*η at hx
  change dh (q*x.val) (u x).val ≤ 2*η at hy
  by_cases e : (f x).val = (u x).val
  · left
    have ht := dh_triangle (p*x.val) (f x).val (q*x.val)
    rw [dh_mul_right, dh_comm (f x).val (q*x.val), e] at ht
    rw [e] at hx
    linarith only [hx,hy,ht]
  · right
    have hs := hsep _ (f x).property _ (u x).property e
    have ht := dh_triangle (f x).val (p*x.val) (u x).val
    have ht' := dh_triangle (p*x.val) (q*x.val) (u x).val
    rw [dh_comm (f x).val (p*x.val)] at ht
    rw [dh_mul_right] at ht'
    linarith only [hs,ht,ht',hx,hy]

/-- A product matching with both input and output in `B` represents the product by a
word of length two, within the rounding tolerance. -/
theorem represent {S B : Finset (Equiv.Perm X)} [Nonempty S] {η : ℝ}
    (hsmall : η < 1/1000) (hsub : B ⊆ S)
    (hB : (1-η)*(S.card : ℝ) ≤ B.card)
    {g : Equiv.Perm X} (hg : Matches S g (4*η)) :
    ∃ a∈B, ∃ b∈B, dh g (a*b⁻¹) ≤ 4*η := by
  obtain ⟨f,hf⟩ := hg
  have hl : Large η (fun x : S => x.val ∈ B) := by
    unfold Large
    rw [Fintype.card_coe, on_finset]
    have heq : @Finset.filter _ (fun x => x ∈ B) (fun _ => Classical.propDecidable _) S = B := by
      ext x
      simp only [mem_filter, and_iff_right_of_imp (fun hx => hsub hx)]
    rwa [heq]
  obtain ⟨x,⟨hx,hb⟩,ha⟩ := ((hf.conj hl).conj (hl.precomp f)).exists_mem (by linarith)
  refine ⟨(f x).val,ha,x.val,hb,?_⟩
  rw [← dh_mul_right g _ x.val]
  simpa using hx

end
end GroupRounding
end E713.Latin
