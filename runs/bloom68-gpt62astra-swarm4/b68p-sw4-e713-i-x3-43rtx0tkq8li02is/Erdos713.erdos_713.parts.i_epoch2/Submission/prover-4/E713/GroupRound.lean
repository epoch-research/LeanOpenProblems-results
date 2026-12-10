import Submission.E713.LatinDefs
import Submission.E713.GroupMatch
import Submission.E713.GroupOrder
import Submission.E713.GroupQuotient

/-! Rounding an approximately closed, Hamming-separated family of near-involutions:
its cardinality is within a small relative window around a power of two. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin
noncomputable section
namespace GroupRounding
open RoundCount
variable {X : Type*} [Fintype X] {η : ℝ}

/-- All two-letter fractions in the good representatives. -/
private def parts (B : Finset (Equiv.Perm X)) : Finset (Equiv.Perm X) :=
  univ.filter fun p => ∃ a∈B, ∃ b∈B, p = a*b⁻¹

private theorem mem_parts {B : Finset (Equiv.Perm X)} {p : Equiv.Perm X} :
    p ∈ parts B ↔ ∃ a∈B, ∃ b∈B, p = a*b⁻¹ := by simp [parts]

/-- Count matched pairs `(input, output)` for one representative from each class.
Different classes cannot match the same pair. -/
private theorem packing (F : Frame X η) (S : Finset (Equiv.Perm X))
    (hpos : 0 < (S.card : ℝ)) (hM : ∀ p : F.P, Matches S p.val (2*η)) :
    (1-2*η)*(Fintype.card F.K : ℝ) ≤ S.card := by
  choose f hf using (fun k : F.K => hM (F.rep k))
  let good (k : F.K) (x : S) := dh ((F.rep k).val*x.val) (f k x).val ≤ 2*η
  have row (k : F.K) : (1-2*η)*(S.card : ℝ) ≤ mass (good k) := by
    simpa only [Large, Fintype.card_coe, good] using hf k
  have col (x : S) : mass (fun k => good k x) ≤ (S.card : ℝ) := by
    rw [← Fintype.card_coe S]
    apply le_card_of_inj (fun k : F.K => f k x)
    intro k l hk hl e
    change dh ((F.rep k).val*x.val) (f k x).val ≤ 2*η at hk
    change dh ((F.rep l).val*x.val) (f l x).val ≤ 2*η at hl
    have ht := dh_triangle ((F.rep k).val*x.val) (f k x).val ((F.rep l).val*x.val)
    rw [dh_mul_right, dh_comm (f k x).val ((F.rep l).val*x.val),e] at ht
    rw [e] at hk
    have heq : F.cls (F.rep k) = F.cls (F.rep l) := F.cls_eq.mpr (by linarith only [ht,hk,hl])
    simpa using heq
  apply le_of_mul_le_mul_right _ hpos
  calc
    (1-2*η)*(Fintype.card F.K : ℝ)*S.card = ∑ _k : F.K, (1-2*η)*(S.card : ℝ) := by simp; ring
    _ ≤ ∑ k : F.K, mass (good k) := sum_le_sum (fun k _ => row k)
    _ = ∑ x : S, mass (fun k => good k x) := sum_swap good
    _ ≤ ∑ _x : S, (S.card : ℝ) := sum_le_sum (fun x _ => col x)
    _ = _ := by simp

end GroupRounding
open GroupRounding RoundCount

/-- A Hamming-separated set `S` with a large subset `B` of good left multipliers,
all of which square almost to the identity, has size close to a power of two. -/
theorem roundGroup {X : Type*} [Fintype X] [Nonempty X] (S B : Finset (Equiv.Perm X))
    (η : ℝ) (he : 0<η) (he' : η<1/1000) (h1 : (1:Equiv.Perm X) ∈ B) (hsub : B ⊆ S)
    (hB : (1-η)*(S.card:ℝ) ≤ B.card)
    (hsep : ∀ a∈S, ∀ b∈S, a≠b → 1-η ≤ dh a b)
    (hsq : ∀ b∈B, dh (b^2) 1 ≤ η)
    (hcl : ∀ b∈B, (1-η)*(S.card:ℝ) ≤ (S.filter (fun x => ∃ y∈S, dh (b*x) y ≤ η)).card) :
    ∃ k : ℕ, (1-10*η)*(S.card:ℝ) ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (1+10*η)*(S.card:ℝ) := by
  let _ : Nonempty S := ⟨⟨1,hsub h1⟩⟩
  have mpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_,hsub h1⟩
  have hgood (b : Equiv.Perm X) (hb : b∈B) := matches_of_good he' hsep (hcl b hb)
  have hinc (b : Equiv.Perm X) (hb : b∈B) : b ∈ parts B :=
    mem_parts.mpr ⟨b,hb,1,h1,by simp⟩
  have hparts (p : parts B) : Matches S p.val (2*η) := by
    obtain ⟨a,ha,b,hb,hp⟩ := mem_parts.mp p.property
    rw [hp, two_mul]
    exact (hgood a ha).mul (hgood b hb).inv
  let F : Frame X η := {
    P := parts B
    nonneg := he.le
    tiny := he'
    one_mem := hinc 1 h1
    inv_mem := by
      intro p hp
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_parts.mp hp
      exact mem_parts.mpr ⟨b,hb,a,ha,by simp⟩
    product := by
      intro p q
      have hm : Matches S (p.val*q.val) (4*η) := by
        rw [show 4*η = 2*η + 2*η by ring]
        exact (hparts p).mul (hparts q)
      obtain ⟨a,ha,b,hb,hab⟩ := represent he' hsub hB hm
      exact ⟨⟨a*b⁻¹,mem_parts.mpr ⟨a,ha,b,hb,rfl⟩⟩,hab⟩
    gap := fun a b => dichotomy he' hsep (hparts a) (hparts b) }
  let liftB (b : B) : F.P := ⟨b.val,hinc _ b.property⟩
  let embed (b : B) : F.K := F.cls (liftB b)
  have hinj : Function.Injective embed := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hd : dh a.val b.val ≤ 4*η := (F.cls_eq (a := liftB a) (b := liftB b)).mp hab
    linarith only [hd, hsep _ (hsub a.property) _ (hsub b.property) hne,he']
  have hi : (B.card : ℝ) ≤ mass (fun k : F.K => k^2 = 1) := by
    simpa only [Fintype.card_coe] using card_le_of_inj (p := fun k : F.K => k^2 = 1) embed hinj
      (fun b => F.cls_sq (a := liftB b) (hsq _ b.property))
  have hlow : (B.card : ℝ) ≤ Fintype.card F.K := by
    exact_mod_cast (show B.card ≤ Fintype.card F.K by simpa using Fintype.card_le_of_injective embed hinj)
  have hu := packing F S mpos hparts
  have hfactor : 1 ≤ (1+10*η)*(1-2*η) := by nlinarith only [mul_nonneg he.le (by linarith only [he'] : 0≤8-20*η)]
  have hu' : (Fintype.card F.K : ℝ) ≤ (1+10*η)*(S.card : ℝ) := calc
    _ ≤ (1+10*η)*((1-2*η)*(Fintype.card F.K : ℝ)) := by
      simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg (Fintype.card F.K) : (0:ℝ) ≤ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by linarith only [he])
  have hmaj := mul_lt_mul_of_pos_right (by linarith only [he'] : 3*(1+10*η) < 4*(1-η)) mpos
  obtain ⟨k,hk⟩ := card_pow_two_of_many_squares (G := F.K) (by linarith only [hmaj,hu',hB,hi])
  have hk' : (Fintype.card F.K : ℝ) = (2:ℝ)^k := by exact_mod_cast hk
  refine ⟨k,?_,hk' ▸ hu'⟩
  rw [← hk']
  exact (mul_le_mul_of_nonneg_right (by linarith only [he] : 1-10*η ≤ 1-η) mpos.le).trans (hB.trans hlow)

end
end E713.Latin
