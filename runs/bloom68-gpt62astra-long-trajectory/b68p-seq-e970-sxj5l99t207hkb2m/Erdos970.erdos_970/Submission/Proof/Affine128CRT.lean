import Submission.Proof.Affine128Dist

/-! # Ordinary prime classes for the retained Bonferroni monomials -/
namespace Erdos970.Research.Affine128
open Finset Real Filter Gate60 Brun
open scoped Classical
noncomputable section

private theorem isUnit_int_iff (v : ℤ) (n : ℕ) : IsUnit (v:ZMod n) ↔ v.natAbs.Coprime n := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime,isCoprime_comm,Int.isCoprime_iff_gcd_eq_one]; rfl

theorem joint_mod {A : Finset ℕ} (pr : ∀ q∈A,q.Prime) (k c : ℤ) (s : ℕ) :
    (∀ q∈A, (k:ZMod q)*s=c) ↔ (k:ZMod (denom A))*s=c := by
  have h (d : ℕ) : (k:ZMod d)*s=c ↔ d∣(k*s-c).natAbs := by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [sub_eq_zero]
  simp_rw [h]; exact ⟨prod_primes_dvd _ (fun q hq => (pr q hq).prime),fun hd q hq => (dvd_prod_of_mem id hq).trans hd⟩

theorem phi_denom {A : Finset ℕ} (pr : ∀ q∈A,q.Prime) : (denom A).totient = ∏ q∈A,(q-1) := by
  induction A using Finset.induction_on with
  | empty => simp [denom]
  | @insert p A no ih =>
    have hp := pr p (mem_insert_self ..); have hA (q) (hq : q∈A) := pr q (mem_insert_of_mem hq)
    have cp := Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hA q hq)).mpr (fun he => no (he ▸ hq))
    simp only [denom,prod_insert no,Nat.totient_mul cp,Nat.totient_prime hp] at ih ⊢; rw [ih hA]

def primeRow (l u : ℝ) {B : ℕ} (U : Finset (ZMod B)) := (primes l u).filter fun s : ℕ => (s:ZMod B)∈U

def Test (k c : ℤ) (q s : ℕ) : Prop := (k:ZMod q)*s=c

/-- At each monomial there are exactly `#U` distinct reduced classes,
independently of the squarefree modulus. No cancellation of endpoint errors. -/
theorem joint_SW {l u M e : ℝ} {B : ℕ} (U : Finset (ZMod B)) (units : ∀ v∈U,IsUnit v)
    {k c : ℤ} {A : Finset ℕ} (pr : ∀ q∈A,q.Prime) (cp : B.Coprime (denom A))
    (ku : k.natAbs.Coprime (denom A)) (cu : c.natAbs.Coprime (denom A))
    (sw : ∀ v : ZMod (B*denom A), IsUnit v → |(classCount l u _ v:ℝ)-M/(B*denom A).totient|≤e) :
    |(joint (primeRow l u U) (Test k c) A:ℝ) - (U.card*(M/B.totient))*(∏ q∈A,((q:ℝ)-1)⁻¹)| ≤ U.card*e := by
  let d := denom A; let K := ((isUnit_int_iff k d).mpr ku).unit
  let w : ZMod d := (↑K⁻¹:ZMod d)*c
  have reduced : IsUnit w := K⁻¹.isUnit.mul ((isUnit_int_iff c d).mpr cu)
  let iso := ZMod.chineseRemainder cp
  let C := (U ×ˢ {w}).map iso.symm.toEquiv.toEmbedding
  have memC (v : ZMod (B*d)) : v∈C ↔ (iso v).1∈U ∧ (iso v).2=w := by
    simp [C,Prod.ext_iff,eq_comm]
  have hC : ∀ v∈C, IsUnit v := by
    intro v hv; obtain ⟨h1,h2⟩ := (memC v).mp hv
    have h : IsUnit (iso v) := Prod.isUnit_iff.mpr ⟨units _ h1,h2 ▸ reduced⟩
    simpa using h.map iso.symm.toMonoidHom
  have size : C.card=U.card := by simp [C]
  have eqn : joint (primeRow l u U) (Test k c) A = ((primes l u).filter fun s : ℕ => (s:ZMod (B*d))∈C).card := by
    unfold joint; congr 1; ext s
    simp only [primeRow,mem_filter,Test,joint_mod pr,memC,map_natCast,Prod.fst_natCast,Prod.snd_natCast,and_assoc]
    apply and_congr_right; intro _; apply and_congr_right; intro _
    change (k:ZMod d)*s=c ↔ (s:ZMod d)=↑K⁻¹*c
    rw [← show (K:ZMod d)=(k:ZMod d) from IsUnit.unit_spec _]; exact (Units.eq_inv_mul_iff_mul_eq K).symm
  have phi : ((denom A).totient:ℝ) = ∏ q∈A,((q:ℝ)-1) := by
    rw [phi_denom pr,Nat.cast_prod]; exact prod_congr rfl fun q hq => by simp [Nat.cast_sub (pr q hq).one_le]
  have se := class_union C hC sw
  rw [size,← eqn,Nat.totient_mul cp,Nat.cast_mul,phi] at se
  simpa only [div_eq_mul_inv,mul_inv,prod_inv_distrib,mul_assoc] using se

end
end Erdos970.Research.Affine128
