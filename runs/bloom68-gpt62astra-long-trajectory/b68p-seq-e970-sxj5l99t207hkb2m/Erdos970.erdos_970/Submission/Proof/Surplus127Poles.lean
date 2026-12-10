import Submission.Proof.Surplus127Conductors
import Submission.Proof.Surplus127Cells

/-! Prime heights and exact signed pole weights of the canonical readout.
The optional forced prime belongs inside the fixed common modulus. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 ClassSmooth126
noncomputable section

theorem full_mul {x y : ℕ} (cp : x.Coprime y) : single (x*y) (x*y) = single x x * single y y := by
  simp only [single,sign,cp.primeFactors_mul,card_union_of_disjoint cp.disjoint_primeFactors,pow_add,Nat.totient_mul cp,Nat.cast_mul]; ring

theorem full_prime {p : ℕ} (hp : p.Prime) : single p p = -pole p := by
  simp [single,sign,hp.primeFactors,Nat.totient_prime hp,pole,neg_div]

private theorem full_list (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) (sf : Squarefree l.prod) :
    single l.prod l.prod = (-1:ℝ)^l.length * (l.map pole).prod := by
  induction l with
  | nil => norm_num [single,sign]
  | cons p l ih =>
    obtain ⟨hc,_,sf'⟩ := Nat.squarefree_mul_iff.mp (show Squarefree (p*l.prod) from sf)
    simp only [List.prod_cons,List.length_cons,List.map_cons,full_mul hc,full_prime (pr _ List.mem_cons_self),ih (fun s hs => pr s (List.mem_cons_of_mem _ hs)) sf',pow_succ]; ring

namespace Family
variable (F : Family)

theorem pole_factor {a : Name} (ha : a ∈ F.names) :
    single (F.block a) (F.block a) = single a.2.1 a.2.1 * (-1:ℝ)^(F.r+1) * pole a.1 * ((slots F.S F.r a.2.2).map pole).prod := by
  have el := eligible_name F.X_nonneg ha
  obtain ⟨hl,_,hs,_,_⟩ := slots_spec F.banks.slotPrime el.many el.sf
  have sfB := (F.factor_spec ha).2.2
  obtain ⟨hq,_,st⟩ := Nat.squarefree_mul_iff.mp sfB
  obtain ⟨ht,_,ss⟩ := Nat.squarefree_mul_iff.mp st
  rw [block,full_mul hq,full_mul ht,full_prime (F.banks.targetPrime _ (F.banks.targets el.target)),slotProd,
    full_list _ (fun s h => F.banks.slotPrime _ (hs s h).1) ss,hl,pow_succ]; ring

theorem defect_cases {a : Name} (ha : a ∈ F.names) : a.2.1=1 ∨ (a.2.1 ∈ F.D ∧ Nat.Prime a.2.1) := by
  have ht := (mem_names.mp ha).2.1
  rcases F.banks.poles with h | h
  · exact Or.inl (mem_singleton.mp (h ▸ ht))
  · exact Or.inr ⟨h ht,F.banks.defectPrime _ (h ht)⟩

/-- The small-modulus hypothesis of the smoother will be derived from the
three bank-height tests, not passed in as an error estimate. -/
theorem block_prime {a : Name} (ha : a ∈ F.names) {s : ℕ} (hs : s ∈ (F.block a).primeFactors) :
    s ∈ F.Q ∨ (s ∈ F.P ∧ s≠1) ∨ s ∈ F.S := by
  obtain ⟨hp,dv,_⟩ := Nat.mem_primeFactors.mp hs
  have el := eligible_name F.X_nonneg ha
  rcases hp.dvd_mul.mp dv with h | h
  · have eq := ((F.banks.targetPrime _ (F.banks.targets el.target)).dvd_iff_eq hp.ne_one).mp h
    exact Or.inl (eq ▸ el.target)
  rcases hp.dvd_mul.mp h with h | h
  · rcases F.defect_cases ha with one | ⟨_,pt⟩
    · exact (hp.not_dvd_one (one ▸ h)).elim
    · have eq := (pt.dvd_iff_eq hp.ne_one).mp h
      exact Or.inr (Or.inl ⟨eq ▸ el.pole,hp.ne_one⟩)
  · have hh := (slots_spec F.banks.slotPrime el.many el.sf).2.2.1
    obtain ⟨u,hu,hd⟩ := hp.prime.exists_mem_multiset_dvd (s:=((slots F.S F.r a.2.2):Multiset ℕ)) h
    have hu' := hh u (show u ∈ slots F.S F.r a.2.2 from hu)
    have eq := ((F.banks.slotPrime u hu'.1).dvd_iff_eq hp.ne_one).mp hd
    exact Or.inr (Or.inr (eq ▸ hu'.1))

/-- Every retained summand has the true two index characters, *including*
the physical origin phase, before any group-level local approximation. -/
theorem mode_crt {p d e : ℕ} {a : Name} (hp : p.Prime) (above : F.cap < p) (ha : a ∈ F.names)
    (he : e ∈ (F.rest a).divisors) (hd0 : 0<d) (hd : d.Coprime (F.block a)) (N b k R : ℕ) (h : ℤ) :
    let D := p*m d e a; let q := a.1; let n := F.slotProd a
    mode N b k R (D*q*n) h = wave ((h:ℝ)*((R%D:ℕ):ℝ)/((D:ℝ)*q*n)) *
      (if z : q=0 ∨ n=0 then 0 else by
        let _ : NeZero q := ⟨fun hh => z (Or.inl hh)⟩
        let _ : NeZero n := ⟨fun hh => z (Or.inr hh)⟩
        exact localPair D q n R h) * numerical N b k h ((D*q*n:ℕ):ℝ)⁻¹ := by
  dsimp only
  have el := eligible_name F.X_nonneg ha
  have qn := (F.banks.targetPrime _ (F.banks.targets el.target)).ne_zero
  have nn : F.slotProd a ≠ 0 := fun z => (F.factor_spec ha).2.2.ne_zero (by simp [block,z])
  have Dp : 0<p*m d e a := Nat.mul_pos hp.pos (Nat.mul_pos (F.banks.pole_pos el.pole) (Nat.lcm_pos hd0 (Nat.pos_of_mem_divisors he)))
  let _ : NeZero (p*m d e a) := ⟨Dp.ne'⟩
  let _ : NeZero a.1 := ⟨qn⟩
  let _ : NeZero (F.slotProd a) := ⟨nn⟩
  obtain ⟨cp,cq,cn⟩ := F.kept_units hp above ha he hd
  rw [dif_neg (not_or.mpr ⟨qn,nn⟩),mode_eq,summand_exact cp cq cn]

end Family
end
end Erdos970.Research.Surplus127
