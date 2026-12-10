import Submission.Proof.Surplus127Family

/-! Arithmetic certificates for the original indexed classes: full period,
owner coprimality, a lost prime factor, and the exact retained conductor. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 Brun
noncomputable section
namespace Family
variable (F : Family)

def primes := Nat.primesLE F.cap

theorem support_sub {j : ℕ} (hj : j ∈ F.J) : j.primeFactors ⊆ F.primes := fun _ hp =>
  Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (F.le_cap hj),Nat.prime_of_mem_primeFactors hp⟩
theorem column_dvd_period {j : ℕ} (hj : j ∈ F.J) : j ∣ denom F.primes :=
  (Nat.prod_primeFactors_of_squarefree (F.sf hj)) ▸ prod_dvd_prod_of_subset _ _ id (F.support_sub hj)
theorem div_dvd_period {d : ℕ} (hd : d ∈ divs F.J) : d ∣ denom F.primes := by
  obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hd
  exact (Nat.dvd_of_mem_divisors hh).trans (F.column_dvd_period hj)
theorem cond_dvd {i : Index} (hi : i ∈ F.indices) : cond i ∣ denom F.primes := by
  rcases mem_disjSum.mp hi with ⟨⟨d,c⟩,hh,rfl⟩ | ⟨⟨⟨d,a⟩,e,g⟩,hh,rfl⟩
  · obtain ⟨hd,hc⟩ := mem_product.mp hh
    exact Nat.lcm_dvd (F.div_dvd_period (F.div_sub hd)) (F.div_dvd_period (F.div_sub hc))
  · obtain ⟨⟨hd,ha⟩,he,hg⟩ := F.mix_mem.mp hh
    exact Nat.lcm_dvd (F.div_dvd_period hd) ((F.dvd_column ha he hg).trans (F.column_dvd_period (F.name_mem ha)))

theorem period_pos : 0 < denom F.primes := prod_pos fun _ hs => (Nat.prime_of_mem_primesLE hs).pos
theorem cond_pos {i : Index} (hi : i ∈ F.indices) : 0 < cond i := Nat.pos_of_dvd_of_pos (F.cond_dvd hi) F.period_pos

theorem owner_coprime {p : ℕ} (hp : p.Prime) (above : F.cap < p) : p.Coprime (denom F.primes) := by
  apply Nat.Coprime.prod_right; intro s hs
  exact (Nat.coprime_primes hp (Nat.prime_of_mem_primesLE hs)).mpr (Nat.lt_of_le_of_lt (Nat.mem_primesLE.mp hs).1 above).ne'

/-- This upper bound counts shared factors only once. -/
theorem cond_le {i : Index} (hi : i ∈ F.indices) : cond i ≤ F.cap * F.cap := by
  rcases mem_disjSum.mp hi with ⟨⟨d,c⟩,hh,rfl⟩ | ⟨⟨⟨d,a⟩,e,g⟩,hh,rfl⟩
  · obtain ⟨hd,hc⟩ := mem_product.mp hh
    have xd := F.div_spec (F.div_sub hd); have xc := F.div_spec (F.div_sub hc)
    exact (Nat.lcm_le_mul xd.1 xc.1).trans (Nat.mul_le_mul xd.2.1 xc.2.1)
  · obtain ⟨⟨hd,ha⟩,he,hg⟩ := F.mix_mem.mp hh
    have xd := F.div_spec hd; have xc := F.le_cap (F.name_mem ha)
    exact (Nat.lcm_le_mul xd.1 (Nat.mul_pos (Nat.pos_of_mem_divisors he) (Nat.pos_of_mem_divisors hg))).trans
      (Nat.mul_le_mul xd.2.1 ((Nat.le_of_dvd (F.name_sf ha).ne_zero.bot_lt (F.dvd_column ha he hg)).trans xc))

/-- A shortening witness is a prime *from the designated block*, both in
an omission and in a sharing. It need not be large relative to `f`. -/
theorem saving {d e g : ℕ} {a : Name} (hi : (⟨(d,a),e,g⟩ : Mix) ∈ F.mixI)
    (bad : ¬(g = F.block a ∧ d.Coprime (F.block a))) :
    ∃ s ∈ (F.block a).primeFactors, d.lcm (e*g) * s ≤ F.cap * F.cap := by
  obtain ⟨⟨hd,ha⟩,he,hg⟩ := F.mix_mem.mp hi
  have db := (F.div_spec hd).2.1; have jb := F.le_cap (F.name_mem ha)
  have ej := Nat.dvd_of_mem_divisors he; have gb := Nat.dvd_of_mem_divisors hg
  have hb := (F.factor_spec ha).2.2.ne_zero
  have lef := Nat.lcm_le_mul (F.div_spec hd).1 (Nat.mul_pos (Nat.pos_of_mem_divisors he) (Nat.pos_of_mem_divisors hg))
  by_cases h : g = F.block a
  · subst g; have nc : ¬ d.Coprime (F.block a) := fun cp => bad ⟨rfl,cp⟩
    obtain ⟨s,ps,hs⟩ := Nat.exists_prime_and_dvd (show d.gcd (F.block a) ≠ 1 from nc)
    have hsb := hs.trans (Nat.gcd_dvd_right ..); have hsd := hs.trans (Nat.gcd_dvd_left ..)
    have hdvd : s ∣ d.gcd (e*F.block a) := Nat.dvd_gcd hsd (hsb.trans (dvd_mul_left ..))
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (F.div_spec hd).1) hdvd
    refine ⟨s,Nat.mem_primeFactors.mpr ⟨ps,hsb,hb⟩,?_⟩
    calc _ ≤ d.lcm (e*F.block a) * d.gcd (e*F.block a) := Nat.mul_le_mul_left _ hle
         _ = d*(e*F.block a) := (mul_comm ..).trans (Nat.gcd_mul_lcm ..)
         _ ≤ _ := Nat.mul_le_mul db ((Nat.le_of_dvd (F.name_sf ha).ne_zero.bot_lt (F.dvd_column ha he hg)).trans jb)
  · obtain ⟨u,hu⟩ := gb
    have un : u ≠ 1 := by rintro rfl; simp_all
    obtain ⟨s,ps,hs⟩ := Nat.exists_prime_and_dvd un
    have hu0 : 0 < u := Nat.pos_of_dvd_of_pos (hu ▸ dvd_mul_left u g) (Nat.pos_of_ne_zero hb)
    have hsb : s ∣ F.block a := hs.trans (hu ▸ dvd_mul_left u g)
    have hsle := Nat.le_of_dvd hu0 hs
    have hele := Nat.le_of_dvd (F.factor_spec ha).2.1.ne_zero.bot_lt ej
    refine ⟨s,Nat.mem_primeFactors.mpr ⟨ps,hsb,hb⟩,?_⟩
    calc _ ≤ (d*(e*g))*u := Nat.mul_le_mul lef hsle
         _ = d*(e*F.block a) := by rw [hu]; ring
         _ ≤ d*column a := by rw [F.factor ha]; gcongr
         _ ≤ _ := Nat.mul_le_mul db jb

def m (d e : ℕ) (a : Name) := a.2.1 * d.lcm e

theorem kept_cond {d e : ℕ} {a : Name} (ha : a ∈ F.names) (he : e ∈ (F.rest a).divisors)
    (hd : d.Coprime (F.block a)) : d.lcm (e*F.block a) = m d e a * a.1 * F.slotProd a := by
  have hh := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors he) (F.factor_spec ha).1
  have cp := Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul d e) (hd.mul_left hh)
  rw [← hh.lcm_eq_mul,← Nat.lcm_assoc,cp.lcm_eq_mul,m,block]; ring

/-- Units required by `ClassSmooth126.physical_phase`, in its block order. -/
theorem kept_units {p d e : ℕ} {a : Name} (hp : p.Prime) (above : F.cap < p) (ha : a ∈ F.names)
    (he : e ∈ (F.rest a).divisors) (hd : d.Coprime (F.block a)) :
    a.1.Coprime (F.slotProd a) ∧ (p*m d e a).Coprime a.1 ∧ (p*m d e a).Coprime (F.slotProd a) := by
  have sfB := (F.factor_spec ha).2.2; change Squarefree (a.1*(a.2.1*F.slotProd a)) at sfB
  obtain ⟨cq,_,sft⟩ := Nat.squarefree_mul_iff.mp sfB
  have ct := (Nat.squarefree_mul_iff.mp sft).1
  have hh := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors he) (F.factor_spec ha).1
  have cl := Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul d e) (hd.mul_left hh)
  have cB := Nat.Coprime.of_dvd_right ((F.factor ha ▸ dvd_mul_left (F.block a) (F.rest a)).trans (F.column_dvd_period (F.name_mem ha))) (F.owner_coprime hp above)
  have get {x : ℕ} (cp : x.Coprime (F.block a)) : x.Coprime a.1 ∧ x.Coprime (F.slotProd a) := by
    rw [block,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at cp; exact ⟨cp.1,cp.2.2⟩
  obtain ⟨cpq,cpn⟩ := get cB; obtain ⟨clq,cln⟩ := get cl
  obtain ⟨cqt,cqn⟩ := Nat.coprime_mul_iff_right.mp cq
  exact ⟨cqn,cpq.mul_left (cqt.symm.mul_left clq),cpn.mul_left (ct.mul_left cln)⟩

end Family
end
end Erdos970.Research.Surplus127
