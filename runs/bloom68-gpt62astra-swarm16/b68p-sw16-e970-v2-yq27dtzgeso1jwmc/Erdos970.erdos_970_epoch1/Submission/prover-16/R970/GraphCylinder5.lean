import Submission.R970.GraphEuler5F299

/-!
# Prime progression cylinders on a rational source

On a fixed signed cofactor `m`, we count actual terminal primes `P` with
`b ∣ m*P+a`. A coordinate hit means `(b:ℤ)*p ∣ a+m*P-b*c(p)`. Joint hits
at active primes form **one reduced class modulo b*d**, not just modulo the
lcm of the individual primes and b. In particular a prime dividing b has
conditional hit rate `1/p` on the compatible terminal primes.
-/
namespace Erdos970.GraphCylinder5
open Finset GraphEuler5
noncomputable section
attribute [local instance] Classical.propDecidable

def phase (c : ℕ → ℕ) (p : ℕ) : ZMod p := (c p : ZMod p)

def baseOK (a : ℤ) (b : ℕ) (m : ℤ) (P : ℕ) : Prop := (b:ℤ) ∣ m*P + a

def hits (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (m : ℤ) (P p : ℕ) : Prop :=
  (b:ℤ)*p ∣ a+m*P-(b:ℤ)*c p

private theorem zunit (x : ℤ) (q : ℕ) (hx : x.natAbs.Coprime q) : IsUnit (x : ZMod q) := by
  have h := (ZMod.isUnit_iff_coprime x.natAbs q).mpr hx
  rcases Int.natAbs_eq x with he | he
  · have hh : (x : ZMod q) = (x.natAbs : ZMod q) := by simpa only [Int.cast_natCast] using congr_arg (fun v : ℤ => (v : ZMod q)) he
    exact hh ▸ h
  · have hh : (x : ZMod q) = -(x.natAbs : ZMod q) := by simpa only [Int.cast_neg,Int.cast_natCast] using congr_arg (fun v : ℤ => (v : ZMod q)) he
    exact hh ▸ h.neg

private lemma hits_iff_of_base {a : ℤ} {b : ℕ} (hb : 0 < b) (c : ℕ → ℕ) {m : ℤ}
    {P : ℕ} (hB : baseOK a b m P) (p : ℕ) :
    hits a b c m P p ↔ (p:ℤ) ∣ ((m*(P:ℤ)+a)/(b:ℤ) - c p) := by
  have h := Int.ediv_mul_cancel hB
  have hb' : (b:ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  dsimp [hits]
  rw [show a+m*(P:ℤ)-(b:ℤ)*c p = (b:ℤ)*((m*P+a)/(b:ℤ)-c p) by linarith only [h]]
  exact Int.mul_dvd_mul_iff_left hb'

private theorem crt_test (d : ℕ) (c : ℕ → ℕ) :
    ∃ y : ℕ, ∀ p ∈ d.primeFactors, (p:ℤ) ∣ (y:ℤ)-c p := by
  let S := d.primeFactors
  let u := Nat.chineseRemainderOfFinset c id S (fun p h => Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors h))
    (fun p h q h' hn => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h) (Nat.prime_of_mem_primeFactors h')).mpr hn)
  exact ⟨u.val, fun p h => by
    have hh := (ZMod.natCast_eq_natCast_iff ..).mpr (u.property p h).symm
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (by exact_mod_cast hh)⟩

private theorem squarefree_dvd_int {d : ℕ} (hd : Squarefree d) {x : ℤ} :
    ((d:ℤ) ∣ x) ↔ ∀ p ∈ d.primeFactors, (p:ℤ) ∣ x := by
  constructor
  · exact fun h p hp => dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)) h
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne |>.isCoprime
    · exact h

private theorem raw_iff_joint {a m : ℤ} {b d : ℕ} (hb : 0 < b) (hd : Squarefree d)
    (c : ℕ → ℕ) {y : ℕ} (hy : ∀ p ∈ d.primeFactors, (p:ℤ) ∣ (y:ℤ)-c p) (P : ℕ) :
    (((b*d:ℕ):ℤ) ∣ m*P-((b:ℤ)*y-a)) ↔ baseOK a b m P ∧ ∀ p ∈ d.primeFactors, hits a b c m P p := by
  have hh : (b:ℤ) ∣ ((b*d:ℕ):ℤ) := by simp
  have hex (hB : baseOK a b m P) : (((b*d:ℕ):ℤ) ∣ m*P-((b:ℤ)*y-a)) ↔
      (d:ℤ) ∣ (m*P+a)/(b:ℤ)-y := by
    have h := Int.ediv_mul_cancel hB
    rw [Nat.cast_mul, show m*(P:ℤ)-((b:ℤ)*y-a) = (b:ℤ)*((m*P+a)/(b:ℤ)-y) by linarith only [h]]
    exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hb.ne')
  constructor
  · intro hdv
    have hbv := dvd_trans hh hdv
    have hB : baseOK a b m P := by
      dsimp [baseOK]; convert dvd_add hbv (dvd_mul_right (b:ℤ) (y:ℤ)) using 1 <;> first | ring | rfl
    refine ⟨hB, fun p hp => (hits_iff_of_base hb c hB p).2 ?_⟩
    have hz := (squarefree_dvd_int hd).mp ((hex hB).mp hdv) p hp
    convert dvd_add hz (hy p hp) using 1 <;> first | ring | rfl
  · rintro ⟨hB,h⟩
    apply (hex hB).mpr; apply (squarefree_dvd_int hd).mpr; intro p hp
    have hv := (hits_iff_of_base hb c hB p).mp (h p hp)
    convert dvd_sub hv (hy p hp) using 1 <;> first | ring | rfl

/-- There is a single *unit* test, even at ramified primes, for the whole
cylinder. The empty hit set (`d=1`) recovers the base progression. -/
theorem exists_unit_cylinder (a m : ℤ) (b d : ℕ) (c : ℕ → ℕ) (hb : 0 < b)
    (hd : Squarefree d) (ha : a.natAbs.Coprime b) (hm : m.natAbs.Coprime b)
    (hact : ∀ p ∈ d.primeFactors, ActiveAt a b m (phase c) p) :
    ∃ u : (ZMod (b*d))ˣ, ∀ P : ℕ, (P : ZMod (b*d)) = (u : ZMod (b*d)) ↔
      baseOK a b m P ∧ ∀ p ∈ d.primeFactors, hits a b c m P p := by
  obtain ⟨y,hy⟩ := crt_test d c
  have hm' : m.natAbs.Coprime (b*d) := hm.mul_right <| by
    apply Nat.coprime_of_dvd; intro p hp hpm hpd
    rcases hact p (hp.mem_primeFactors hpd hd.ne_zero) with hpb | hn
    · exact (hp.coprime_iff_not_dvd.mp (hm.symm.of_dvd_left hpb)) hpm
    · exact hn.1 (dvd_mul_of_dvd_right hpm b)
  let x : ℤ := (b:ℤ)*y-a
  have hx' : x.natAbs.Coprime (b*d) := by
    apply Nat.coprime_of_dvd; intro p hp hpx hpd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).2 (Int.natCast_dvd.mpr hpx)
    dsimp [x] at hz; push_cast at hz
    have hy' (hp' : p ∣ d) : (c p : ZMod p) = (y : ZMod p) := by
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr (hy p (hp.mem_primeFactors hp' hd.ne_zero)); exact_mod_cast h
    by_cases hpb : p ∣ b
    · rw [(ZMod.natCast_eq_zero_iff ..).mpr hpb, zero_mul, zero_sub, neg_eq_zero] at hz
      exact (hp.coprime_iff_not_dvd.mp (ha.symm.of_dvd_left hpb)) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz))
    · have hpd' : p ∣ d := (hp.dvd_mul.mp hpd).resolve_left hpb
      have hn := ((hact p (hp.mem_primeFactors hpd' hd.ne_zero)).resolve_left hpb).2
      exact hn (by dsimp [phase]; rw [hy' hpd']; exact sub_eq_zero.mp hz)
  let um := (zunit m (b*d) hm').unit
  let ux := (zunit x (b*d) hx').unit
  refine ⟨ux * um⁻¹,fun P => ?_⟩
  rw [← raw_iff_joint hb hd c hy]
  change (P:ZMod (b*d)) = ↑(ux * um⁻¹) ↔ ((b*d:ℕ):ℤ) ∣ m*(P:ℤ) - x
  have hcast : ((m*(P:ℤ):ℤ):ZMod (b*d)) = (P:ZMod (b*d)) * (um:ZMod (b*d)) := by simp [um,mul_comm]
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hcast, ← (zunit x (b*d) hx').unit_spec]
  change (P:ZMod (b*d)) = (ux : ZMod (b*d)) * ↑(um⁻¹) ↔ ↑ux = (P:ZMod (b*d)) * ↑um
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [h]; simp


private theorem not_dvd_prod_others {p : ℕ} {S : Finset ℕ} (hp : p.Prime) (h : p ∉ S)
    (hs : ∀ q ∈ S, q.Prime) : ¬p ∣ ∏ q ∈ S, q := by
  intro hv
  obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff ..).mp hv
  exact h ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdq ▸ hq)

/-- Totient of the genuine joint modulus, with repeated factors of `b` left intact. -/
theorem totient_cylinder (b : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (b*(∏ p ∈ S, p)).totient = b.totient * ∏ p ∈ S, den b p := by
  induction S using Finset.induction with
  | empty => simp
  | insert p S hp ih =>
    have hps : p.Prime := hs _ (mem_insert_self ..)
    have hs' q (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hnp := not_dvd_prod_others hps hp hs'
    rw [prod_insert hp, prod_insert hp, mul_left_comm b p]
    by_cases hb : p ∣ b
    · rw [Nat.totient_mul_of_prime_of_dvd hps (dvd_mul_of_dvd_left hb _), ih hs', den_of_dvd hb]
      ring
    · rw [Nat.totient_mul_of_prime_of_not_dvd hps (by simpa [hps.dvd_mul,hb] using hnp), ih hs', den_of_not_dvd hb]
      ring

theorem model_eq_ratio (b d : ℕ) (hb : 0 < b) (hd : Squarefree d) :
    (FundamentalUnits.model (den b) d) = (b.totient : ℝ) / (b*d).totient := by
  have h := totient_cylinder b d.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  have hphi : (b.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hb).ne'
  rw [h, Nat.cast_mul, div_mul_eq_div_div, div_self hphi]
  simp only [FundamentalUnits.model, FundamentalUnits.g, EulerBridge.recip, one_div,
    ← Finset.prod_inv_distrib, Nat.cast_prod]

/-- Prime bag restricted to the base unit class; integrality is not assumed for
all the primes in the original terminal interval. -/
def baseBag (Pr : Finset ℕ) (a : ℤ) (b : ℕ) (m : ℤ) := Pr.filter (baseOK a b m)

def labels (S : Finset ℕ) (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (m : ℤ) (P : ℕ) : Finset ℕ :=
  S.filter (hits a b c m P)

def unitCount (Pr : Finset ℕ) (d : ℕ) (u : (ZMod d)ˣ) :=
  (Pr.filter (fun P : ℕ => (P : ZMod d) = u)).card

/-- Translate unit-prime-window discrepancies to f299's mixed-rate model; this
identity of *incidences* includes the empty support term. -/
theorem forced_discrepancy (Pr S : Finset ℕ) {a m : ℤ} {b : ℕ} (c : ℕ → ℕ)
    (hb : 0<b) (ha : a.natAbs.Coprime b) (hm : m.natAbs.Coprime b)
    (hact : ∀ p ∈ S, ActiveAt a b m (phase c) p) {D : ℕ} {mass err : ℝ}
    (hsw : ∀ d : ℕ, Squarefree d → d.primeFactors ⊆ S → d ≤ D → ∀ u : (ZMod (b*d))ˣ,
      |(unitCount Pr (b*d) u : ℝ) - mass / (b*d).totient| ≤ err)
    (d : ℕ) (hd : Squarefree d) (hsub : d.primeFactors ⊆ S) (hle : d ≤ D) :
    |Fundamental.forced (baseBag Pr a b m) (fun _ => 1) (labels S a b c m) d -
      (mass / b.totient) * FundamentalUnits.model (den b) d| ≤ err := by
  obtain ⟨u,hu⟩ := exists_unit_cylinder a m b d c hb hd ha hm (fun p hp => hact p (hsub hp))
  have hset : (baseBag Pr a b m).filter (fun P => d.primeFactors ⊆ labels S a b c m P) =
      Pr.filter (fun P : ℕ => (P : ZMod (b*d)) = u) := by
    ext P
    simp only [baseBag,mem_filter,hu]
    simp only [subset_iff,labels,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2,fun p hp => (h.2 hp).2⟩,
      fun h => ⟨⟨h.1,h.2.1⟩,fun p hp => ⟨hsub hp,h.2.2 p hp⟩⟩⟩
  have hφ : (b.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hb).ne'
  rw [Fundamental.forced,Fundamental.weighted,model_eq_ratio b d hb hd]
  simp only [one_mul,Fundamental.allHit,sum_boole,hset]
  rw [show mass / ↑b.totient * (↑b.totient / ↑(b*d).totient) = mass / ↑(b*d).totient by field_simp]
  exact hsw d hd hsub hle u

end
end Erdos970.GraphCylinder5
