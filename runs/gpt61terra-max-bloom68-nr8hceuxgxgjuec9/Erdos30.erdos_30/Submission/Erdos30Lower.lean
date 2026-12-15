import FormalConjecturesUtil
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! Cyclic Ruzsa Sidon sets and bounds for Erdos 30. -/

set_option linter.style.haveILetI false

namespace Erdos30Partial

/-- Equality of sum and product determines a multiset of two elements in a domain. -/
lemma field_sum_prod_pair {K : Type*} [Field K] {a b c d : K}
    (hsum : a+b = c+d) (hprod : a*b = c*d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hz : (a-c)*(a-d)=0 := by
    linear_combination a*hsum - hprod
  rcases mul_eq_zero.mp hz with hac | had
  · have hac' := sub_eq_zero.mp hac
    left
    constructor
    · exact hac'
    · linear_combination hsum - hac'
  · have had' := sub_eq_zero.mp had
    right
    constructor
    · exact had'
    · linear_combination hsum - had'

/-- Chinese remainder pairing of the index with a primitive-root power. -/
noncomputable def ruzsaResidue (m p : ℕ) (hc : m.Coprime p)
    (g : (ZMod p)ˣ) (i : ℕ) : ZMod (m*p) :=
  (ZMod.chineseRemainder hc).symm ((i : ZMod m), ((g ^ i : (ZMod p)ˣ) : ZMod p))

lemma ruzsa_pair {m p : ℕ} (hc : m.Coprime p) (hp : p.Prime)
    (g : (ZMod p)ˣ) (hg : orderOf g = m)
    {a b c d : ℕ} (ha : a < m) (hb : b < m) (hc' : c < m) (hd : d < m)
    (heq : ruzsaResidue m p hc g a + ruzsaResidue m p hc g b =
      ruzsaResidue m p hc g c + ruzsaResidue m p hc g d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  letI : Fact p.Prime := ⟨hp⟩
  have heq' := congrArg (ZMod.chineseRemainder hc) heq
  simp only [map_add, ruzsaResidue, RingEquiv.apply_symm_apply, Prod.mk_add_mk] at heq'
  have h1 := congrArg Prod.fst heq'
  have h2 := congrArg Prod.snd heq'
  have hexp : a+b ≡ c+d [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff (a+b) (c+d) m).1
    simpa only [Nat.cast_add] using h1
  have hgu : g^(a+b) = g^(c+d) := by
    apply pow_eq_pow_iff_modEq.mpr
    simpa only [hg] using hexp
  have hsum : (g : ZMod p)^a + (g : ZMod p)^b = (g : ZMod p)^c + (g : ZMod p)^d := by
    simpa only [Units.val_pow_eq_pow_val] using h2
  have hprod : (g : ZMod p)^a * (g : ZMod p)^b =
      (g : ZMod p)^c * (g : ZMod p)^d := by
    have hv := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hgu
    simpa only [pow_add, Units.val_mul, Units.val_pow_eq_pow_val] using hv
  have hinj {i j : ℕ} (hi : i < m) (hj : j < m)
      (h : (g : ZMod p)^i = (g : ZMod p)^j) : i = j := by
    apply pow_injOn_Iio_orderOf (x := g) (by simpa [hg] using hi) (by simpa [hg] using hj)
    apply Units.val_injective
    simpa only [Units.val_pow_eq_pow_val] using h
  rcases field_sum_prod_pair hsum hprod with hh | hh
  · exact Or.inl ⟨hinj ha hc' hh.1, hinj hb hd hh.2⟩
  · exact Or.inr ⟨hinj ha hd hh.1, hinj hb hc' hh.2⟩


noncomputable def ruzsaRuler (m p : ℕ) (hc : m.Coprime p)
    (g : (ZMod p)ˣ) : Finset ℕ :=
  (Finset.range m).image (fun i => (ruzsaResidue m p hc g i).val + 1)

lemma ruzsaRuler_sidon {m p : ℕ} (hm : 0 < m) (hc : m.Coprime p) (hp : p.Prime)
    (g : (ZMod p)ˣ) (hg : orderOf g = m) :
    IsSidon (ruzsaRuler m p hc g : Set ℕ) := by
  letI : NeZero (m*p) := ⟨(Nat.mul_pos hm hp.pos).ne'⟩
  intro x hx y hy z hz w hw heq
  change x ∈ ruzsaRuler m p hc g at hx
  change y ∈ ruzsaRuler m p hc g at hy
  change z ∈ ruzsaRuler m p hc g at hz
  change w ∈ ruzsaRuler m p hc g at hw
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨c, hc', rfl⟩
  rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨d, hd, rfl⟩
  simp only [Finset.mem_range] at ha hb hc' hd
  have heq' : (ruzsaResidue m p hc g a).val + (ruzsaResidue m p hc g b).val =
      (ruzsaResidue m p hc g c).val + (ruzsaResidue m p hc g d).val := by omega
  have heqMod : ruzsaResidue m p hc g a + ruzsaResidue m p hc g b =
      ruzsaResidue m p hc g c + ruzsaResidue m p hc g d := by
    have h := congrArg (fun k : ℕ => (k : ZMod (m*p))) heq'
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using h
  rcases ruzsa_pair hc hp g hg ha hb hc' hd heqMod with hh | hh
  · left; simp [hh.1, hh.2]
  · right; simp [hh.1, hh.2]

lemma ruzsaRuler_card {m p : ℕ} (hm : 0 < m) (hc : m.Coprime p) (hp : p.Prime)
    (g : (ZMod p)ˣ) (hg : orderOf g = m) : (ruzsaRuler m p hc g).card = m := by
  letI : NeZero (m*p) := ⟨(Nat.mul_pos hm hp.pos).ne'⟩
  have hi : Set.InjOn (fun i => (ruzsaResidue m p hc g i).val + 1)
      (Finset.range m : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have heq' : (ruzsaResidue m p hc g a).val = (ruzsaResidue m p hc g b).val := by omega
    have heqMod : ruzsaResidue m p hc g a = ruzsaResidue m p hc g b :=
      ZMod.val_injective (m*p) heq'
    have hs : ruzsaResidue m p hc g a + ruzsaResidue m p hc g 0 =
        ruzsaResidue m p hc g b + ruzsaResidue m p hc g 0 := by rw [heqMod]
    have ha' : a < m := Finset.mem_range.mp ha
    have hb' : b < m := Finset.mem_range.mp hb
    rcases ruzsa_pair hc hp g hg ha' hm hb' hm hs with hh | hh
    · exact hh.1
    · omega
  simpa only [ruzsaRuler, Finset.card_range] using Finset.card_image_of_injOn hi

lemma ruzsaRuler_subset {m p : ℕ} (hm : 0 < m) (hc : m.Coprime p) (hp : p.Prime)
    (g : (ZMod p)ˣ) : ruzsaRuler m p hc g ⊆ Finset.Icc 1 (m*p) := by
  letI : NeZero (m*p) := ⟨(Nat.mul_pos hm hp.pos).ne'⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  apply Finset.mem_Icc.mpr
  constructor
  · omega
  · have h := ZMod.val_lt (ruzsaResidue m p hc g i)
    omega


lemma exists_mod_prime_generator {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]

lemma sidon_card_le_max {A B : Finset ℕ} (hsub : A ⊆ B)
    (hs : IsSidon (A : Set ℕ)) : A.card ≤ Finset.maxSidonSubsetCard B := by
  unfold Finset.maxSidonSubsetCard
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hs⟩

theorem ruzsa_lower_bound {p : ℕ} (hp : p.Prime) :
    p-1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (p^2-p)) := by
  have hm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hc : (p-1).Coprime p := by
    apply (Nat.coprime_self_sub_left (by omega : 1 ≤ p)).mpr
    exact Nat.coprime_one_left p
  obtain ⟨g, hg⟩ := exists_mod_prime_generator hp
  have h := sidon_card_le_max (ruzsaRuler_subset hm hc hp g) (ruzsaRuler_sidon hm hc hp g hg)
  rw [ruzsaRuler_card hm hc hp g hg] at h
  have heq : (p-1)*p = p^2-p := by simp [Nat.sub_mul, pow_two]
  simpa only [heq] using h


noncomputable abbrev htest (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

lemma ruzsa_near_sqrt {p : ℕ} (hp : p.Prime) :
    Real.sqrt (((p^2-p : ℕ) : ℝ)) - 1 ≤ (htest (p^2-p) : ℝ) := by
  have hB := ruzsa_lower_bound hp
  change p-1 ≤ htest (p^2-p) at hB
  have hBr : ((p-1 : ℕ) : ℝ) ≤ (htest (p^2-p) : ℝ) := by exact_mod_cast hB
  have hN : p^2-p ≤ p^2 := Nat.sub_le ..
  have hNr : ((p^2-p : ℕ) : ℝ) ≤ (p : ℝ)^2 := by exact_mod_cast hN
  have hsqrt := Real.sqrt_le_sqrt hNr
  rw [Real.sqrt_sq (Nat.cast_nonneg p)] at hsqrt
  have hsub : ((p-1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    have hn : p-1+1=p := Nat.sub_add_cancel (by have := hp.one_lt; omega : 1 ≤ p)
    exact_mod_cast hn
  linarith

theorem arbitrarily_large_n_near_sqrt (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ Real.sqrt (N : ℝ) - 1 ≤ (htest N : ℝ) := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (M+2)
  refine ⟨p^2-p, ?_, ruzsa_near_sqrt hp⟩
  apply Nat.le_sub_of_add_le
  nlinarith [hp.one_lt]


lemma maxSidon_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    Finset.maxSidonSubsetCard A ≤ Finset.maxSidonSubsetCard B := by
  unfold Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro C hC
  obtain ⟨hsub, hsidon⟩ := Finset.mem_filter.mp hC
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsub).trans hAB), hsidon⟩

lemma htest_monotone : Monotone htest := by
  intro a b hab
  apply maxSidon_mono
  exact Finset.Icc_subset_Icc le_rfl hab

theorem htest_tends_to_infinity : Filter.Tendsto htest Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro M
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (M+1)
  apply Filter.eventually_atTop.mpr
  refine ⟨p^2-p, ?_⟩
  intro n hn
  calc
    M ≤ p-1 := by omega
    _ ≤ htest (p^2-p) := ruzsa_lower_bound hp
    _ ≤ htest n := htest_monotone hn

open scoped Pointwise

/-- A k-point subset of a cyclic group of order v has a gap of length k
if k² < v. Rotate that gap away so all points lie in the first v-k residues. -/
lemma rotate_away_gap {v k : ℕ} (hv : 0 < v) (A : Finset (ZMod v))
    (hcard : A.card = k) (hkv : k*k < v) :
    ∃ shift : ZMod v, ∀ a ∈ A, (a - shift).val < v-k := by
  letI : NeZero v := ⟨hv.ne'⟩
  let B : Finset (ZMod v) := (Finset.range k).image (fun i : ℕ => (i : ZMod v))
  have hB : B.card ≤ k := by
    exact Finset.card_image_le.trans (by simp)
  have hAB : (A+B).card < v := by
    have h := Finset.card_add_le (s := A) (t := B)
    rw [hcard] at h
    have hmul := Nat.mul_le_mul_left k hB
    omega
  have hc : ∃ c : ZMod v, c ∉ A+B := by
    by_contra h
    push Not at h
    have hall : A+B = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [hall, Finset.card_univ, ZMod.card] at hAB
    omega
  obtain ⟨c, hc⟩ := hc
  refine ⟨c+1, ?_⟩
  intro a ha
  by_contra hbound
  have hs : v-k ≤ (a-(c+1)).val := Nat.le_of_not_gt hbound
  have hlt : (a-(c+1)).val < v := ZMod.val_lt _
  let b := v - ((a-(c+1)).val + 1)
  have hb : b < k := by dsimp [b]; omega
  have hbmem : (b : ZMod v) ∈ B := by
    exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩
  have hbeq : (b : ZMod v) = c-a := by
    dsimp [b]
    rw [Nat.cast_sub (by omega : (a-(c+1)).val + 1 ≤ v), Nat.cast_add,
        ZMod.natCast_self, ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  have hmem : c ∈ A+B := by
    apply Finset.mem_add.mpr
    refine ⟨a, ha, b, hbmem, ?_⟩
    rw [hbeq]
    abel
  exact hc hmem


lemma ruzsaResidue_injOn {m p : ℕ} (hm : 0 < m) (hc : m.Coprime p)
    (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g = m) :
    Set.InjOn (ruzsaResidue m p hc g) (Finset.range m : Set ℕ) := by
  intro a ha b hb heq
  have heq' : ruzsaResidue m p hc g a + ruzsaResidue m p hc g 0 =
      ruzsaResidue m p hc g b + ruzsaResidue m p hc g 0 := by rw [heq]
  rcases ruzsa_pair hc hp g hg (Finset.mem_range.mp ha) hm (Finset.mem_range.mp hb) hm heq' with hh | hh
  · exact hh.1
  · omega

noncomputable def ruzsaShiftedRuler (m p : ℕ) (hc : m.Coprime p)
    (g : (ZMod p)ˣ) (shift : ZMod (m*p)) : Finset ℕ :=
  (Finset.range m).image (fun i => (ruzsaResidue m p hc g i - shift).val + 1)

lemma ruzsaShiftedRuler_sidon {m p : ℕ} (hm : 0 < m) (hc : m.Coprime p) (hp : p.Prime)
    (g : (ZMod p)ˣ) (hg : orderOf g = m) (shift : ZMod (m*p)) :
    IsSidon (ruzsaShiftedRuler m p hc g shift : Set ℕ) := by
  letI : NeZero (m*p) := ⟨(Nat.mul_pos hm hp.pos).ne'⟩
  intro x hx y hy z hz w hw heq
  change x ∈ ruzsaShiftedRuler m p hc g shift at hx
  change y ∈ ruzsaShiftedRuler m p hc g shift at hy
  change z ∈ ruzsaShiftedRuler m p hc g shift at hz
  change w ∈ ruzsaShiftedRuler m p hc g shift at hw
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨c, hc', rfl⟩
  rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨d, hd, rfl⟩
  simp only [Finset.mem_range] at ha hb hc' hd
  have heq' : (ruzsaResidue m p hc g a - shift).val + (ruzsaResidue m p hc g b - shift).val =
      (ruzsaResidue m p hc g c - shift).val + (ruzsaResidue m p hc g d - shift).val := by omega
  have heqMod : ruzsaResidue m p hc g a + ruzsaResidue m p hc g b =
      ruzsaResidue m p hc g c + ruzsaResidue m p hc g d := by
    have h := congrArg (fun k : ℕ => (k : ZMod (m*p))) heq'
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h
    calc
      _ = (ruzsaResidue m p hc g a - shift) + (ruzsaResidue m p hc g b - shift) + 2*shift := by ring
      _ = (ruzsaResidue m p hc g c - shift) + (ruzsaResidue m p hc g d - shift) + 2*shift := by rw [h]
      _ = _ := by ring
  rcases ruzsa_pair hc hp g hg ha hb hc' hd heqMod with hh | hh
  · left; simp [hh.1, hh.2]
  · right; simp [hh.1, hh.2]

lemma ruzsaShiftedRuler_card {m p : ℕ} (hm : 0 < m) (hc : m.Coprime p) (hp : p.Prime)
    (g : (ZMod p)ˣ) (hg : orderOf g = m) (shift : ZMod (m*p)) :
    (ruzsaShiftedRuler m p hc g shift).card = m := by
  letI : NeZero (m*p) := ⟨(Nat.mul_pos hm hp.pos).ne'⟩
  have hi : Set.InjOn (fun i => (ruzsaResidue m p hc g i - shift).val + 1)
      (Finset.range m : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have hv : (ruzsaResidue m p hc g a - shift).val = (ruzsaResidue m p hc g b - shift).val := by omega
    have hs := ZMod.val_injective (m*p) hv
    have hr : ruzsaResidue m p hc g a = ruzsaResidue m p hc g b := by
      have := congrArg (fun x => x + shift) hs
      simpa only [sub_add_cancel] using this
    exact ruzsaResidue_injOn hm hc hp g hg ha hb hr
  simpa only [ruzsaShiftedRuler, Finset.card_range] using Finset.card_image_of_injOn hi

lemma ruzsaShiftedRuler_subset {m p n : ℕ} (hc : m.Coprime p) (g : (ZMod p)ˣ)
    (shift : ZMod (m*p)) (hshift : ∀ i < m, (ruzsaResidue m p hc g i-shift).val < n) :
    ruzsaShiftedRuler m p hc g shift ⊆ Finset.Icc 1 n := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  have hb := hshift i (Finset.mem_range.mp hi)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩


/-- Every prime p yields p−1 Sidon elements in [1,(p−1)²]. -/
theorem ruzsa_square_lower_bound {p : ℕ} (hp : p.Prime) :
    p-1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p-1)^2)) := by
  let m := p-1
  have hm : 0 < m := Nat.sub_pos_of_lt hp.one_lt
  have hc : m.Coprime p := by
    dsimp [m]
    exact (Nat.coprime_self_sub_left (by have := hp.one_lt; omega : 1 ≤ p)).mpr (Nat.coprime_one_left p)
  have hmplus : m+1=p := Nat.sub_add_cancel (by have := hp.one_lt; omega)
  have hkv : m*m < m*p := Nat.mul_lt_mul_of_pos_left (by omega) hm
  have hlength : m*p-m=m^2 := by
    have hh : m*p=m^2+m := by rw [← hmplus]; ring
    rw [hh]
    simp
  letI : NeZero (m*p) := ⟨(Nat.mul_pos hm hp.pos).ne'⟩
  obtain ⟨g, hg⟩ := exists_mod_prime_generator hp
  have hg' : orderOf g = m := hg
  let D : Finset (ZMod (m*p)) := (Finset.range m).image (ruzsaResidue m p hc g)
  have hD : D.card = m := by
    have h := Finset.card_image_of_injOn (ruzsaResidue_injOn hm hc hp g hg')
    simpa only [D, Finset.card_range] using h
  obtain ⟨shift, hshift⟩ := rotate_away_gap (Nat.mul_pos hm hp.pos) D hD hkv
  have hshift' : ∀ i < m, (ruzsaResidue m p hc g i - shift).val < m^2 := by
    intro i hi
    have hiD : ruzsaResidue m p hc g i ∈ D := by
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have h := hshift _ hiD
    rwa [hlength] at h
  have h := sidon_card_le_max (ruzsaShiftedRuler_subset hc g shift hshift')
    (ruzsaShiftedRuler_sidon hm hc hp g hg' shift)
  rw [ruzsaShiftedRuler_card hm hc hp g hg' shift] at h
  exact h


lemma prime_square_nonnegative {p : ℕ} (hp : p.Prime) :
    Real.sqrt ((((p-1)^2 : ℕ)) : ℝ) ≤ (htest ((p-1)^2) : ℝ) := by
  have hB := ruzsa_square_lower_bound hp
  change p-1 ≤ htest ((p-1)^2) at hB
  have hBr : ((p-1 : ℕ) : ℝ) ≤ (htest ((p-1)^2) : ℝ) := by exact_mod_cast hB
  have hsqrt : Real.sqrt ((((p-1)^2 : ℕ)) : ℝ) = ((p-1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  linarith

theorem arbitrarily_large_n_nonnegative (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ Real.sqrt (N : ℝ) ≤ (htest N : ℝ) := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (M+2)
  refine ⟨(p-1)^2, ?_, prime_square_nonnegative hp⟩
  have hpm : M ≤ p-1 := by omega
  have hm : 1 ≤ p-1 := Nat.le_sub_one_of_lt hp.one_lt
  nlinarith


/-- A uniform (but non-sharp) explicit lower bound obtained from Bertrand. -/
theorem half_nat_sqrt_lower (N : ℕ) : Nat.sqrt N / 2 ≤ htest N := by
  let k := Nat.sqrt N / 2
  by_cases hk : k = 0
  · change k ≤ htest N
    rw [hk]
    exact Nat.zero_le _
  · obtain ⟨p, hp, hkp, hpk⟩ := Nat.bertrand k hk
    have hs : p-1 ≤ Nat.sqrt N := by
      have hd := Nat.div_mul_le_self (Nat.sqrt N) 2
      dsimp [k] at hpk
      omega
    have hle : (p-1)^2 ≤ N := Nat.le_sqrt'.mp hs
    calc
      Nat.sqrt N / 2 = k := rfl
      _ ≤ p-1 := by omega
      _ ≤ htest ((p-1)^2) := ruzsa_square_lower_bound hp
      _ ≤ htest N := htest_monotone hle



lemma htest_succ_le (N : ℕ) : htest (N+1) ≤ htest N + 1 := by
  unfold htest Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro A hA
  change A.card ≤ htest N + 1
  obtain ⟨hsub, hsidon⟩ := Finset.mem_filter.mp hA
  have hsub' : A ⊆ Finset.Icc 1 (N+1) := Finset.mem_powerset.mp hsub
  have herase : A.erase (N+1) ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨hne, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub' hxA)
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hsidon' : IsSidon (↑(A.erase (N+1)) : Set ℕ) :=
    Set.IsSidon.subset hsidon (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  have hcard : (A.erase (N+1)).card ≤ htest N := sidon_card_le_max herase hsidon'
  by_cases hlast : N+1 ∈ A
  · have hh := Finset.card_erase_add_one hlast
    omega
  · have hh : A.erase (N+1) = A := Finset.erase_eq_of_notMem hlast
    rw [hh] at hcard
    omega

/-- A prime near `sqrt N + 1` gives a quantitative lower bound. -/
theorem lower_from_nearby_prime {N p d : ℕ} (hp : p.Prime)
    (hp_le : p - 1 ≤ Nat.sqrt N) (hgap : Nat.sqrt N ≤ p - 1 + d) :
    Nat.sqrt N ≤ htest N + d := by
  have hN : (p - 1)^2 ≤ N := Nat.le_sqrt'.mp hp_le
  have hcard : p - 1 ≤ htest N :=
    (ruzsa_square_lower_bound hp).trans (htest_monotone hN)
  omega

/-- The Bertrand-based lower bound expressed over the reals. -/
theorem real_half_sqrt_lower (N : ℕ) :
    Real.sqrt (N : ℝ) / 2 - 1 ≤ (htest N : ℝ) := by
  have hn : Nat.sqrt N ≤ 2 * (Nat.sqrt N / 2) + 1 := by omega
  have hr : (Nat.sqrt N : ℝ) ≤ 2 * ((Nat.sqrt N / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hn
  have hc : ((Nat.sqrt N / 2 : ℕ) : ℝ) ≤ (htest N : ℝ) := by
    exact_mod_cast half_nat_sqrt_lower N
  have hs := Real.real_sqrt_le_nat_sqrt_succ (a := N)
  linarith

/-- A nearby prime gives the corresponding real-valued lower estimate. -/
theorem real_lower_from_nearby_prime {N p d : ℕ} (hp : p.Prime)
    (hp_le : p - 1 ≤ Nat.sqrt N)
    (hgap : Nat.sqrt N ≤ p - 1 + d) :
    Real.sqrt (N : ℝ) ≤ (htest N : ℝ) + (d : ℝ) + 1 := by
  have hc : (Nat.sqrt N : ℝ) ≤ (htest N : ℝ) + (d : ℝ) := by
    exact_mod_cast lower_from_nearby_prime hp hp_le hgap
  have hs := Real.real_sqrt_le_nat_sqrt_succ (a := N)
  linarith

/- Cyclic arc averaging and two-sided prime-gap transfer. -/

noncomputable def arcSelection {v : ℕ} (D : Finset (ZMod v)) (shift : ZMod v) (n : ℕ) :
    Finset (ZMod v) := D.filter (fun a => (a - shift).val < n)

noncomputable def arcRuler {v : ℕ} (D : Finset (ZMod v)) (shift : ZMod v) (n : ℕ) :
    Finset ℕ := (arcSelection D shift n).image (fun a => (a - shift).val + 1)

lemma arc_shift_card {v n : ℕ} [NeZero v] (hn : n ≤ v) (a : ZMod v) :
    ((Finset.univ : Finset (ZMod v)).filter (fun shift => (a - shift).val < n)).card = n := by
  calc
    _ = (Finset.range n).card := by
      apply Finset.card_bij (fun s _ => (a-s).val)
      · intro s hs
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      · intro s1 h1 s2 h2 heq
        have hh : a-s1 = a-s2 := ZMod.val_injective v heq
        have hx := congrArg (fun z : ZMod v => a-z) hh
        simpa only [sub_sub_self] using hx
      · intro j hj
        have hjlt : j < v := (Finset.mem_range.mp hj).trans_le hn
        refine ⟨a - (j : ZMod v), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_sub_self]
          rw [ZMod.val_natCast_of_lt hjlt]
          exact Finset.mem_range.mp hj
        · simp only [sub_sub_self]
          exact ZMod.val_natCast_of_lt hjlt
    _ = n := Finset.card_range n

lemma arcRuler_sidon {v n : ℕ} (hv : 0 < v) (D : Finset (ZMod v))
    (hs : IsSidon (D : Set (ZMod v))) (shift : ZMod v) :
    IsSidon (arcRuler D shift n : Set ℕ) := by
  letI : NeZero v := ⟨hv.ne'⟩
  intro x hx y hy z hz w hw heq
  change x ∈ arcRuler D shift n at hx
  change y ∈ arcRuler D shift n at hy
  change z ∈ arcRuler D shift n at hz
  change w ∈ arcRuler D shift n at hw
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
  rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨d, hd, rfl⟩
  have ha' : a ∈ D := (Finset.mem_filter.mp ha).1
  have hb' : b ∈ D := (Finset.mem_filter.mp hb).1
  have hc' : c ∈ D := (Finset.mem_filter.mp hc).1
  have hd' : d ∈ D := (Finset.mem_filter.mp hd).1
  have heq' : (a-shift).val + (b-shift).val = (c-shift).val + (d-shift).val := by omega
  have heqMod : a + b = c + d := by
    have h := congrArg (fun k : ℕ => (k : ZMod v)) heq'
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h
    calc
      _ = (a-shift) + (b-shift) + 2*shift := by ring
      _ = (c-shift) + (d-shift) + 2*shift := by rw [h]
      _ = _ := by ring
  rcases hs a ha' c hc' b hb' d hd' heqMod with hh | hh
  · left; simp [hh.1, hh.2]
  · right; simp [hh.1, hh.2]

lemma arcRuler_subset {v n : ℕ} (D : Finset (ZMod v)) (shift : ZMod v) :
    arcRuler D shift n ⊆ Finset.Icc 1 n := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  have hh := (Finset.mem_filter.mp ha).2
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma arcRuler_card {v n : ℕ} (hv : 0 < v) (D : Finset (ZMod v)) (shift : ZMod v) :
    (arcRuler D shift n).card = (arcSelection D shift n).card := by
  letI : NeZero v := ⟨hv.ne'⟩
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  change (a-shift).val+1 = (b-shift).val+1 at heq
  have hv' : (a-shift).val = (b-shift).val := by omega
  have hh := ZMod.val_injective v hv'
  have hx := congrArg (fun z : ZMod v => z+shift) hh
  simpa only [sub_add_cancel] using hx

lemma arcSelection_card_le {v n : ℕ} (hv : 0 < v) (D : Finset (ZMod v))
    (hs : IsSidon (D : Set (ZMod v))) (shift : ZMod v) :
    (arcSelection D shift n).card ≤ htest n := by
  have h := sidon_card_le_max (arcRuler_subset (n := n) D shift)
    (arcRuler_sidon (n := n) hv D hs shift)
  rw [arcRuler_card hv] at h
  exact h

lemma arcSelection_sum {v n : ℕ} [NeZero v] (hn : n ≤ v) (D : Finset (ZMod v)) :
    (∑ shift : ZMod v, (arcSelection D shift n).card) = n * D.card := by
  classical
  calc
    _ = ∑ shift : ZMod v, ∑ a ∈ D, if (a-shift).val < n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro shift hshift
      simp only [arcSelection, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ a ∈ D, ∑ shift : ZMod v, if (a-shift).val < n then 1 else 0 := Finset.sum_comm
    _ = ∑ a ∈ D, n := by
      apply Finset.sum_congr rfl
      intro a ha
      have hh := arc_shift_card (n := n) hn a
      simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using hh
    _ = n * D.card := by simp [Nat.mul_comm]

/-- Any cyclic Sidon set yields a dense ordinary Sidon subset in some arc. -/
theorem cyclic_sidon_arc_lower {v n : ℕ} (hv : 0 < v) (hn : n ≤ v)
    (D : Finset (ZMod v)) (hs : IsSidon (D : Set (ZMod v))) :
    n * D.card ≤ v * htest n := by
  letI : NeZero v := ⟨hv.ne'⟩
  calc
    _ = ∑ shift : ZMod v, (arcSelection D shift n).card := (arcSelection_sum hn D).symm
    _ ≤ ∑ _shift : ZMod v, htest n := by
      apply Finset.sum_le_sum
      intro shift hshift
      exact arcSelection_card_le hv D hs shift
    _ = v * htest n := by simp [ZMod.card]


noncomputable def ruzsaModSet (m p : ℕ) (hc : m.Coprime p)
    (g : (ZMod p)ˣ) : Finset (ZMod (m*p)) :=
  (Finset.range m).image (ruzsaResidue m p hc g)

lemma ruzsaModSet_card {m p : ℕ} (hm : 0 < m) (hc : m.Coprime p)
    (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g = m) :
    (ruzsaModSet m p hc g).card = m := by
  have hh := Finset.card_image_of_injOn (ruzsaResidue_injOn hm hc hp g hg)
  simpa only [ruzsaModSet, Finset.card_range] using hh

lemma ruzsaModSet_sidon {m p : ℕ} (hc : m.Coprime p) (hp : p.Prime)
    (g : (ZMod p)ˣ) (hg : orderOf g = m) :
    IsSidon (ruzsaModSet m p hc g : Set (ZMod (m*p))) := by
  intro x hx y hy z hz w hw heq
  change x ∈ ruzsaModSet m p hc g at hx
  change y ∈ ruzsaModSet m p hc g at hy
  change z ∈ ruzsaModSet m p hc g at hz
  change w ∈ ruzsaModSet m p hc g at hw
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨c, hc', rfl⟩
  rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨d, hd, rfl⟩
  simp only [Finset.mem_range] at ha hb hc' hd
  rcases ruzsa_pair hc hp g hg ha hb hc' hd heq with hh | hh
  · left; simp [hh.1, hh.2]
  · right; simp [hh.1, hh.2]

/-- For each short interval length, a cut of a Ruzsa set has density at least 1/p. -/
theorem ruzsa_arc_lower {N p : ℕ} (hp : p.Prime) (hN : N ≤ (p-1)*p) :
    N ≤ p * htest N := by
  let m := p-1
  have hm : 0 < m := Nat.sub_pos_of_lt hp.one_lt
  have hc : m.Coprime p := by
    dsimp [m]
    exact (Nat.coprime_self_sub_left (by have := hp.one_lt; omega : 1 ≤ p)).mpr
      (Nat.coprime_one_left p)
  obtain ⟨g, hg⟩ := exists_mod_prime_generator hp
  have hg' : orderOf g = m := hg
  have h := cyclic_sidon_arc_lower (Nat.mul_pos hm hp.pos) hN
    (ruzsaModSet m p hc g) (ruzsaModSet_sidon hc hp g hg')
  rw [ruzsaModSet_card hm hc hp g hg'] at h
  have h' : m*N ≤ m*(p*htest N) := by nlinarith [h]
  exact Nat.le_of_mul_le_mul_left h' hm

theorem real_ruzsa_arc_lower {N p : ℕ} (hp : p.Prime) (hN : N ≤ (p-1)*p) :
    (N : ℝ) / (p : ℝ) ≤ (htest N : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  apply (div_le_iff₀ hp0).mpr
  have hr : (N : ℝ) ≤ (p : ℝ) * (htest N : ℝ) := by
    exact_mod_cast ruzsa_arc_lower hp hN
  simpa only [mul_comm] using hr


/-- A prime below the square root gives its square-cut Ruzsa set. -/
lemma real_lower_from_prime_below {N p : ℕ} (hp : p.Prime)
    (hbelow : (p : ℝ) ≤ Real.sqrt (N : ℝ)) :
    (p : ℝ) - 1 ≤ (htest N : ℝ) := by
  have hs := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
  have hlt : (p : ℝ) < (Nat.sqrt N : ℝ) + 1 := lt_of_le_of_lt hbelow hs
  have hnat : p < Nat.sqrt N + 1 := by exact_mod_cast hlt
  have hm : p - 1 ≤ Nat.sqrt N := by omega
  have hN : (p - 1)^2 ≤ N := Nat.le_sqrt'.mp hm
  have hc : p-1 ≤ htest N := (ruzsa_square_lower_bound hp).trans (htest_monotone hN)
  have hcr : ((p-1 : ℕ) : ℝ) ≤ (htest N : ℝ) := by exact_mod_cast hc
  have hp1 : 1 ≤ p := by have := hp.one_lt; omega
  have hsub : ((p-1 : ℕ) : ℝ) = (p : ℝ)-1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hsub] at hcr
  exact hcr

/-- An upper prime also transfers to a lower bound, by a cyclic arc. -/
lemma real_lower_from_prime_above {N p : ℕ} (hp : p.Prime)
    (habove : Real.sqrt (N : ℝ) ≤ (p : ℝ)) :
    Real.sqrt (N : ℝ) - (htest N : ℝ) ≤ (p : ℝ) - Real.sqrt (N : ℝ) + 1 := by
  by_cases hN : N ≤ (p-1)*p
  · have hcard := ruzsa_arc_lower hp hN
    have hr : (N : ℝ) ≤ (p : ℝ) * (htest N : ℝ) := by exact_mod_cast hcard
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    have hsq := sq_nonneg ((p : ℝ)-Real.sqrt (N : ℝ))
    have hprod : 0 ≤ (p : ℝ) * ((htest N : ℝ) + (p : ℝ) - 2*Real.sqrt (N : ℝ)) := by
      nlinarith
    have hpos : 0 ≤ ((htest N : ℝ) + (p : ℝ) - 2*Real.sqrt (N : ℝ)) := by
      by_contra hneg
      have hn : ((htest N : ℝ) + (p : ℝ) - 2*Real.sqrt (N : ℝ)) < 0 := lt_of_not_ge hneg
      have := mul_neg_of_pos_of_neg hp0 hn
      linarith
    linarith
  · have hlt : (p-1)*p < N := Nat.lt_of_not_ge hN
    have hpm : p-1 ≤ p := Nat.sub_le p 1
    have hsq : (p-1)^2 ≤ (p-1)*p := by nlinarith
    have hn : (p-1)^2 ≤ N := by omega
    have hc : p-1 ≤ htest N := (ruzsa_square_lower_bound hp).trans (htest_monotone hn)
    have hcr : ((p-1 : ℕ) : ℝ) ≤ (htest N : ℝ) := by exact_mod_cast hc
    have hp1 : 1 ≤ p := by have := hp.one_lt; omega
    have hsub : ((p-1 : ℕ) : ℝ) = (p : ℝ)-1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hsub] at hcr
    linarith

/-- Two bracketing primes bound the lower deficit by half their gap plus 1. -/
theorem real_two_prime_gap_lower {N pminus pplus : ℕ}
    (hpminus : pminus.Prime) (hpplus : pplus.Prime)
    (hbelow : (pminus : ℝ) ≤ Real.sqrt (N : ℝ))
    (habove : Real.sqrt (N : ℝ) ≤ (pplus : ℝ)) :
    Real.sqrt (N : ℝ) - (htest N : ℝ) ≤ ((pplus : ℝ) - pminus) / 2 + 1 := by
  have hl := real_lower_from_prime_below hpminus hbelow
  have hu := real_lower_from_prime_above hpplus habove
  linarith



#print axioms ruzsa_square_lower_bound
#print axioms prime_square_nonnegative
#print axioms half_nat_sqrt_lower
#print axioms lower_from_nearby_prime
#print axioms real_half_sqrt_lower
#print axioms real_lower_from_nearby_prime
#print axioms cyclic_sidon_arc_lower
#print axioms ruzsa_arc_lower
#print axioms real_ruzsa_arc_lower
#print axioms real_two_prime_gap_lower
#print axioms htest_succ_le

end Erdos30Partial
