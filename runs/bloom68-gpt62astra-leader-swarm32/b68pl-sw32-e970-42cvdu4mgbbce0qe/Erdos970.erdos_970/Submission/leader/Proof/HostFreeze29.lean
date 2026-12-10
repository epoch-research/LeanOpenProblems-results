import Submission.Proof.GcdLayers29

/-!
# Exact host freezing of a Möbius gcd layer

`Palette.F` is the matching prime set; `T` is the designated subset of prime tags.
`Arm` specifies the two size intervals and the allowed prime support. A baseline arm
has `tagged = false` (dummy tag `1`, **no** tag exclusion on its cofactor); a D1 arm
has `tagged = true`. `part` uses the prime factors **with multiplicity**.

No coprimality is imposed between the two residual arguments of a gcd layer.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostFreeze29
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
noncomputable section

/-- Positive natural numbers with all prime divisors in `S`. -/
def On (S : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ ∀ q, q.Prime → q ∣ n → q ∈ S

namespace On
variable {S V : Set ℕ} {m n : ℕ}
theorem mono (hm : On S m) (h : S ⊆ V) : On V m :=
  ⟨hm.1, fun q hq hqm ↦ h (hm.2 q hq hqm)⟩

theorem one (S : Set ℕ) : On S 1 :=
  ⟨by decide, fun _ hq h ↦ False.elim (hq.not_dvd_one h)⟩

theorem prime {p : ℕ} (hp : p.Prime) (h : p ∈ S) : On S p :=
  ⟨hp.pos, fun _ hq hqp ↦ (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ h⟩

theorem mul_iff : On S (m*n) ↔ On S m ∧ On S n := by
  constructor
  · intro h
    exact ⟨⟨Nat.pos_of_mul_pos_right h.1, fun q hq hd ↦ h.2 q hq (hd.trans (dvd_mul_right ..))⟩,
      ⟨Nat.pos_of_mul_pos_left h.1, fun q hq hd ↦ h.2 q hq (hd.trans (dvd_mul_left ..))⟩⟩
  · rintro ⟨hm, hn⟩
    exact ⟨Nat.mul_pos hm.1 hn.1, fun q hq hd ↦
      ((hq.dvd_mul).mp hd).elim (hm.2 q hq) (hn.2 q hq)⟩

theorem coprime (hm : On S m) (hn : On V n) (hd : ∀ q ∈ S, q ∈ V → False) : m.Coprime n :=
  Nat.coprime_of_dvd fun q hq hqm hqn ↦ hd q (hm.2 q hq hqm) (hn.2 q hq hqn)
end On

/-- The full `S`-primary part, not the product of the distinct prime divisors. -/
def part (S : Set ℕ) (x : ℕ) : ℕ := by
  classical exact (x.primeFactorsList.filter (· ∈ S)).prod

theorem on_part (S : Set ℕ) (x : ℕ) : On S (part S x) := by
  classical
  let l := x.primeFactorsList.filter (· ∈ S)
  have hl : ∀ q ∈ l, q.Prime := fun _ h ↦ Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter h)
  have h0 : l.prod ≠ 0 := List.prod_ne_zero (fun h ↦ (hl 0 h).ne_zero rfl)
  refine ⟨Nat.pos_of_ne_zero h0, fun q hq hd ↦ ?_⟩
  have hmem := (Nat.primeFactorsList_unique (l := l) rfl hl).mem_iff.mpr
    ((Nat.mem_primeFactorsList_iff_dvd h0 hq).mpr hd)
  simpa only [decide_eq_true_eq] using List.of_mem_filter hmem

theorem part_mul (S : Set ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    part S (u*v) = part S u * part S v := by
  classical
  simpa [part] using ((Nat.perm_primeFactorsList_mul hu.ne' hv.ne').filter
    (fun p ↦ decide (p ∈ S))).prod_eq

theorem part_split (F : Set ℕ) {x : ℕ} (hx : 0 < x) : part Fᶜ x * part F x = x := by
  classical
  rw [mul_comm]
  simpa [part, Nat.prod_primeFactorsList hx.ne', Set.mem_compl_iff] using
    (List.prod_map_filter_mul_prod_map_filter_not (· ∈ F) id x.primeFactorsList)

theorem part_self {F : Set ℕ} {x : ℕ} (hx : On F x) : part F x = x := by
  classical
  unfold part
  rw [List.filter_eq_self.mpr (fun q h ↦ by
    simpa only [decide_eq_true_eq, Set.mem_compl_iff] using hx.2 q (Nat.prime_of_mem_primeFactorsList h)
      (Nat.dvd_of_mem_primeFactorsList h)), Nat.prod_primeFactorsList hx.1.ne']

theorem part_trivial {F : Set ℕ} {x : ℕ} (hx : On Fᶜ x) : part F x = 1 := by
  classical
  unfold part
  rw [List.filter_eq_nil_iff.mpr (fun q h ↦ by
    simpa only [decide_eq_true_eq, Set.mem_compl_iff] using hx.2 q (Nat.prime_of_mem_primeFactorsList h)
      (Nat.dvd_of_mem_primeFactorsList h))]
  rfl

structure Palette where
  F : Set ℕ
  T : Finset ℕ
  prime : ∀ p ∈ T, p.Prime
  matched : ∀ p ∈ T, p ∈ F

/-- Strict lower and inclusive upper cutoffs on `m` and `d=j*m`. `allowed`
can be `Set.univ`, or encode e.g. the sieve's prime cutoff. `U` is ignored on D0. -/
structure Arm where
  tagged : Bool
  U : ℕ
  mLo : ℕ
  mHi : ℕ
  dLo : ℕ
  dHi : ℕ
  allowed : Set ℕ

def tagSet (C : Palette) (A : Arm) : Set ℕ := if A.tagged then ↑C.T else ∅
def bank (C : Palette) (A : Arm) : Finset ℕ := if A.tagged then C.T else {1}

def tags (C : Palette) (d : ℕ) := C.T.filter (· ∣ d)

def Clean (C : Palette) (A : Arm) (b : ℕ) : Prop :=
  A.tagged = true → ∀ p ∈ C.T, ¬p ∣ b

/-- Pure color data. The cofactor excludes the ENTIRE tag set on D1. -/
structure Shape (C : Palette) (A : Arm) (E p n : ℕ) : Prop where
  off : On C.Fᶜ E
  tag : p ∈ bank C A
  rest : On (C.F \ tagSet C A) n

namespace Shape
variable {C : Palette} {A : Arm} {E p n : ℕ} (h : Shape C A E p n)
include h

theorem tagOn : On (tagSet C A) p := by
  have hp := h.tag
  cases ha : A.tagged with
  | false => simp [bank, ha] at hp; rw [hp]; exact On.one _
  | true => simp [bank, ha] at hp; exact On.prime (C.prime p hp) (by simpa [tagSet, ha] using hp)

theorem tagMatched : On C.F p := by
  refine h.tagOn.mono (fun q hq ↦ ?_)
  cases ha : A.tagged with
  | false => simp [tagSet, ha] at hq
  | true => exact C.matched q (by simpa [tagSet, ha] using hq)

theorem restMatched : On C.F n := h.rest.mono (fun _ hq ↦ hq.1)

theorem copEP : E.Coprime p := h.off.coprime h.tagMatched (fun _ ho hm ↦ ho hm)
theorem copEN : E.Coprime n := h.off.coprime h.restMatched (fun _ ho hm ↦ ho hm)
theorem copPN : p.Coprime n := h.tagOn.coprime h.rest (fun _ hp hn ↦ hn.2 hp)

theorem off_eq : part C.Fᶜ (E*p*n) = E := by
  have hoff {v : ℕ} (hv : On C.F v) : part C.Fᶜ v = 1 :=
    part_trivial (by simpa using hv)
  rw [part_mul _ (Nat.mul_pos h.off.1 h.tagOn.1) h.rest.1, part_mul _ h.off.1 h.tagOn.1,
    part_self h.off, hoff h.tagMatched, hoff h.restMatched, mul_one, mul_one]

theorem tag_eq : part (tagSet C A) (E*p*n) = p := by
  have he : On (tagSet C A)ᶜ E := h.off.mono (fun q hq ht ↦ by
    cases ha : A.tagged with
    | false => simp [tagSet, ha] at ht
    | true => exact hq (C.matched q (by simpa [tagSet, ha] using ht)))
  rw [part_mul _ (Nat.mul_pos h.off.1 h.tagOn.1) h.rest.1, part_mul _ h.off.1 h.tagOn.1,
    part_trivial he, part_self h.tagOn, part_trivial (h.rest.mono (fun _ hh ↦ hh.2)),
    one_mul, mul_one]

/-- Recovery is deterministic, not just unique up to permutation. -/
theorem unique {E' p' n' : ℕ} (h' : Shape C A E' p' n') (he : E*p*n = E'*p'*n') :
    E = E' ∧ p = p' ∧ n = n' := by
  have hE := h.off_eq.symm.trans ((congrArg (part C.Fᶜ) he).trans h'.off_eq)
  have hp := h.tag_eq.symm.trans ((congrArg (part (tagSet C A)) he).trans h'.tag_eq)
  subst E'; subst p'
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h.off.1 h.tagOn.1) he⟩

theorem tags_prod {b : ℕ} (hb : Clean C A b) (ht : A.tagged = true) :
    tags C (b*(E*p*n)) = {p} := by
  have hp : p ∈ C.T := by simpa [bank, ht] using h.tag
  ext q
  simp only [tags, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hq, hd⟩
    have hqp := C.prime q hq
    rcases hqp.dvd_mul.mp hd with hd | hd
    · exact False.elim (hb ht q hq hd)
    rcases hqp.dvd_mul.mp hd with hd | hd
    · rcases hqp.dvd_mul.mp hd with hd | hd
      · exact False.elim ((h.off.2 q hqp hd) (C.matched q hq))
      · exact (Nat.prime_dvd_prime_iff_eq hqp (C.prime p hp)).mp hd
    · exact False.elim ((h.rest.2 q hqp hd).2 (by simpa [tagSet, ht] using hq))
  · rintro rfl
    exact ⟨hp,(dvd_mul_left _ E).trans ((dvd_mul_right _ n).trans (dvd_mul_left _ b))⟩
end Shape

/-- The orthogonal and monomial support before any reindexing. -/
def Orth (C : Palette) (A : Arm) (d : ℕ) : Prop :=
  A.dLo < d ∧ d ≤ A.dHi ∧ Squarefree d ∧ On A.allowed d ∧
    (A.tagged = true → part C.Fᶜ d ≤ A.U ∧ (tags C d).card = 1)

def Valid (C : Palette) (A : Arm) (j m : ℕ) : Prop :=
  A.mLo < m ∧ m ≤ A.mHi ∧ j.Coprime m ∧ Orth C A (j*m)

/-- The precise `E,p,n` shape exists on the actual support. -/
theorem exists_shape {C : Palette} {A : Arm} {j K x : ℕ}
    (hc : Clean C A (j*K)) (hv : Valid C A j (K*x)) :
    ∃ E p n, Shape C A E p n ∧ E*p*n = x := by
  obtain ⟨_, _, _, _, _, hsf, _, htag⟩ := hv
  have hxsf := hsf.of_mul_right.of_mul_right
  have hx := Nat.pos_of_ne_zero hxsf.ne_zero
  let E := part C.Fᶜ x
  let k := part C.F x
  have hEq : E*k = x := part_split _ hx
  have hE : On C.Fᶜ E := on_part ..
  have hk : On C.F k := on_part ..
  cases ht : A.tagged with
  | false =>
    exact ⟨E,1,k,⟨hE,by simp [bank, ht],by simpa [tagSet, ht] using hk⟩,by simpa using hEq⟩
  | true =>
    have hc1 := (htag ht).2
    rw [← mul_assoc, ← hEq] at hc1
    obtain ⟨p, hs⟩ := card_eq_one.mp hc1
    have htp : p ∈ tags C (j*K*(E*k)) := hs ▸ mem_singleton_self _
    obtain ⟨hpT, hpd⟩ := mem_filter.mp htp
    have hp := C.prime p hpT
    have hd : p ∣ k := by
      rcases hp.dvd_mul.mp hpd with hb | hk'
      · exact False.elim (hc ht p hpT hb)
      rcases hp.dvd_mul.mp hk' with he | hpk
      · exact False.elim ((hE.2 p hp he) (C.matched p hpT))
      · exact hpk
    obtain ⟨n, hn⟩ := hd
    have hksf : Squarefree (p*n) := hn ▸ (hEq ▸ hxsf : Squarefree (E*k)).of_mul_right
    have hcop := Nat.coprime_of_squarefree_mul hksf
    have hpn : On C.F (p*n) := hn ▸ hk
    have hnm := (On.mul_iff.mp hpn).2
    refine ⟨E,p,n,⟨hE,by simpa [bank, ht] using hpT, ⟨hnm.1,fun q hq hqn ↦ ?_⟩⟩,?_⟩
    · refine ⟨hnm.2 q hq hqn, fun hqt ↦ ?_⟩
      have hqT : q ∈ C.T := by simpa [tagSet, ht] using hqt
      have hqk : q ∣ k := hn ▸ hqn.trans (dvd_mul_left n p)
      have hqtag : q ∈ tags C (j*K*(E*k)) := mem_filter.mpr
        ⟨hqT,hqk.trans ((dvd_mul_left k E).trans (dvd_mul_left (E*k) (j*K)))⟩
      have heqp := mem_singleton.mp (hs ▸ hqtag)
      exact (hp.coprime_iff_not_dvd.mp hcop) (heqp ▸ hqn)
    · rw [mul_assoc, ← hn, hEq]

/-- The cutoffs are only on products. -/
def Size (A : Arm) (j m : ℕ) : Prop :=
  A.mLo < m ∧ m ≤ A.mHi ∧ A.dLo < j*m ∧ j*m ≤ A.dHi

def Eligible (A : Arm) (u : ℕ) : Prop := Squarefree u ∧ On A.allowed u
/-- The only arithmetic exclusions on an individual free factor. -/
def FactorOK (A : Arm) (b u : ℕ) : Prop := Eligible A u ∧ b.Coprime u
/-- The off-host cutoff can be decided before either matched variable is known. -/
def Cap (C : Palette) (A : Arm) (b E : ℕ) : Prop :=
  A.tagged = true → part C.Fᶜ b * E ≤ A.U

private theorem eligible_prod {C : Palette} {A : Arm} {E p n : ℕ} (b : ℕ) (h : Shape C A E p n) :
    Eligible A (b*(E*p*n)) ↔ Eligible A b ∧ FactorOK A b E ∧ FactorOK A b p ∧ FactorOK A b n := by
  simp only [FactorOK, Eligible, Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_right, On.mul_iff]
  have hep := h.copEP
  have hen := h.copEN
  have hpn := h.copPN
  tauto

private theorem valid_data (C : Palette) (A : Arm) (j m : ℕ) :
    Valid C A j m ↔ Size A j m ∧ Eligible A (j*m) ∧
      (A.tagged = true → part C.Fᶜ (j*m) ≤ A.U ∧ (tags C (j*m)).card = 1) := by
  constructor
  · rintro ⟨hm,hm',_,hd,hd',hs,ha,ht⟩; exact ⟨⟨hm,hm',hd,hd'⟩,⟨hs,ha⟩,ht⟩
  · rintro ⟨⟨hm,hm',hd,hd'⟩,⟨hs,ha⟩,ht⟩
    exact ⟨hm,hm',Nat.coprime_of_squarefree_mul hs,hd,hd',hs,ha,ht⟩

/-- On the color split, all squarefreeness, coprimality, prime support and D1
conditions are unary; only `Size` still sees the product. -/
theorem valid_split {C : Palette} {A : Arm} {j K E p n : ℕ} (hb : 0 < j*K)
    (hc : Clean C A (j*K)) (h : Shape C A E p n) :
    Valid C A j (K*(E*p*n)) ↔ Size A j (K*(E*p*n)) ∧ Eligible A (j*K) ∧
      FactorOK A (j*K) E ∧ FactorOK A (j*K) p ∧ FactorOK A (j*K) n ∧ Cap C A (j*K) E := by
  have hx := Nat.mul_pos (Nat.mul_pos h.off.1 h.tagOn.1) h.rest.1
  rw [valid_data, ← mul_assoc j K _, eligible_prod _ h, part_mul _ hb hx, h.off_eq]
  have ht (ht : A.tagged = true) : (tags C (j*K*(E*p*n))).card = 1 := by
    rw [h.tags_prod hc ht, card_singleton]
  unfold Cap
  tauto

/-- Finite product banks. For fixed `j,K,E` the tag and cofactor banks
are literally independent. The fixed support test is placed in the outer bank. -/
def offBank (C : Palette) (A : Arm) (j K X : ℕ) : Finset ℕ := by
  classical exact (Icc 1 X).filter (fun E ↦ Eligible A (j*K) ∧ On C.Fᶜ E ∧
    FactorOK A (j*K) E ∧ Cap C A (j*K) E)

def tagBank (C : Palette) (A : Arm) (j K : ℕ) : Finset ℕ := by
  classical exact (bank C A).filter (FactorOK A (j*K))

def restBank (C : Palette) (A : Arm) (j K X : ℕ) : Finset ℕ := by
  classical exact (Icc 1 X).filter (fun n ↦ On (C.F \ tagSet C A) n ∧ FactorOK A (j*K) n)

/-- After freezing `E` this is only a range test on `z = p*n`. -/
def Slab (A : Arm) (j K X E z : ℕ) : Prop := E*z ≤ X ∧ Size A j (K*(E*z))

def keys (C : Palette) (A : Arm) (j K X : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (offBank C A j K X ×ˢ (tagBank C A j K ×ˢ restBank C A j K X)).filter
    (fun u ↦ Slab A j K X u.1 (u.2.1*u.2.2))

/-- Membership characterization in both directions, including empty banks. -/
theorem mem_keys {C : Palette} {A : Arm} {j K X E p n : ℕ} (hb : 0 < j*K)
    (hc : Clean C A (j*K)) : (E,p,n) ∈ keys C A j K X ↔
      E*p*n ≤ X ∧ Shape C A E p n ∧ Valid C A j (K*(E*p*n)) := by
  classical
  unfold keys
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  change ((_ ∈ offBank C A j K X ∧ p ∈ tagBank C A j K ∧ n ∈ restBank C A j K X) ∧
    Slab A j K X E (p*n)) ↔ _
  unfold offBank tagBank restBank Slab
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc,
    ← mul_assoc E p n]
  constructor
  · rintro ⟨⟨⟨_, hb', hE, hEO, hcap⟩, ⟨hp, hpO⟩, _, hn, hnO⟩, hX, hsz⟩
    have h : Shape C A E p n := ⟨hE,hp,hn⟩
    exact ⟨hX,h,(valid_split hb hc h).mpr ⟨hsz,hb',hEO,hpO,hnO,hcap⟩⟩
  · rintro ⟨hX,h,hv⟩
    obtain ⟨hsz,hb',hEO,hpO,hnO,hcap⟩ := (valid_split hb hc h).mp hv
    have hx := Nat.mul_pos (Nat.mul_pos h.off.1 h.tagOn.1) h.rest.1
    have heX := (Nat.le_of_dvd hx ((dvd_mul_right E p).trans (dvd_mul_right _ n))).trans hX
    have hnX := (Nat.le_of_dvd hx (dvd_mul_left n _)).trans hX
    exact ⟨⟨⟨⟨h.off.1,heX⟩,hb',h.off,hEO,hcap⟩, ⟨h.tag,hpO⟩, ⟨h.rest.1,hnX⟩,h.rest,hnO⟩, hX,hsz⟩

/-- Weight-free sum bijection, suitable for any additive commutative monoid. -/
theorem sum_valid {C : Palette} {A : Arm} {j K : ℕ} (X : ℕ) (hb : 0 < j*K)
    (hc : Clean C A (j*K)) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ x ∈ (Icc 1 X).filter (fun x ↦ Valid C A j (K*x)), f x) =
      ∑ u ∈ keys C A j K X, f (u.1*u.2.1*u.2.2) := by
  classical
  symm
  refine sum_bij (fun u _ ↦ u.1*u.2.1*u.2.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨E,p,n⟩ hu
    obtain ⟨hx,h,hv⟩ := (mem_keys hb hc).mp hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos h.off.1 h.tagOn.1) h.rest.1,hx⟩,hv⟩
  · rintro ⟨E,p,n⟩ hu ⟨E',p',n'⟩ hu' he
    obtain ⟨rfl,rfl,rfl⟩ := ((mem_keys hb hc).mp hu).2.1.unique ((mem_keys hb hc).mp hu').2.1 he
    rfl
  · intro x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    obtain ⟨E,p,n,h,rfl⟩ := exists_shape hc hv
    exact ⟨(E,p,n),(mem_keys hb hc).mpr ⟨(mem_Icc.mp hx).2,h,hv⟩,rfl⟩

/-- Orthogonal cofactor mass `μ(j)^2/φ(j)`. -/
def jMass (j : ℕ) : ℝ := (μ j : ℝ)^2 / j.totient
/-- Signed monomial weight `μ(m)m/φ(m)`. -/
def weight (m : ℕ) : ℝ := (μ m : ℝ) * m / m.totient

theorem weight_mul {u v : ℕ} (hc : u.Coprime v) : weight (u*v) = weight u * weight v := by
  simp [weight, isMultiplicative_moebius.map_mul_of_coprime hc, Nat.totient_mul hc, div_eq_mul_inv]
  ring

@[simp] theorem weight_one : weight 1 = 1 := by simp [weight]

/-- One actual summand of a masked monomial coefficient after opening `j`. -/
def opened (C : Palette) (A : Arm) (j m : ℕ) : ℝ :=
  if Valid C A j m then jMass j * weight m else 0

def coeff (C : Palette) (A : Arm) (J m : ℕ) : ℝ := ∑ j ∈ Icc 1 J, opened C A j m

/-- Product of five unary coefficients. Nothing involving the other arm occurs here. -/
def amp (j K E p n : ℕ) : ℝ := jMass j * weight K * weight E * weight p * weight n

theorem amp_eq {C : Palette} {A : Arm} {j K E p n : ℕ} (h : Shape C A E p n)
    (hv : Valid C A j (K*(E*p*n))) : amp j K E p n = jMass j * weight (K*(E*p*n)) := by
  have hsf := ((valid_data ..).mp hv).2.1.1.of_mul_right
  rw [weight_mul (Nat.coprime_of_squarefree_mul hsf), weight_mul (h.copEN.mul_left h.copPN),
    weight_mul h.copEP]
  unfold amp
  ring

/-- Higher-order frozen arm. See `frozen_rect` for its nested product-bank form. -/
def frozen (C : Palette) (A : Arm) (j K X : ℕ) (Z : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ u ∈ keys C A j K X, amp j K u.1 u.2.1 u.2.2 * Z u.1 u.2.1 u.2.2

theorem frozen_rect (C : Palette) (A : Arm) (j K X : ℕ) (Z : ℕ → ℕ → ℕ → ℝ) :
    frozen C A j K X Z = ∑ E ∈ offBank C A j K X, ∑ p ∈ tagBank C A j K,
      ∑ n ∈ restBank C A j K X, if Slab A j K X E (p*n) then amp j K E p n * Z E p n else 0 := by
  classical
  unfold frozen keys
  rw [sum_filter, sum_product]
  exact sum_congr rfl (fun E _ ↦ sum_product ..)

/-- Complete weighted reindexing for a single arm and arbitrary kernel. -/
theorem freeze_arm {C : Palette} {A : Arm} {j K : ℕ} (X : ℕ) (hb : 0 < j*K)
    (hc : Clean C A (j*K)) (Z : ℕ → ℝ) :
    (∑ x ∈ Icc 1 X, opened C A j (K*x) * Z x) =
      frozen C A j K X (fun E p n ↦ Z (E*p*n)) := by
  classical
  let f (x : ℕ) := jMass j * weight (K*x) * Z x
  calc
    _ = ∑ x ∈ (Icc 1 X).filter (fun x ↦ Valid C A j (K*x)), f x := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hv : Valid C A j (K*x) <;> simp [opened, hv, f]
    _ = ∑ u ∈ keys C A j K X, f (u.1*u.2.1*u.2.2) := sum_valid X hb hc f
    _ = _ := by
      apply sum_congr rfl
      rintro ⟨E,p,n⟩ hu
      obtain ⟨_,h,hv⟩ := (mem_keys hb hc).mp hu
      rw [amp_eq h hv]

/-- The frozen nonmatching modulus `w` retains repeated prime factors in `gr²`
and repeated factors shared between the two off-host parts. -/
def offMod (C : Palette) (g r E₁ E₂ : ℕ) : ℕ := part C.Fᶜ (g*r^2) * E₁ * E₂
/-- Frozen matching part of the fixed gcd and Möbius scales. -/
def baseMod (C : Palette) (g r : ℕ) : ℕ := part C.F (g*r^2)
/-- Full matching factor, including both tagged slots (`p'=1` for a baseline arm). -/
def matchMod (C : Palette) (g r p n p' t : ℕ) : ℕ := baseMod C g r * p * n * p' * t

theorem part_gr_sq (S : Set ℕ) {g r : ℕ} (hg : 0 < g) (hr : 0 < r) :
    part S (g*r^2) = part S g * (part S r)^2 := by
  rw [pow_two, pow_two, part_mul _ hg (Nat.mul_pos hr hr), part_mul _ hr hr]

theorem modulus_eq (C : Palette) {g r : ℕ} (hg : 0 < g) (hr : 0 < r)
    (E p n E' p' t : ℕ) : g*r^2*(E*p*n)*(E'*p'*t) =
      offMod C g r E E' * matchMod C g r p n p' t := by
  unfold offMod matchMod baseMod
  calc
    _ = (part C.Fᶜ (g*r^2) * part C.F (g*r^2)) * (E*p*n) * (E'*p'*t) := by
      rw [part_split _ (Nat.mul_pos hg (pow_pos hr _))]
    _ = _ := by ac_rfl

theorem modulus_on {C : Palette} {A B : Arm} {E p n E' p' t : ℕ}
    (g r : ℕ) (h : Shape C A E p n) (h' : Shape C B E' p' t) :
    On C.Fᶜ (offMod C g r E E') ∧ On C.F (matchMod C g r p n p' t) := by
  unfold offMod matchMod baseMod
  simp only [On.mul_iff]
  exact ⟨⟨⟨on_part ..,h.off⟩,h'.off⟩, ⟨⟨⟨on_part ..,h.tagMatched⟩,h.restMatched⟩,h'.tagMatched⟩,
    h'.restMatched⟩

/-- The CRT factors are precisely the prime-support parts of the extended (not
radicalized) modulus. There is no hypothesis `E.Coprime E'` or `n.Coprime t`. -/
theorem modulus_parts {C : Palette} {A B : Arm} {g r E p n E' p' t : ℕ}
    (hg : 0 < g) (hr : 0 < r) (h : Shape C A E p n) (h' : Shape C B E' p' t) :
    let M := g*r^2*(E*p*n)*(E'*p'*t)
    let w := offMod C g r E E'
    let s := matchMod C g r p n p' t
    part C.Fᶜ M = w ∧ part C.F M = s ∧ w.Coprime s := by
  dsimp only
  obtain ⟨hw,hs⟩ := modulus_on g r h h'
  have he : part C.Fᶜ (matchMod C g r p n p' t) = 1 := part_trivial (by simpa using hs)
  rw [modulus_eq C hg hr, part_mul _ hw.1 hs.1, part_mul _ hw.1 hs.1,
    part_self hw, he, mul_one, part_trivial hw, part_self hs, one_mul]
  exact ⟨rfl,rfl,hw.coprime hs (fun _ hn hm ↦ hn hm)⟩

/-- Already multiplied by `μ r`, as in `GcdLayers29.block`. -/
def frozenBlock (C : Palette) (A B : Arm) (R g r j k : ℕ) (D : ℕ → ℝ) : ℝ :=
  (μ r : ℝ) * frozen C A j (g*r) (R/(g*r)) (fun E p n ↦
    frozen C B k (g*r) (R/(g*r)) (fun E' p' t ↦
      D (offMod C g r E E' * matchMod C g r p n p' t)))

/-- Actual f291 endpoint at a pair of opened cofactors. Each arm may independently
be D0 or D1, and `D` is arbitrary even on squareful extended moduli. -/
theorem block_opened (C : Palette) (A B : Arm) (R : ℕ) {g r j k : ℕ}
    (hg : 0 < g) (hr : 0 < r) (hj : 0 < j) (hk : 0 < k)
    (ha : Clean C A (j*(g*r))) (hb : Clean C B (k*(g*r))) (D : ℕ → ℝ) :
    GcdLayers29.block R g r (opened C A j) (opened C B k) D = frozenBlock C A B R g r j k D := by
  let K := g*r
  let X := R/K
  have hK : 0 < K := Nat.mul_pos hg hr
  unfold GcdLayers29.block frozenBlock
  congr 1
  calc
    _ = ∑ x ∈ Icc 1 X, opened C A j (K*x) *
        ∑ y ∈ Icc 1 X, opened C B k (K*y) * D (g*r^2*x*y) := by
      simp only [mul_sum, mul_assoc, X, K]
    _ = frozen C A j K X (fun E p n ↦ ∑ y ∈ Icc 1 X, opened C B k (K*y) *
        D (g*r^2*(E*p*n)*y)) := freeze_arm X (Nat.mul_pos hj hK) ha _
    _ = _ := by
      apply congrArg (frozen C A j K X)
      funext E p n
      rw [freeze_arm X (Nat.mul_pos hk hK) hb (fun y ↦ D (g*r^2*(E*p*n)*y))]
      simp_rw [modulus_eq C hg hr]
      rfl

/-- The natural cofactor formula (variable bound `j ≤ dHi/m`) rather than a
chosen common opening length. The mask includes exactly `(j,m)=1` and `j*m∈D`. -/
def lambda (C : Palette) (A : Arm) (m : ℕ) : ℝ :=
  if A.mLo < m ∧ m ≤ A.mHi then weight m *
    ∑ j ∈ (Icc 1 (A.dHi/m)).filter (fun j ↦ j.Coprime m ∧ Orth C A (j*m)), jMass j else 0

/-- Exact, uniform opening limit for the large-monomial window. -/
theorem coeff_eq_lambda (C : Palette) (A : Arm) {J : ℕ} (hJ : A.dHi / (A.mLo+1) ≤ J) :
    coeff C A J = lambda C A := by
  classical
  funext m
  by_cases hm : A.mLo < m ∧ m ≤ A.mHi
  · have hm0 : 0 < m := Nat.zero_lt_of_lt hm.1
    have hbound := (Nat.div_le_div_left (a := A.dHi) hm.1 (Nat.zero_lt_succ _)).trans hJ
    have heq : (Icc 1 J).filter (fun j ↦ Valid C A j m) =
        (Icc 1 (A.dHi/m)).filter (fun j ↦ j.Coprime m ∧ Orth C A (j*m)) := by
      ext j
      rw [mem_filter, mem_filter, mem_Icc, mem_Icc]
      constructor
      · rintro ⟨⟨hj,_⟩,h⟩
        exact ⟨⟨hj,(Nat.le_div_iff_mul_le hm0).mpr h.2.2.2.2.1⟩,h.2.2⟩
      · rintro ⟨⟨hj,hJ'⟩,hc,ho⟩
        exact ⟨⟨hj,hJ'.trans hbound⟩,hm.1,hm.2,hc,ho⟩
    calc
      coeff C A J m = ∑ j ∈ (Icc 1 J).filter (fun j ↦ Valid C A j m), jMass j * weight m := by
        rw [sum_filter]; rfl
      _ = _ := by rw [heq, ← sum_mul, lambda, if_pos hm, mul_comm]
  · have hbad (j : ℕ) : ¬Valid C A j m := fun h ↦ hm ⟨h.1,h.2.1⟩
    simp [coeff,opened,hbad,lambda,hm]

/-- Sufficient clean-base hypothesis when the tags exceed each frozen scale;
there is no need to require the tag bigger than the product of those scales. -/
theorem clean_of_large_tags (C : Palette) (A : Arm) {j g r : ℕ} (hj : 0 < j)
    (hg : 0 < g) (hr : 0 < r) (h : ∀ p ∈ C.T, j < p ∧ g < p ∧ r < p) : Clean C A (j*(g*r)) := by
  intro _ p hp hd
  have pp := C.prime p hp
  obtain ⟨h1,h2,h3⟩ := h p hp
  rcases pp.dvd_mul.mp hd with hd | hd
  · exact h1.not_ge (Nat.le_of_dvd hj hd)
  rcases pp.dvd_mul.mp hd with hd | hd
  · exact h2.not_ge (Nat.le_of_dvd hg hd)
  · exact h3.not_ge (Nat.le_of_dvd hr hd)

/-- Sharp support for the two unfrozen matched variables of one arm. -/
def pairBank (C : Palette) (A : Arm) (j K X E : ℕ) : Finset (ℕ × ℕ) :=
  (tagBank C A j K ×ˢ restBank C A j K X).filter (fun v ↦ Slab A j K X E (v.1*v.2))

def pnSum (C : Palette) (A : Arm) (j K X E : ℕ) (Z : ℕ → ℕ → ℝ) : ℝ :=
  ∑ v ∈ pairBank C A j K X E, weight v.1 * weight v.2 * Z v.1 v.2

theorem pnSum_rect (C : Palette) (A : Arm) (j K X E : ℕ) (Z : ℕ → ℕ → ℝ) :
    pnSum C A j K X E Z = ∑ p ∈ tagBank C A j K, ∑ n ∈ restBank C A j K X,
      if Slab A j K X E (p*n) then weight p * weight n * Z p n else 0 := by
  unfold pnSum pairBank
  rw [sum_filter, sum_product]

private theorem pnSum_scale (C : Palette) (A : Arm) (j K X E : ℕ) (a : ℝ) (Z : ℕ → ℕ → ℝ) :
    pnSum C A j K X E (fun p n ↦ a * Z p n) = a * pnSum C A j K X E Z := by
  unfold pnSum
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ ↦ by ring)

private theorem pnSum_sum (C : Palette) (A : Arm) (j K X E : ℕ) {ι : Type*} (S : Finset ι)
    (Z : ι → ℕ → ℕ → ℝ) : pnSum C A j K X E (fun p n ↦ ∑ i ∈ S, Z i p n) =
      ∑ i ∈ S, pnSum C A j K X E (Z i) := by
  unfold pnSum
  simp only [mul_sum]
  exact sum_comm

/-- All dependence on `j,K,E` in the coefficient that is independent of `p,n`. -/
def offAmp (j K E : ℕ) : ℝ := jMass j * weight K * weight E

theorem frozen_by_off (C : Palette) (A : Arm) (j K X : ℕ) (Z : ℕ → ℕ → ℕ → ℝ) :
    frozen C A j K X Z = ∑ E ∈ offBank C A j K X, offAmp j K E * pnSum C A j K X E (Z E) := by
  rw [frozen_rect]
  apply sum_congr rfl
  intro E _
  rw [pnSum_rect, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  by_cases hs : Slab A j K X E (p*n) <;> simp [hs, amp, offAmp, mul_assoc]

/-- Analysis-facing endpoint: BOTH off-host moduli are outer indices. After
fixing them the only mixed arithmetic is a product cutoff **within** each arm.
The modulus and the arbitrary test `D` are the only couplings between arms. -/
def shellBlock (C : Palette) (A B : Arm) (R g r j k : ℕ) (D : ℕ → ℝ) : ℝ :=
  let K := g*r
  let X := R/K
  (μ r : ℝ) * ∑ E ∈ offBank C A j K X, ∑ E' ∈ offBank C B k K X,
    (offAmp j K E * offAmp k K E') * pnSum C A j K X E (fun p n ↦
      pnSum C B k K X E' (fun p' t ↦ D (offMod C g r E E' * matchMod C g r p n p' t)))

theorem frozenBlock_shells (C : Palette) (A B : Arm) (R g r j k : ℕ) (D : ℕ → ℝ) :
    frozenBlock C A B R g r j k D = shellBlock C A B R g r j k D := by
  unfold frozenBlock shellBlock
  dsimp only
  rw [frozen_by_off]
  congr 1
  apply sum_congr rfl
  intro E _
  simp_rw [frozen_by_off C B, pnSum_sum, pnSum_scale, mul_sum, mul_assoc]

private theorem pull_sum (S T J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ S, ∑ y ∈ T, ∑ j ∈ J, f x y j) = ∑ j ∈ J, ∑ x ∈ S, ∑ y ∈ T, f x y j := by
  conv_lhs => arg 2; ext x; rw [sum_comm]
  exact sum_comm

private theorem swap4 (S T J L : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ S, ∑ y ∈ T, ∑ j ∈ J, ∑ k ∈ L, f x y j k) =
      ∑ j ∈ J, ∑ k ∈ L, ∑ x ∈ S, ∑ y ∈ T, f x y j k := by
  rw [pull_sum S T J (fun x y j ↦ ∑ k ∈ L, f x y j k)]
  exact sum_congr rfl (fun j _ ↦ pull_sum S T L (fun x y k ↦ f x y j k))

/-- Superpose the independent, bounded cofactor openings in a true f291 block.
The output has `j,k,E,E'` frozen before either arm's matched variables. -/
theorem block_coeff (C : Palette) (A B : Arm) (R J L : ℕ) {g r : ℕ}
    (hg : 0 < g) (hr : 0 < r)
    (ha : ∀ j ∈ Icc 1 J, Clean C A (j*(g*r))) (hb : ∀ k ∈ Icc 1 L, Clean C B (k*(g*r)))
    (D : ℕ → ℝ) : GcdLayers29.block R g r (coeff C A J) (coeff C B L) D =
      ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 L, shellBlock C A B R g r j k D := by
  let S := Icc 1 (R/(g*r))
  let U := Icc 1 J
  let V := Icc 1 L
  let f (x y j k : ℕ) := opened C A j (g*r*x) * opened C B k (g*r*y) * D (g*r^2*x*y)
  calc
    _ = (μ r : ℝ) * ∑ x ∈ S, ∑ y ∈ S, ∑ j ∈ U, ∑ k ∈ V, f x y j k := by
      unfold GcdLayers29.block coeff
      simp only [S,U,V,f,sum_mul,mul_sum]
      exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ sum_comm))
    _ = (μ r : ℝ) * ∑ j ∈ U, ∑ k ∈ V, ∑ x ∈ S, ∑ y ∈ S, f x y j k := by rw [swap4]
    _ = ∑ j ∈ U, ∑ k ∈ V, GcdLayers29.block R g r (opened C A j) (opened C B k) D := by
      simp only [GcdLayers29.block,S,f,mul_sum]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro k hk
      rw [block_opened C A B R hg hr (mem_Icc.mp hj).1 (mem_Icc.mp hk).1 (ha j hj) (hb k hk),
        frozenBlock_shells]

/-- Starting with both actual variable-length cofactor coefficients. -/
theorem block_lambda (C : Palette) (A B : Arm) (R J L : ℕ) {g r : ℕ}
    (hg : 0 < g) (hr : 0 < r) (hJ : A.dHi / (A.mLo+1) ≤ J) (hL : B.dHi / (B.mLo+1) ≤ L)
    (ha : ∀ j ∈ Icc 1 J, Clean C A (j*(g*r))) (hb : ∀ k ∈ Icc 1 L, Clean C B (k*(g*r)))
    (D : ℕ → ℝ) : GcdLayers29.block R g r (lambda C A) (lambda C B) D =
      ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 L, shellBlock C A B R g r j k D := by
  rw [← coeff_eq_lambda C A hJ, ← coeff_eq_lambda C B hL]
  exact block_coeff C A B R J L hg hr ha hb D

/-- Orthogonal mass and the literal unsigned-divisor-sum presentation of the
signed coefficient (definitionally the f275/f297 formula, no nonlocal import). -/
def orthMass (d : ℕ) : ℝ := if Squarefree d then (d.totient : ℝ)⁻¹ else 0

def rawLambda (S : Finset ℕ) (m : ℕ) : ℝ :=
  (-1 : ℝ)^m.primeFactors.card * m * ∑ d ∈ S.filter (m ∣ ·), orthMass d

theorem moebius_sign {m : ℕ} (hs : Squarefree m) : (μ m : ℝ) = (-1 : ℝ)^m.primeFactors.card := by
  rw [moebius_apply_of_squarefree hs, cardFactors_apply, ← Nat.toFinset_factors,
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList]
  push_cast
  rfl

private theorem term_of_squarefree {j m : ℕ} (hs : Squarefree (j*m)) :
    weight m * jMass j = (-1 : ℝ)^m.primeFactors.card * m * orthMass (j*m) := by
  have hj : (μ j : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs.of_mul_left
  rw [weight, jMass, moebius_sign hs.of_mul_right, hj, orthMass, if_pos hs,
    Nat.totient_mul (Nat.coprime_of_squarefree_mul hs), Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- Pass from an actual finite orthogonal support to the cofactor coefficient.
Only squarefree membership matters: baseline sets may contain squareful `d`.
After importing f275, `rawLambda` can be replaced by its literal divisor-sum
formula without transporting any dependent occurrence of `S`. -/
theorem lambda_eq_rawLambda (C : Palette) (A : Arm) (S : Finset ℕ)
    (hS : ∀ d, Squarefree d → (d ∈ S ↔ Orth C A d)) (m : ℕ) :
    lambda C A m = if A.mLo < m ∧ m ≤ A.mHi then rawLambda S m else 0 := by
  classical
  by_cases hm : A.mLo < m ∧ m ≤ A.mHi
  · rw [lambda, if_pos hm, if_pos hm, mul_sum]
    let I := (Icc 1 (A.dHi/m)).filter (fun j ↦ j.Coprime m ∧ Orth C A (j*m))
    let Q := (S.filter (m ∣ ·)).filter Squarefree
    let c := (-1 : ℝ)^m.primeFactors.card * m
    have hm0 : 0 < m := Nat.zero_lt_of_lt hm.1
    calc
      _ = ∑ d ∈ Q, c * orthMass d := by
        change (∑ j ∈ I, weight m * jMass j) = _
        apply sum_bij (fun j _ ↦ j*m)
        · intro j hj
          obtain ⟨_,_,ho⟩ := mem_filter.mp hj
          have hs : Squarefree (j*m) := ho.2.2.1
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hS _ hs).mpr ho,dvd_mul_left m j⟩,hs⟩
        · exact fun _ _ _ _ ↦ Nat.mul_right_cancel hm0
        · intro d hd
          obtain ⟨hd,hs⟩ := mem_filter.mp hd
          obtain ⟨hS',hmd⟩ := mem_filter.mp hd
          obtain ⟨j,he⟩ := hmd
          rw [mul_comm] at he
          subst d
          have ho := (hS _ hs).mp hS'
          refine ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hm0).mpr ho.2.1⟩,
            Nat.coprime_of_squarefree_mul hs,ho⟩,rfl⟩
          exact Nat.pos_of_ne_zero hs.of_mul_left.ne_zero
        · intro j hj
          exact term_of_squarefree (mem_filter.mp hj).2.2.2.2.1
      _ = _ := by
        rw [← mul_sum]
        change c * (∑ d ∈ (S.filter (m ∣ ·)).filter Squarefree, orthMass d) = c * _
        congr 1
        exact sum_filter_of_ne (fun d _ h ↦ by by_contra hn; exact h (by simp [orthMass, hn]))
  · simp [lambda,hm]

/-- Exact slots for f291 with coefficients directly in the f275 divisor-sum
presentation. This requires only a specification of each orthogonal support,
not a hypothesis about any coefficient values or the kernel on the extension. -/
theorem block_rawLambda (C : Palette) (A B : Arm) (S T : Finset ℕ)
    (hS : ∀ d, Squarefree d → (d ∈ S ↔ Orth C A d))
    (hT : ∀ d, Squarefree d → (d ∈ T ↔ Orth C B d)) (R J L : ℕ) {g r : ℕ}
    (hg : 0 < g) (hr : 0 < r) (hJ : A.dHi / (A.mLo+1) ≤ J) (hL : B.dHi / (B.mLo+1) ≤ L)
    (ha : ∀ j ∈ Icc 1 J, Clean C A (j*(g*r))) (hb : ∀ k ∈ Icc 1 L, Clean C B (k*(g*r)))
    (D : ℕ → ℝ) : GcdLayers29.block R g r
        (fun m ↦ if A.mLo < m ∧ m ≤ A.mHi then rawLambda S m else 0)
        (fun e ↦ if B.mLo < e ∧ e ≤ B.mHi then rawLambda T e else 0) D =
      ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 L, shellBlock C A B R g r j k D := by
  rw [← funext (lambda_eq_rawLambda C A S hS), ← funext (lambda_eq_rawLambda C B T hT)]
  exact block_lambda C A B R J L hg hr hJ hL ha hb D

/-! ## Support and rectangular-cutoff adapters -/

/-- The standard D0 baseline, with large monomial range `(X,R]` and `0<d≤B`. -/
def Arm.D0 (X R B : ℕ) (P : Set ℕ) : Arm := ⟨false,0,X,R,0,B,P⟩
/-- The standard D1 extension, with large monomial range `(X,R]` and `B<d≤R`. -/
def Arm.D1 (X R B U : ℕ) (P : Set ℕ) : Arm := ⟨true,U,X,R,B,R,P⟩

theorem on_iff_primeFactors {S : Set ℕ} {n : ℕ} (hn : 0 < n) :
    On S n ↔ ∀ p ∈ n.primeFactors, p ∈ S := by
  simp only [Nat.mem_primeFactors_of_ne_zero hn.ne', and_imp, On, hn, true_and]

/-- For squarefree orthogonal supports the full primary part agrees with the
usual product of the *distinct* selected primes. Not used on the extended modulus. -/
theorem part_eq_prod_primeFactors {n : ℕ} (hn : Squarefree n) (S : Set ℕ) :
    part S n = ∏ p ∈ n.primeFactors.filter (· ∈ S), p := by
  classical
  let f := fun p : ℕ ↦ decide (p ∈ S)
  have h := List.prod_toFinset id (hn.nodup_primeFactorsList.filter f)
  simpa [part,f,List.toFinset_filter,Nat.toFinset_factors] using h.symm

theorem tags_eq_inter (C : Palette) {d : ℕ} (hd : 0 < d) : tags C d = C.T ∩ d.primeFactors := by
  ext p
  rw [tags, mem_filter, mem_inter, Nat.mem_primeFactors_of_ne_zero hd.ne']
  exact ⟨fun ⟨hp,hpd⟩ ↦ ⟨hp,C.prime p hp,hpd⟩,fun ⟨hp,_,hpd⟩ ↦ ⟨hp,hpd⟩⟩

theorem Shape.no_tag_dvd_rest {C : Palette} {A : Arm} {E p n : ℕ} (h : Shape C A E p n)
    (ht : A.tagged = true) {q : ℕ} (hq : q ∈ C.T) : ¬q ∣ n :=
  fun hd ↦ (h.rest.2 q (C.prime q hq) hd).2 (by simpa [tagSet,ht] using hq)

theorem tagBank_base (C : Palette) {A : Arm} (ht : A.tagged = false) (j K : ℕ) :
    tagBank C A j K = {1} := by
  have h1 : FactorOK A (j*K) 1 := ⟨⟨squarefree_one,On.one _⟩, by simp⟩
  simp [tagBank,bank,ht,h1]

theorem pnSum_base (C : Palette) {A : Arm} (ht : A.tagged = false) (j K X E : ℕ)
    (Z : ℕ → ℕ → ℝ) : pnSum C A j K X E Z = ∑ t ∈ restBank C A j K X,
      if Slab A j K X E t then weight t * Z 1 t else 0 := by
  rw [pnSum_rect,tagBank_base C ht]; simp

/-- On a positive frozen shell the sole mixed cutoff is an explicit integer
interval for `p*n`, with no rounding loss. It may be empty. -/
def slabLo (A : Arm) (j K E : ℕ) := max (A.mLo / (K*E)) (A.dLo / (j*K*E))
def slabHi (A : Arm) (j K X E : ℕ) := min (X / E) (min (A.mHi / (K*E)) (A.dHi / (j*K*E)))

theorem slab_iff (A : Arm) (X z : ℕ) {j K E : ℕ} (hj : 0 < j) (hK : 0 < K) (hE : 0 < E) :
    Slab A j K X E z ↔ slabLo A j K E < z ∧ z ≤ slabHi A j K X E := by
  simp only [slabLo,slabHi,max_lt_iff,le_min_iff,
    Nat.div_lt_iff_lt_mul (Nat.mul_pos hK hE),Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos hj hK) hE),
    Nat.le_div_iff_mul_le hE,Nat.le_div_iff_mul_le (Nat.mul_pos hK hE),
    Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos hj hK) hE),Slab,Size]
  rw [mul_comm z E, mul_comm z (K*E), mul_comm z (j*K*E)]
  simp only [mul_assoc]
  tauto

/-- Either arm can be fixed first when consuming a cancellation estimate. -/
theorem pnSum_comm (C : Palette) (A B : Arm) (j k K X E E' : ℕ) (Z : ℕ → ℕ → ℕ → ℕ → ℝ) :
    pnSum C A j K X E (fun p n ↦ pnSum C B k K X E' (Z p n)) =
    pnSum C B k K X E' (fun p' t ↦ pnSum C A j K X E (fun p n ↦ Z p n p' t)) := by
  unfold pnSum
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by ring))

/-- Unit condition for a rational-host denominator `v` supported off the host. -/
theorem match_coprime_period {C : Palette} {A B : Arm} {E p n E' p' t v : ℕ}
    (g r : ℕ) (hv : On C.Fᶜ v) (h : Shape C A E p n) (h' : Shape C B E' p' t) :
    (matchMod C g r p n p' t).Coprime (v * offMod C g r E E') := by
  obtain ⟨hw,hs⟩ := modulus_on g r h h'
  exact hs.coprime (On.mul_iff.mpr ⟨hv,hw⟩) (fun _ hm ho ↦ ho hm)

end
end Erdos970.HostFreeze29

#print axioms Erdos970.HostFreeze29.sum_valid
#print axioms Erdos970.HostFreeze29.modulus_parts
#print axioms Erdos970.HostFreeze29.frozenBlock_shells
#print axioms Erdos970.HostFreeze29.block_rawLambda
