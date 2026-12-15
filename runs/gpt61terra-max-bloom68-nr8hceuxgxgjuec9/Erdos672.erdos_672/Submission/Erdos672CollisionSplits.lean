import Submission.Erdos672Audit

/-!
# Collision splitting and prime-power steps in Erdős 672

The central new theorem `odd_prime_power_collisionPairs_card_le_four` is
unconditional on the AP product and holds at every length with index span at
least four. Combined with the kernel-proved prime-incidence budget, this
excludes all squares (and hence all even powers) for every odd prime-power
step larger than the index span at lengths 27 through 200. The length-110
instance covers arbitrarily large steps and initial terms.

The odd/even unitary-divisor splitting, further quantitative restrictions,
and finite computation for all reduced prime-power steps at length 110 are
recorded separately in `Erdos672CollisionSplits.md`; they are not asserted to
be kernel-checked here. Neither specification placeholder is used.
-/

set_option maxRecDepth 8192

namespace Erdos672CollisionSplits

/-- Equality of the two split representations, with the small parameters
smaller than the large coprime factor, forces all three parameters equal. -/
theorem split_parameter_rigidity
    {u v B₁ B₂ A₁ A₂ C₁ C₂ : ℕ}
    (_hu : 0 < u) (hv : 0 < v) (hcop : u.Coprime v)
    (hb₁ : B₁ < v) (hb₂ : B₂ < v) (hc₁ : C₁ < v) (hc₂ : C₂ < v)
    (heq : B₁*u^2 + A₁*v^2 + C₂*u*v = B₂*u^2 + A₂*v^2 + C₁*u*v) :
    B₁ = B₂ ∧ C₁ = C₂ ∧ A₁ = A₂ := by
  have hmod : B₁*u^2 ≡ B₂*u^2 [MOD v] := by
    have hm := congrArg (fun x : ℕ => x % v) heq
    change (B₁*u^2)%v = (B₂*u^2)%v
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using hm
  have hBmod : B₁ ≡ B₂ [MOD v] :=
    hmod.cancel_right_of_coprime (hcop.symm.pow_right 2)
  have hB : B₁ = B₂ := hBmod.eq_of_lt_of_lt hb₁ hb₂
  have heq' : A₁*v + C₂*u = A₂*v + C₁*u := by
    apply Nat.eq_of_mul_eq_mul_right hv
    nlinarith [heq, hB]
  have hCmod : C₁*u ≡ C₂*u [MOD v] := by
    have hm := congrArg (fun x : ℕ => x % v) heq'
    change (C₁*u)%v = (C₂*u)%v
    simpa [Nat.add_mod, Nat.mul_mod] using hm.symm
  have hC : C₁ = C₂ :=
    (hCmod.cancel_right_of_coprime hcop.symm).eq_of_lt_of_lt hc₁ hc₂
  have hA : A₁ = A₂ := by
    apply Nat.eq_of_mul_eq_mul_right hv
    rw [hC] at heq'
    omega
  exact ⟨hB,hC,hA⟩

/-- One large coprime factor of a common split identifies a collision pair.
This arithmetic lemma is independent of any square-product hypothesis. -/
theorem same_split_rigidity
    {K u v N c z i j i' j' a a' r r' s s' : ℕ}
    (hK : 4 ≤ K) (hu : 0 < u) (hcop : u.Coprime v) (hv : K^2 < v)
    (hc : 0 < c) (hc2 : c ≤ 2) (hz : 0 < z)
    (hij : i < j) (hj : j ≤ K) (hij' : i' < j') (hj' : j' ≤ K)
    (ha : Squarefree a) (ha' : Squarefree a')
    (hr : 0 < r) (hr' : 0 < r') (hs : 0 < s) (hs' : 0 < s')
    (hgap : j-i = z*a*r*s) (hgap' : j'-i' = z*a'*r'*s')
    (h₁ : N+c*(i+j)*(u*v) = a*((u*r)^2+(v*s)^2))
    (h₂ : N+c*(i'+j')*(u*v) = a'*((u*r')^2+(v*s')^2)) :
    i = i' ∧ j = j' := by
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have ha0' : 0 < a' := Nat.pos_of_ne_zero ha'.ne_zero
  have hg : a*r*s ≤ K := by
    calc
      a*r*s ≤ z*(a*r*s) := Nat.le_mul_of_pos_left _ hz
      _ = j-i := by rw [hgap]; ring
      _ ≤ K := by omega
  have hg' : a'*r'*s' ≤ K := by
    calc
      a'*r'*s' ≤ z*(a'*r'*s') := Nat.le_mul_of_pos_left _ hz
      _ = j'-i' := by rw [hgap']; ring
      _ ≤ K := by omega
  have har : a*r ≤ K := (Nat.le_mul_of_pos_right _ hs).trans hg
  have har' : a'*r' ≤ K := (Nat.le_mul_of_pos_right _ hs').trans hg'
  have hrK : r ≤ K := (Nat.le_mul_of_pos_left r ha0).trans har
  have hrK' : r' ≤ K := (Nat.le_mul_of_pos_left r' ha0').trans har' 
  have hB : a*r^2 < v := by
    have hh := Nat.mul_le_mul har hrK
    nlinarith only [hh,hv]
  have hB' : a'*r'^2 < v := by
    have hh := Nat.mul_le_mul har' hrK'
    nlinarith only [hh,hv]
  have hv4 : 4*K ≤ K^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right K hK
  have hC : c*(i+j) < v := by
    have hs1 : i+j ≤ 2*K := by omega
    have hmul := Nat.mul_le_mul hc2 hs1
    nlinarith only [hmul,hv4,hv]
  have hC' : c*(i'+j') < v := by
    have hs1 : i'+j' ≤ 2*K := by omega
    have hmul := Nat.mul_le_mul hc2 hs1
    nlinarith only [hmul,hv4,hv]
  have heq : (a*r^2)*u^2 + (a*s^2)*v^2 + (c*(i'+j'))*u*v =
      (a'*r'^2)*u^2 + (a'*s'^2)*v^2 + (c*(i+j))*u*v := by
    nlinarith only [h₁,h₂]
  obtain ⟨hBr, hsum, hAs⟩ := split_parameter_rigidity hu (by omega) hcop
    hB hB' hC hC' heq
  have hapos : a*r^2 ≠ 0 := by positivity
  have hac : a = a' := by
    calc
      a = Erdos672HeightPartial.squarefreeCore (a*r^2) :=
        (Erdos672HeightPartial.squarefreeCore_unique hapos ha rfl).symm
      _ = Erdos672HeightPartial.squarefreeCore (a'*r'^2) := by rw [hBr]
      _ = a' := Erdos672HeightPartial.squarefreeCore_unique (by positivity) ha' rfl
  subst a'
  have hre : r = r' := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    (Nat.eq_of_mul_eq_mul_left ha0 hBr)
  have hse : s = s' := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    (Nat.eq_of_mul_eq_mul_left ha0 hAs)
  have hsum' : i+j = i'+j' := Nat.eq_of_mul_eq_mul_left hc hsum
  rw [hre,hse] at hgap
  have : j-i = j'-i' := by rw [hgap,hgap']
  omega

/-- Given an actual pair of terms and a coprime-factor split of its two root
factors, obtain both the divided index-gap relation and the norm identity.
The scaling covers odd steps (e=g=z=1) and even steps (e=2, g*z=4). -/
theorem actual_collision_scaled_split
    {n d i j a x y u v r s e g z : ℕ}
    (hij : i < j) (hu : 0 < u) (hv : 0 < v) (hg : 0 < g)
    (he : e^2 = g*z) (hd : d = g*u*v)
    (hx : n+i*d = a*x^2) (hy : n+j*d = a*y^2)
    (hminus : y = x+e*u*r) (hplus : y+x = e*v*s) :
    j-i = z*a*r*s ∧
      4*n+2*(i+j)*(g*u*v) = a*e^2*((u*r)^2+(v*s)^2) := by
  have hdiff : y^2 = x^2+e^2*((u*r)*(v*s)) := by
    have hs : y^2 = x^2+(e*u*r)*(y+x) := by rw [hminus]; ring
    rw [hs, hplus]
    ring
  have hinc : n+j*d = (n+i*d)+(j-i)*d := by
    have hs : i+(j-i)=j := Nat.add_sub_of_le (Nat.le_of_lt hij)
    calc
      n+j*d = n+(i+(j-i))*d := by rw [hs]
      _ = (n+i*d)+(j-i)*d := by ring
  have hgap : (j-i)*d = a*(e^2*((u*r)*(v*s))) := by
    have hh := congrArg (fun t : ℕ => a*t) hdiff
    rw [mul_add] at hh
    omega
  have hcancel : (j-i)*(g*u*v) = (z*a*r*s)*(g*u*v) := by
    calc
      _ = a*(e^2*((u*r)*(v*s))) := by simpa only [hd] using hgap
      _ = _ := by rw [he]; ring
  have hgap' : j-i=z*a*r*s := Nat.eq_of_mul_eq_mul_right (by positivity) hcancel
  have hsq : (e*u*r)^2+(e*v*s)^2=2*(x^2+y^2) := by
    rw [← hplus, hminus]
    ring
  refine ⟨hgap', ?_⟩
  calc
    4*n+2*(i+j)*(g*u*v) = 2*((n+i*d)+(n+j*d)) := by rw [hd]; ring
    _ = 2*a*(x^2+y^2) := by rw [hx,hy]; ring
    _ = a*((e*u*r)^2+(e*v*s)^2) := by rw [hsq]; ring
    _ = a*e^2*((u*r)^2+(v*s)^2) := by ring

/-- Dividing the repeated core out of the index gap forces the step to
divide the difference of the two integer root-squares. -/
theorem repeated_core_divided_gap {n d i j : ℕ}
    (hcop : n.gcd d = 1) (hij : i < j)
    (heq : Erdos672HeightPartial.squarefreeCore (n+i*d) =
      Erdos672HeightPartial.squarefreeCore (n+j*d)) :
    ∃ b : ℕ, 0 < b ∧
      j-i = Erdos672HeightPartial.squarefreeCore (n+i*d)*b ∧
      (Erdos672HeightPartial.squarePart (n+j*d))^2 =
        (Erdos672HeightPartial.squarePart (n+i*d))^2+b*d := by
  let a := Erdos672HeightPartial.squarefreeCore (n+i*d)
  let x := Erdos672HeightPartial.squarePart (n+i*d)
  let y := Erdos672HeightPartial.squarePart (n+j*d)
  have ha : 0 < a := Nat.pos_of_ne_zero
    (Erdos672HeightPartial.squarefreeCore_squarefree _).ne_zero
  have hdiv : a ∣ j-i := Erdos672Audit.repeated_core_dvd_index_gap hcop heq
  obtain ⟨b,hb⟩ := hdiv
  have hbpos : 0 < b := by
    by_contra h
    have hz : b=0 := by omega
    simp [hz] at hb
    omega
  have hx : n+i*d = a*x^2 := Erdos672HeightPartial.squarefreeCore_mul_squarePart _
  have hy : n+j*d = a*y^2 := by
    simpa only [←heq] using
      Erdos672HeightPartial.squarefreeCore_mul_squarePart (n+j*d)
  have hinc : n+j*d = (n+i*d)+(j-i)*d := by
    have hs : i+(j-i)=j := Nat.add_sub_of_le (Nat.le_of_lt hij)
    calc
      n+j*d = n+(i+(j-i))*d := by rw [hs]
      _ = (n+i*d)+(j-i)*d := by ring
  have hs : a*(x^2+b*d)=a*y^2 := by
    calc
      a*(x^2+b*d) = a*x^2+(a*b)*d := by ring
      _ = (n+i*d)+(j-i)*d := by rw [hx, hb]
      _ = n+j*d := hinc.symm
      _ = a*y^2 := hy
  exact ⟨b,hbpos,hb,(Nat.eq_of_mul_eq_mul_left ha hs).symm⟩

/-- For a large odd prime-power step, a collision has root sum divisible by
the whole step. This uses the index-gap quotient b ≤ K. -/
theorem odd_prime_power_forces_root_sum
    {p e K b x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hlarge : K < p^e) (hb : b ≤ K) (hxy : x < y)
    (hcop : x.Coprime (p^e)) (hsq : y^2 = x^2+b*p^e) :
    p^e ∣ x+y := by
  have hpos : 0 < p^e := pow_pos hp.pos _
  have hpdiv : p ∣ p^e := dvd_pow_self p he.ne'
  have hcpx : p.Coprime x := (hcop.coprime_dvd_right hpdiv).symm
  have hnotx : ¬p ∣ x := hp.coprime_iff_not_dvd.mp hcpx
  have hfact : (y-x)*(y+x) = b*p^e := by
    have heq : (y-x)+x = y := Nat.sub_add_cancel (Nat.le_of_lt hxy)
    have hm := congrArg (fun t : ℕ => t*(y+x)) heq
    nlinarith only [hm,hsq]
  have hdvd : p^e ∣ (y-x)*(y+x) := by rw [hfact]; exact dvd_mul_left _ _
  have hnot2 : ¬p ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hpmin := hp.two_le
    omega
  by_cases hpdiff : p ∣ y-x
  · have hpsumnot : ¬p ∣ y+x := by
      intro hps
      have hh := Nat.dvd_sub hps hpdiff
      have heq : (y+x)-(y-x)=2*x := by omega
      rw [heq] at hh
      rcases hp.dvd_mul.mp hh with hp2' | hpx
      · exact hnot2 hp2'
      · exact hnotx hpx
    have hcpsum : (p^e).Coprime (y+x) :=
      (hp.coprime_iff_not_dvd.mpr hpsumnot).pow_left e
    have hdiff : p^e ∣ y-x := hcpsum.dvd_of_dvd_mul_right hdvd
    have hdiffpos : 0 < y-x := by omega
    have hdl : p^e ≤ y-x := Nat.le_of_dvd hdiffpos hdiff
    obtain ⟨t,ht⟩ := hdiff
    have htpos : 0 < t := by
      by_contra hh
      have ht0 : t=0 := by omega
      simp [ht0] at ht
      omega
    have heq : b = t*(y+x) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [ht] at hfact
      nlinarith only [hfact]
    have hsumle : y+x ≤ b := by
      rw [heq]
      exact Nat.le_mul_of_pos_left _ htpos
    omega
  · have hcpdiff : (p^e).Coprime (y-x) :=
      (hp.coprime_iff_not_dvd.mpr hpdiff).pow_left e
    have hsum := hcpdiff.dvd_of_dvd_mul_left hdvd
    simpa [add_comm] using hsum

/-- Square roots of primitive AP terms are units modulo any divisor of the step. -/
theorem squarePart_coprime_of_step {n d D i : ℕ} (hcop : n.gcd d = 1)
    (hD : D ∣ d) : (Erdos672HeightPartial.squarePart (n+i*d)).Coprime D := by
  let m := n+i*d
  have hm : m.Coprime d := (Nat.coprime_add_mul_right_left n d i).2 hcop
  have hr : Erdos672HeightPartial.squarePart m ∣ m := by
    conv_rhs => rw [Erdos672HeightPartial.squarefreeCore_mul_squarePart m]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  exact (Nat.Coprime.coprime_dvd_left hr hm).coprime_dvd_right hD

/-- The preceding root-sum restriction for actual primitive AP terms. -/
theorem actual_odd_prime_power_root_sum {n p e K i j : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hlarge : K < p^e) (hcop : n.gcd (p^e) = 1)
    (hij : i < j) (hj : j ≤ K)
    (heq : Erdos672HeightPartial.squarefreeCore (n+i*p^e) =
      Erdos672HeightPartial.squarefreeCore (n+j*p^e)) :
    p^e ∣ Erdos672HeightPartial.squarePart (n+i*p^e) +
      Erdos672HeightPartial.squarePart (n+j*p^e) := by
  obtain ⟨b,hbpos,hgap,hsq⟩ := repeated_core_divided_gap hcop hij heq
  let a := Erdos672HeightPartial.squarefreeCore (n+i*p^e)
  have ha : 0 < a := Nat.pos_of_ne_zero
    (Erdos672HeightPartial.squarefreeCore_squarefree _).ne_zero
  have hb : b ≤ K := by
    calc
      b ≤ a*b := Nat.le_mul_of_pos_left b ha
      _ = j-i := hgap.symm
      _ ≤ K := by omega
  have hxy : Erdos672HeightPartial.squarePart (n+i*p^e) <
      Erdos672HeightPartial.squarePart (n+j*p^e) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    have hpd : 0 < p^e := pow_pos hp.pos _
    nlinarith only [hsq,hbpos,hpd]
  apply odd_prime_power_forces_root_sum hp hp2 he hlarge hb hxy
    (squarePart_coprime_of_step hcop (dvd_refl (p^e)))
  exact hsq

/-- For an actual odd-prime-power collision with D > K, construct the
bounded profile used by the four-value argument. -/
theorem odd_prime_power_collision_profile {n p e K i j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hlarge : K < p^e) (hcop : n.gcd (p^e) = 1)
    (hij : i < j) (hj : j ≤ K)
    (heq : Erdos672HeightPartial.squarefreeCore (n+i*p^e) =
      Erdos672HeightPartial.squarefreeCore (n+j*p^e)) :
    ∃ s B : ℕ, 0 < s ∧
      4*n+2*(i+j)*p^e = B+
        Erdos672HeightPartial.squarefreeCore (n+i*p^e)*s^2*(p^e)^2 ∧
      B ≤ 2*K*(j-i) := by
  let d := p^e
  let a := Erdos672HeightPartial.squarefreeCore (n+i*d)
  let x := Erdos672HeightPartial.squarePart (n+i*d)
  let y := Erdos672HeightPartial.squarePart (n+j*d)
  have hd : 0 < d := pow_pos hp.pos _
  have ha : 0 < a := Nat.pos_of_ne_zero
    (Erdos672HeightPartial.squarefreeCore_squarefree _).ne_zero
  have hx : n+i*d = a*x^2 := Erdos672HeightPartial.squarefreeCore_mul_squarePart _
  have hy : n+j*d = a*y^2 := by
    have heq' : a = Erdos672HeightPartial.squarefreeCore (n+j*d) := heq
    change n+j*d = a*(Erdos672HeightPartial.squarePart (n+j*d))^2
    rw [heq']
    exact Erdos672HeightPartial.squarefreeCore_mul_squarePart _
  have hxpos : 0 < x := by
    by_contra h
    have : x=0 := by omega
    simp [this] at hx
    omega
  obtain ⟨b,hbpos,hbgap,hsq⟩ := repeated_core_divided_gap hcop hij heq
  have hxy : x < y := by
    change y^2 = x^2+b*d at hsq
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [hsq,hbpos,hd]
  have hsum : d ∣ x+y := actual_odd_prime_power_root_sum hp hp2 he hlarge hcop hij hj heq
  obtain ⟨s,hs⟩ := hsum
  have hspos : 0 < s := by
    by_contra h
    have : s=0 := by omega
    simp [this] at hs
    omega
  let r := y-x
  have hrpos : 0 < r := by dsimp [r]; omega
  have hminus : y = x+1*1*r := by dsimp [r]; omega
  have hplus : y+x = 1*d*s := by simpa [add_comm] using hs
  have H := actual_collision_scaled_split (u := 1) (v := d) (e := 1) (g := 1)
    (z := 1) hij (by decide) hd (by decide) (by decide) (by simp) hx hy hminus hplus
  have hgap : j-i = a*r*s := by simpa using H.1
  have hsig : 4*n+2*(i+j)*d = a*r^2+(a*s^2)*d^2 := by
    simp only [one_mul, one_pow] at H
    nlinarith only [H.2]
  have hg : a*r*s ≤ K := by rw [←hgap]; omega
  have har : a*r ≤ K := (Nat.le_mul_of_pos_right _ hspos).trans hg
  have hrK : r ≤ K := (Nat.le_mul_of_pos_left r ha).trans har
  have hbnd : a*r^2 ≤ 2*K*(j-i) := by
    have hh := Nat.mul_le_mul (Nat.le_mul_of_pos_right (a*r) hspos) hrK
    rw [←hgap] at hh
    nlinarith only [hh]
  exact ⟨s, a*r^2, hspos, hsig, hbnd⟩

/-- Three unit roots with pairwise sums divisible by D would force D | 2. -/
theorem three_unit_roots_force_dvd_two {D x y z : ℕ}
    (hcop : x.Coprime D) (hxy : D ∣ x+y) (hxz : D ∣ x+z)
    (hyz : D ∣ y+z) : D ∣ 2 := by
  have hs : D ∣ (x+y)+(x+z)-(y+z) := Nat.dvd_sub (dvd_add hxy hxz) hyz
  have heq : (x+y)+(x+z)-(y+z) = 2*x := by omega
  rw [heq] at hs
  exact hcop.symm.dvd_of_dvd_mul_right hs

/-- If the large split factor exceeds the index span, the quadratic
coefficients of any two normalized collision signatures differ by < 4. -/
theorem signature_coefficient_spacing
    {K D N c S₁ S₂ B₁ B₂ A₁ A₂ t : ℕ}
    (hD : K < D) (hc : c ≤ 2) (hS : S₁ ≤ 2*K) (hh : t ≤ S₂)
    (hB : B₂ ≤ c*K*t)
    (h₁ : N+c*S₁*D = B₁+A₁*D^2)
    (h₂ : N+c*S₂*D = B₂+A₂*D^2) :
    A₁ < A₂+4 := by
  have hbd : B₂ ≤ c*S₂*D := by
    calc
      B₂ ≤ c*K*t := hB
      _ ≤ c*D*S₂ := by gcongr
      _ = c*S₂*D := by ring
  have hsbd : c*S₁*D ≤ 4*K*D := by
    calc
      c*S₁*D ≤ 2*(2*K)*D := by gcongr
      _ = 4*K*D := by ring
  have hkey : A₁*D^2 ≤ A₂*D^2+4*K*D := by omega
  by_contra h
  have hdiff : A₂+4 ≤ A₁ := by omega
  have hmul := Nat.mul_le_mul_right (D^2) hdiff
  have hdk : 4*K*D < 4*D^2 := by nlinarith only [hD]
  nlinarith only [hkey,hmul,hdk]

/-- An injective finite family of natural coefficients lying in an interval
of width four has at most four members. -/
theorem card_le_four_of_spread {α : Type*} [DecidableEq α]
    (s : Finset α) (A : α → ℕ)
    (hinj : Set.InjOn A (s : Set α))
    (hspread : ∀ i ∈ s, ∀ j ∈ s, A i < A j+4) : s.card ≤ 4 := by
  classical
  by_cases hs : s.Nonempty
  · let t := s.image A
    have ht : t.Nonempty := hs.image A
    let m := t.min' ht
    have hm : m ∈ t := Finset.min'_mem t ht
    obtain ⟨j,hj,hjA⟩ := Finset.mem_image.mp hm
    have hsubset : t ⊆ Finset.Ico m (m+4) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      apply Finset.mem_Ico.mpr
      constructor
      · exact Finset.min'_le t (A i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      · rw [← hjA]
        exact hspread i hi j hj
    have hcard := Finset.card_le_card hsubset
    have heq : t.card = s.card := Finset.card_image_of_injOn hinj
    rw [heq, Nat.card_Ico] at hcard
    omega
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

/-- All ordered-in-index collision pairs in a finite initial segment. -/
def collisionPairs (k : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range k).product (Finset.range k)).filter
    (fun p => p.1 < p.2 ∧ f p.1 = f p.2)

/-- If no value occurs three times, its label identifies its collision pair. -/
theorem collision_core_injective_of_no_three (k : ℕ) (f : ℕ → ℕ)
    (hno : ∀ i j l, i < j → j < l → l < k → f i = f j → f j = f l → False) :
    Set.InjOn (fun p : ℕ × ℕ => f p.1) (collisionPairs k f : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  obtain ⟨i,j⟩ := p
  obtain ⟨u,v⟩ := q
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hpij := hp'.2.1
  have hquv := hq'.2.1
  have hfij := hp'.2.2
  have hfuv := hq'.2.2
  have hkij := Finset.mem_product.mp hp'.1
  have hkuv := Finset.mem_product.mp hq'.1
  have hjk := Finset.mem_range.mp hkij.2
  have hvk := Finset.mem_range.mp hkuv.2
  have hiu : i = u := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno i u v hlt hquv hvk heq hfuv
    · exact hno u i j hgt hpij hjk heq.symm hfij
  subst u
  have hjv : j = v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno i j v hpij hlt hvk hfij (hfij.symm.trans hfuv)
    · exact hno i v j hquv hgt hjk hfuv (hfuv.symm.trans hfij)
  subst v
  rfl

/-- Pairwise root-sum divisibility excludes three positions in one class. -/
theorem no_three_of_root_sums (k D : ℕ) (f x : ℕ → ℕ)
    (hD : 2 < D) (hun : ∀ i < k, (x i).Coprime D)
    (hsum : ∀ i j, i < j → j < k → f i = f j → D ∣ x i+x j) :
    ∀ i j l, i < j → j < l → l < k → f i = f j → f j = f l → False := by
  intro i j l hij hjl hlk hijc hjlc
  have hdvd := three_unit_roots_force_dvd_two (hun i (by omega))
    (hsum i j hij (by omega) hijc)
    (hsum i l (by omega) hlk (hijc.trans hjlc))
    (hsum j l hjl hlk hjlc)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

/-- Each non-first occurrence of a value gives a distinct collision pair. -/
theorem card_le_image_card_add_collisionPairs (k : ℕ) (f : ℕ → ℕ) :
    k ≤ ((Finset.range k).image f).card + (collisionPairs k f).card := by
  classical
  let extra : Finset ℕ := (Finset.range k).filter
    (fun i => ∃ j, j < i ∧ f j = f i)
  let first : Finset ℕ := (Finset.range k).filter
    (fun i => ¬∃ j, j < i ∧ f j = f i)
  have hfirst : first.card ≤ ((Finset.range k).image f).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩
    · intro i hi j hj heq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hj' ⟨i,hij,heq⟩
      · exact hi' ⟨j,hji,heq.symm⟩
  let choosePrev (i : ℕ) : ℕ :=
    if h : ∃ j, j < i ∧ f j = f i then Nat.find h else 0
  have hprev : ∀ i ∈ extra, choosePrev i < i ∧ f (choosePrev i) = f i := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simpa only [choosePrev, dif_pos h] using Nat.find_spec h
  have hextra : extra.card ≤ (collisionPairs k f).card := by
    apply Finset.card_le_card_of_injOn (fun i => (choosePrev i, i))
    · intro i hi
      have ik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have h := hprev i hi
      change (choosePrev i, i) ∈ collisionPairs k f
      unfold collisionPairs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr ik⟩, h⟩
    · intro i hi j hj heq
      exact congrArg Prod.snd heq
  have hsplit : extra.card + first.card = k := by
    simpa [extra, first] using
      (Finset.card_filter_add_card_filter_not
        (s := Finset.range k) (fun i => ∃ j, j < i ∧ f j = f i))
  omega

/-- The existing 110-term incidence theorem implies at least sixteen
collision pairs, without assuming disjointness. -/
theorem collisionPairs_at_least_16_of_square_product {n d q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ i ∈ Finset.range 110, (n+i*d)) = q^2) :
    16 ≤ (collisionPairs 110 (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d))).card := by
  have h := card_le_image_card_add_collisionPairs 110
    (fun i => Erdos672HeightPartial.squarefreeCore (n+i*d))
  have hd := Erdos672Audit.distinct_core_count_110 hn hcop hprod
  omega

/-- If actual collision pairs can be equipped with injective normalized
quadratic profiles at a factor D > 109, the 110-term product is nonsquare.
The existence/injectivity of these profiles is an explicit hypothesis. -/
theorem no_square_of_normalized_profiles_110 {n d D N c : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hD : 109 < D) (hc : c ≤ 2)
    (A B : ℕ × ℕ → ℕ)
    (hinj : Set.InjOn A (collisionPairs 110 (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)) : Set (ℕ × ℕ)))
    (hsig : ∀ p ∈ collisionPairs 110 (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)),
      N+c*(p.1+p.2)*D = B p + A p*D^2)
    (hB : ∀ p ∈ collisionPairs 110 (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)),
      B p ≤ c*109*(p.2-p.1)) (q : ℕ) :
    (∏ i ∈ Finset.range 110, (n+i*d)) ≠ q^2 := by
  intro hprod
  let P := collisionPairs 110 (fun i =>
    Erdos672HeightPartial.squarefreeCore (n+i*d))
  have hspread : ∀ p ∈ P, ∀ r ∈ P, A p < A r + 4 := by
    intro p hp r hr
    have hp' := (Finset.mem_filter.mp hp).1
    have hr' := (Finset.mem_filter.mp hr).1
    have hpb := Finset.mem_product.mp hp'
    have hrb := Finset.mem_product.mp hr'
    have hp1 := Finset.mem_range.mp hpb.1
    have hp2 := Finset.mem_range.mp hpb.2
    have hbound : p.1+p.2 ≤ 2*109 := by omega
    have hrem : r.2-r.1 ≤ r.1+r.2 := by omega
    exact signature_coefficient_spacing hD hc hbound hrem (hB r hr)
      (hsig p hp) (hsig r hr)
  have hupper := card_le_four_of_spread P A hinj hspread
  have hlower := collisionPairs_at_least_16_of_square_product hn hcop hprod
  change 16 ≤ P.card at hlower
  omega

/-- A more concrete profile criterion: unit root sums imply the required
injectivity of the squarefree-times-square quadratic coefficients. -/
theorem no_square_of_root_sum_profiles_110 {n d D N c : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hD : 109 < D) (hc : c ≤ 2)
    (hDdvd : D ∣ d)
    (hsum : ∀ i j, i < j → j < 110 →
      Erdos672HeightPartial.squarefreeCore (n+i*d) =
        Erdos672HeightPartial.squarefreeCore (n+j*d) →
      D ∣ Erdos672HeightPartial.squarePart (n+i*d) +
        Erdos672HeightPartial.squarePart (n+j*d))
    (s B : ℕ × ℕ → ℕ)
    (hs : ∀ p ∈ collisionPairs 110 (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)), 0 < s p)
    (hsig : ∀ p ∈ collisionPairs 110 (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)),
      N+c*(p.1+p.2)*D = B p +
        (Erdos672HeightPartial.squarefreeCore (n+p.1*d))*(s p)^2*D^2)
    (hB : ∀ p ∈ collisionPairs 110 (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)),
      B p ≤ c*109*(p.2-p.1)) (q : ℕ) :
    (∏ i ∈ Finset.range 110, (n+i*d)) ≠ q^2 := by
  let f := fun i => Erdos672HeightPartial.squarefreeCore (n+i*d)
  let x := fun i => Erdos672HeightPartial.squarePart (n+i*d)
  let P := collisionPairs 110 f
  let A := fun p : ℕ × ℕ => f p.1*(s p)^2
  have hun : ∀ i < 110, (x i).Coprime D := by
    intro i _
    exact squarePart_coprime_of_step hcop hDdvd
  have hno := no_three_of_root_sums 110 D f x (by omega) hun hsum
  have hc_inj := collision_core_injective_of_no_three 110 f hno
  have hinj : Set.InjOn A (P : Set (ℕ × ℕ)) := by
    intro p hp r hr heq
    apply hc_inj hp hr
    have hp0 : 0 < f p.1 := Nat.pos_of_ne_zero
      (Erdos672HeightPartial.squarefreeCore_squarefree _).ne_zero
    have hr0 : 0 < f r.1 := Nat.pos_of_ne_zero
      (Erdos672HeightPartial.squarefreeCore_squarefree _).ne_zero
    have hsp : 0 < s p := hs p hp
    have hsr : 0 < s r := hs r hr
    have hpos : A p ≠ 0 := by dsimp [A]; positivity
    calc
      f p.1 = Erdos672HeightPartial.squarefreeCore (A p) := by
        symm
        exact Erdos672HeightPartial.squarefreeCore_unique hpos
          (Erdos672HeightPartial.squarefreeCore_squarefree _) rfl
      _ = Erdos672HeightPartial.squarefreeCore (A r) := by rw [heq]
      _ = f r.1 := by
        apply Erdos672HeightPartial.squarefreeCore_unique
        · dsimp [A]; positivity
        · exact Erdos672HeightPartial.squarefreeCore_squarefree _
        · rfl
  apply no_square_of_normalized_profiles_110 hn hcop hD hc A B hinj
  · exact hsig
  · exact hB

/-- The four-profile collision bound at an arbitrary index span. -/
theorem card_collisionPairs_le_four_of_root_sum_profiles
    {n d D N c K : ℕ} (hK : 4 ≤ K) (hcop : n.gcd d = 1)
    (hD : K < D) (hc : c ≤ 2) (hDdvd : D ∣ d)
    (hsum : ∀ i j, i < j → j < K+1 →
      Erdos672HeightPartial.squarefreeCore (n+i*d) =
        Erdos672HeightPartial.squarefreeCore (n+j*d) →
      D ∣ Erdos672HeightPartial.squarePart (n+i*d) +
        Erdos672HeightPartial.squarePart (n+j*d))
    (s B : ℕ × ℕ → ℕ)
    (hs : ∀ p ∈ collisionPairs (K+1) (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)), 0 < s p)
    (hsig : ∀ p ∈ collisionPairs (K+1) (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)),
      N+c*(p.1+p.2)*D = B p +
        (Erdos672HeightPartial.squarefreeCore (n+p.1*d))*(s p)^2*D^2)
    (hB : ∀ p ∈ collisionPairs (K+1) (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d)),
      B p ≤ c*K*(p.2-p.1)) :
    (collisionPairs (K+1) (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*d))).card ≤ 4 := by
  let f := fun i => Erdos672HeightPartial.squarefreeCore (n+i*d)
  let x := fun i => Erdos672HeightPartial.squarePart (n+i*d)
  let P := collisionPairs (K+1) f
  let A := fun p : ℕ × ℕ => f p.1*(s p)^2
  have hun : ∀ i < K+1, (x i).Coprime D := by
    intro i _
    exact squarePart_coprime_of_step hcop hDdvd
  have hno := no_three_of_root_sums (K+1) D f x (by omega) hun hsum
  have hc_inj := collision_core_injective_of_no_three (K+1) f hno
  have hinj : Set.InjOn A (P : Set (ℕ × ℕ)) := by
    intro p hp r hr heq
    apply hc_inj hp hr
    have hp0 : 0 < f p.1 := Nat.pos_of_ne_zero
      (Erdos672HeightPartial.squarefreeCore_squarefree _).ne_zero
    have hr0 : 0 < f r.1 := Nat.pos_of_ne_zero
      (Erdos672HeightPartial.squarefreeCore_squarefree _).ne_zero
    have hsp : 0 < s p := hs p hp
    have hsr : 0 < s r := hs r hr
    have hpos : A p ≠ 0 := by dsimp [A]; positivity
    calc
      f p.1 = Erdos672HeightPartial.squarefreeCore (A p) := by
        symm
        exact Erdos672HeightPartial.squarefreeCore_unique hpos
          (Erdos672HeightPartial.squarefreeCore_squarefree _) rfl
      _ = Erdos672HeightPartial.squarefreeCore (A r) := by rw [heq]
      _ = f r.1 := by
        apply Erdos672HeightPartial.squarefreeCore_unique
        · dsimp [A]; positivity
        · exact Erdos672HeightPartial.squarefreeCore_squarefree _
        · rfl
  have hspread : ∀ p ∈ P, ∀ r ∈ P, A p < A r+4 := by
    intro p hp r hr
    have hp' := (Finset.mem_filter.mp hp).1
    have hpb := Finset.mem_product.mp hp'
    have hp1 := Finset.mem_range.mp hpb.1
    have hp2 := Finset.mem_range.mp hpb.2
    have hbound : p.1+p.2 ≤ 2*K := by omega
    have hrem : r.2-r.1 ≤ r.1+r.2 := by omega
    exact signature_coefficient_spacing hD hc hbound hrem (hB r hr)
      (hsig p hp) (hsig r hr)
  exact card_le_four_of_spread P A hinj hspread

/-- **All-k collision rigidity.** Independently of the product, a primitive
positive progression with odd prime-power step larger than its index span
has at most four equal-kernel pairs. -/
theorem odd_prime_power_collisionPairs_card_le_four
    {n p e K : ℕ} (hK : 4 ≤ K) (hn : 0 < n) (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 0 < e) (hlarge : K < p^e)
    (hcop : n.gcd (p^e) = 1) :
    (collisionPairs (K+1) (fun i =>
      Erdos672HeightPartial.squarefreeCore (n+i*p^e))).card ≤ 4 := by
  classical
  let d := p^e
  let f := fun i => Erdos672HeightPartial.squarefreeCore (n+i*d)
  let P := collisionPairs (K+1) f
  have hsum : ∀ i j, i < j → j < K+1 → f i = f j →
      d ∣ Erdos672HeightPartial.squarePart (n+i*d) +
        Erdos672HeightPartial.squarePart (n+j*d) := by
    intro i j hij hj heq
    exact actual_odd_prime_power_root_sum hp hp2 he hlarge hcop hij (by omega) heq
  have hparam : ∀ t : ℕ × ℕ, ∃ s B : ℕ, t ∈ P →
      0 < s ∧
      4*n+2*(t.1+t.2)*d = B+f t.1*s^2*d^2 ∧
      B ≤ 2*K*(t.2-t.1) := by
    intro t
    by_cases ht : t ∈ P
    · have ht' := Finset.mem_filter.mp ht
      have htbound := Finset.mem_product.mp ht'.1
      have hj := Finset.mem_range.mp htbound.2
      obtain ⟨s,B,hs,hid,hB⟩ := odd_prime_power_collision_profile hn hp hp2 he
        hlarge hcop ht'.2.1 (by omega) ht'.2.2
      exact ⟨s,B,fun _ => ⟨hs,hid,hB⟩⟩
    · exact ⟨1,0,by simp [ht]⟩
  choose sf Bf husing using hparam
  apply card_collisionPairs_le_four_of_root_sum_profiles (D := d) (N := 4*n) (c := 2)
    hK hcop hlarge (by decide) (dvd_refl d) hsum sf Bf
  · intro t ht
    exact (husing t ht).1
  · intro t ht
    exact (husing t ht).2.1
  · intro t ht
    exact (husing t ht).2.2

/-- A prime-incidence budget leaving five or more collisions excludes
an odd prime-power step above the index span, at any length. -/
theorem no_square_odd_prime_power_of_incidence {n p e K q : ℕ} (b : ℕ)
    (hK : 4 ≤ K) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hlarge : K < p^e) (hcop : n.gcd (p^e) = 1)
    (hbudget : Erdos672HeightPartial.primeIncidenceBudget b (K+1)+5 ≤ K+1) :
    (∏ i ∈ Finset.range (K+1), (n+i*p^e)) ≠ q^2 := by
  intro hprod
  have hlower := card_le_image_card_add_collisionPairs (K+1)
    (fun i => Erdos672HeightPartial.squarefreeCore (n+i*p^e))
  have hdistinct := Erdos672Audit.distinct_core_count_le_incidence b hn hcop hprod
  have hupper := odd_prime_power_collisionPairs_card_le_four hK hn hp hp2 he hlarge hcop
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
/-- Kernel-checked numerical incidence deficit for lengths 27 through 200. -/
private theorem incidence_five_deficit_27_to_200 :
    ∀ k ∈ Finset.range 201, 27 ≤ k →
      Erdos672HeightPartial.primeIncidenceBudget (if k < 50 then 5 else 7) k + 5 ≤ k := by
  decide

/-- For every length from 27 through 200, all odd prime-power steps exceeding
the index span are excluded, uniformly in the initial term. -/
theorem length_27_to_200_no_square_large_odd_prime_power {n p e k q : ℕ}
    (hk : 27 ≤ k) (hk200 : k ≤ 200) (hn : 0 < n) (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 0 < e) (hlarge : k-1 < p^e)
    (hcop : n.gcd (p^e) = 1) :
    (∏ i ∈ Finset.range k, (n+i*p^e)) ≠ q^2 := by
  have hs : k-1+1 = k := by omega
  have hbudget := incidence_five_deficit_27_to_200 k (Finset.mem_range.mpr (by omega)) hk
  have hbudget' : Erdos672HeightPartial.primeIncidenceBudget (if k<50 then 5 else 7)
      (k-1+1)+5 ≤ k-1+1 := by simpa only [hs] using hbudget
  have H := no_square_odd_prime_power_of_incidence (q := q) (if k<50 then 5 else 7)
    (by omega : 4 ≤ k-1) hn hp hp2 he hlarge hcop hbudget'
  simpa only [hs] using H

/-- The same 27--200 theorem for every even exponent. -/
theorem length_27_to_200_no_even_power_large_odd_prime_power {n p e k q l : ℕ}
    (hk : 27 ≤ k) (hk200 : k ≤ 200) (hn : 0 < n) (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 0 < e) (hlarge : k-1 < p^e)
    (hcop : n.gcd (p^e) = 1) (hl : 2 ∣ l) :
    (∏ i ∈ Finset.range k, (n+i*p^e)) ≠ q^l := by
  obtain ⟨r,rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    (length_27_to_200_no_square_large_odd_prime_power (q := q^r)
      hk hk200 hn hp hp2 he hlarge hcop)

/-- Unconditional-in-n exclusion at length 110 for every odd prime-power
step greater than 109. The square-product hypothesis supplies 16 collisions;
the root-sum and profile rigidity leave at most four. -/
theorem length_110_no_square_for_large_odd_prime_power
    {n p e q : ℕ} (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hlarge : 109 < p^e) (hcop : n.gcd (p^e) = 1) :
    (∏ i ∈ Finset.range 110, (n+i*p^e)) ≠ q^2 := by
  classical
  let d := p^e
  let f := fun i => Erdos672HeightPartial.squarefreeCore (n+i*d)
  let P := collisionPairs 110 f
  have hsum : ∀ i j, i < j → j < 110 → f i = f j →
      d ∣ Erdos672HeightPartial.squarePart (n+i*d) +
        Erdos672HeightPartial.squarePart (n+j*d) := by
    intro i j hij hj heq
    exact actual_odd_prime_power_root_sum hp hp2 he hlarge hcop hij (by omega) heq
  have hparam : ∀ t : ℕ × ℕ, ∃ s B : ℕ, t ∈ P →
      0 < s ∧
      4*n+2*(t.1+t.2)*d = B+f t.1*s^2*d^2 ∧
      B ≤ 2*109*(t.2-t.1) := by
    intro t
    by_cases ht : t ∈ P
    · have ht' := Finset.mem_filter.mp ht
      have htbound := Finset.mem_product.mp ht'.1
      have hj := Finset.mem_range.mp htbound.2
      obtain ⟨s,B,hs,hid,hB⟩ := odd_prime_power_collision_profile hn hp hp2 he
        hlarge hcop ht'.2.1 (by omega) ht'.2.2
      exact ⟨s,B,fun _ => ⟨hs,hid,hB⟩⟩
    · exact ⟨1,0,by simp [ht]⟩
  choose sf Bf husing using hparam
  apply no_square_of_root_sum_profiles_110 (D := d) (N := 4*n) (c := 2)
    hn hcop hlarge (by decide) (dvd_refl d) hsum sf Bf
  · intro t ht
    exact (husing t ht).1
  · intro t ht
    exact (husing t ht).2.1
  · intro t ht
    exact (husing t ht).2.2

/-- Every even exponent is excluded in this same unbounded-step family. -/
theorem length_110_no_even_power_for_large_odd_prime_power
    {n p e q l : ℕ} (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hlarge : 109 < p^e) (hcop : n.gcd (p^e) = 1)
    (hl : 2 ∣ l) : (∏ i ∈ Finset.range 110, (n+i*p^e)) ≠ q^l := by
  obtain ⟨r,rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    (length_110_no_square_for_large_odd_prime_power (q := q^r)
      hn hp hp2 he hlarge hcop)

#print axioms length_27_to_200_no_even_power_large_odd_prime_power
#print axioms length_27_to_200_no_square_large_odd_prime_power
#print axioms no_square_odd_prime_power_of_incidence
#print axioms odd_prime_power_collisionPairs_card_le_four
#print axioms card_collisionPairs_le_four_of_root_sum_profiles
#print axioms length_110_no_square_for_large_odd_prime_power
#print axioms length_110_no_even_power_for_large_odd_prime_power
#print axioms odd_prime_power_collision_profile
#print axioms actual_odd_prime_power_root_sum
#print axioms odd_prime_power_forces_root_sum
#print axioms repeated_core_divided_gap
#print axioms squarePart_coprime_of_step
#print axioms no_square_of_root_sum_profiles_110
#print axioms no_three_of_root_sums
#print axioms collision_core_injective_of_no_three
#print axioms three_unit_roots_force_dvd_two
#print axioms no_square_of_normalized_profiles_110
#print axioms card_le_four_of_spread
#print axioms signature_coefficient_spacing
#print axioms card_le_image_card_add_collisionPairs
#print axioms collisionPairs_at_least_16_of_square_product
#print axioms actual_collision_scaled_split
#print axioms split_parameter_rigidity
#print axioms same_split_rigidity
end Erdos672CollisionSplits
