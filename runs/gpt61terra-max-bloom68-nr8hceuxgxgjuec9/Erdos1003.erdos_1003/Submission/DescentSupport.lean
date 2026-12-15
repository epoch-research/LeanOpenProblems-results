import Submission.Partial

/-!
# Prime-support reconstruction for adjacent equal totients

For disjoint squarefree supports, `adjacent_support_iff` gives the exact
cross-smoothness and unit-determinant criterion for a consecutive
equal-totient pair. `collision_iff_exists_support_determinant` additionally
identifies the index itself from its supports. The module also records support
reconstruction, uniqueness, and several radical obstructions. These partial
results do not resolve the unrestricted Erdős Problem 1003.
-/

namespace Erdos1003.Descent
open scoped Nat
open Finset Nat

/-- If the cofactors are coprime, an equality of two scaled values fixes both
    cofactors as the opposite coefficients divided by their gcd. -/
theorem coprime_cofactor_reconstruction {a b u v : ℕ}
    (_ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (h : a * u = b * v) :
    u = b / Nat.gcd a b ∧ v = a / Nat.gcd a b := by
  have hu_dvd_b : u ∣ b := hc.dvd_of_dvd_mul_right (by
    rw [← h]
    exact dvd_mul_left u a)
  have hv_dvd_a : v ∣ a := hc.symm.dvd_of_dvd_mul_right (by
    rw [h]
    exact dvd_mul_left v b)
  obtain ⟨k, hk⟩ := hu_dvd_b
  obtain ⟨l, hl⟩ := hv_dvd_a
  have hlk : l = k := by
    apply Nat.mul_right_cancel (Nat.mul_pos hu hv)
    calc
      l * (u * v) = (v * l) * u := by ring
      _ = a * u := by rw [← hl]
      _ = b * v := h
      _ = (u * k) * v := by rw [hk]
      _ = k * (u * v) := by ring
  subst l
  have hkpos : 0 < k := by rw [hk] at hb; exact Nat.pos_of_mul_pos_left hb
  have hgcd : Nat.gcd a b = k := by
    rw [hl, hk, Nat.gcd_mul_right, hc.symm.gcd_eq_one, one_mul]
  constructor
  · rw [hgcd, hk, Nat.mul_div_cancel _ hkpos]
  · rw [hgcd, hl, Nat.mul_div_cancel _ hkpos]

/-- Equal totients of coprime positive inputs uniquely determine their
    radical cofactors from the two products of shifted support primes. -/
theorem equal_totient_support_cofactors {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y) :
    let A := ∏ p ∈ x.primeFactors, p
    let B := ∏ p ∈ y.primeFactors, p
    let a := ∏ p ∈ x.primeFactors, (p - 1)
    let b := ∏ p ∈ y.primeFactors, (p - 1)
    x / A = b / Nat.gcd a b ∧ y / B = a / Nat.gcd a b := by
  dsimp only
  let A := ∏ p ∈ x.primeFactors, p
  let B := ∏ p ∈ y.primeFactors, p
  let a := ∏ p ∈ x.primeFactors, (p - 1)
  let b := ∏ p ∈ y.primeFactors, (p - 1)
  have hApos : 0 < A := by
    dsimp [A]
    apply Finset.prod_pos
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.pos
  have hBpos : 0 < B := by
    dsimp [B]
    apply Finset.prod_pos
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.pos
  have hA : A ∣ x := Nat.prod_primeFactors_dvd x
  have hB : B ∣ y := Nat.prod_primeFactors_dvd y
  have hapos : 0 < a := by
    dsimp [a]
    apply Finset.prod_pos
    intro p hp
    have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  have hbpos : 0 < b := by
    dsimp [b]
    apply Finset.prod_pos
    intro p hp
    have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  have hux : 0 < x / A := Nat.div_pos (Nat.le_of_dvd hx hA) hApos
  have hvy : 0 < y / B := Nat.div_pos (Nat.le_of_dvd hy hB) hBpos
  have hcuv : (x / A).Coprime (y / B) := hc.of_dvd (Nat.div_dvd_of_dvd hA) (Nat.div_dvd_of_dvd hB)
  have htotx : Nat.totient x = (x / A) * a := Nat.totient_eq_div_primeFactors_mul x
  have htoty : Nat.totient y = (y / B) * b := Nat.totient_eq_div_primeFactors_mul y
  have heq : a * (x / A) = b * (y / B) := by
    rw [mul_comm a, mul_comm b, ← htotx, ← htoty, hphi]
  exact coprime_cofactor_reconstruction hapos hbpos hux hvy hcuv heq

/-- Product of the distinct prime factors; equals 1 when n=0. -/
def supportRadical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Euler product numerator associated with the prime support. -/
def supportPhi (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p-1)

lemma supportRadical_pos (n : ℕ) : 0 < supportRadical n := by
  dsimp [supportRadical]
  apply Finset.prod_pos
  intro p hp
  exact (Nat.mem_primeFactors.mp hp).1.pos

lemma supportPhi_pos (n : ℕ) : 0 < supportPhi n := by
  dsimp [supportPhi]
  apply Finset.prod_pos
  intro p hp
  have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
  omega

lemma totient_supportRadical (n : ℕ) :
    Nat.totient (supportRadical n) = supportPhi n := by
  have hpf : (supportRadical n).primeFactors = n.primeFactors :=
    Nat.primeFactors_prod_primeFactors n
  rw [Nat.totient_eq_div_primeFactors_mul, hpf]
  change (supportRadical n / supportRadical n) * supportPhi n = supportPhi n
  simp [Nat.div_self (supportRadical_pos n)]

/-- For any positive coprime equal-totient pair, the two support radicals and
    their totients determine both inputs. -/
theorem equal_totient_support_identity {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y) :
    let A := supportRadical x
    let B := supportRadical y
    let a := Nat.totient A
    let b := Nat.totient B
    let g := Nat.gcd a b
    g * x = A * b ∧ g * y = B * a := by
  dsimp only
  let A := supportRadical x
  let B := supportRadical y
  let a := supportPhi x
  let b := supportPhi y
  let g := Nat.gcd a b
  have hA : A ∣ x := Nat.prod_primeFactors_dvd x
  have hB : B ∣ y := Nat.prod_primeFactors_dvd y
  have hrec := equal_totient_support_cofactors hx hy hc hphi
  change x / A = b / g ∧ y / B = a / g at hrec
  have hxrec : x = A * (b / g) := by rw [← hrec.1, Nat.mul_div_cancel' hA]
  have hyrec : y = B * (a / g) := by rw [← hrec.2, Nat.mul_div_cancel' hB]
  have hga : (a / g) * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hgb : (b / g) * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  rw [totient_supportRadical, totient_supportRadical]
  change g * x = A * b ∧ g * y = B * a
  constructor
  · calc
      g*x = g*(A*(b/g)) := by rw [hxrec]
      _ = A*((b/g)*g) := by ring
      _ = A*b := by rw [hgb]
  · calc
      g*y = g*(B*(a/g)) := by rw [hyrec]
      _ = B*((a/g)*g) := by ring
      _ = B*a := by rw [hga]

/-- In a collision, the difference of the cross-products is exactly the
    gcd of the radical totients, with the orientation n+1 > n. -/
theorem collision_radical_determinant {n : ℕ}
    (hn : 0 < n) (hphi : Nat.totient n = Nat.totient (n+1)) :
    let A := supportRadical n
    let B := supportRadical (n+1)
    let a := Nat.totient A
    let b := Nat.totient B
    B*a = A*b + Nat.gcd a b := by
  have hc : n.Coprime (n+1) := by simp
  have h := equal_totient_support_identity hn (by omega : 0 < n+1) hc hphi
  dsimp only at h ⊢
  nlinarith [h.1, h.2]

/-- The common totient of a coprime equal-totient pair is the least common
    multiple of the totients of the two support radicals. -/
theorem equal_totient_common_lcm {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y) :
    Nat.totient x = Nat.lcm (Nat.totient (supportRadical x))
                                (Nat.totient (supportRadical y)) := by
  let a := supportPhi x
  let b := supportPhi y
  let g := Nat.gcd a b
  have hrec := equal_totient_support_cofactors hx hy hc hphi
  have hrec' : x / supportRadical x = b / g := hrec.1
  have hφ : Nat.totient x = (x / supportRadical x) * a :=
    Nat.totient_eq_div_primeFactors_mul x
  rw [totient_supportRadical, totient_supportRadical, hφ, hrec']
  change (b / g) * a = Nat.lcm a b
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b)]
  ring


/-- Multiplying only by primes already present multiplies the totient by
    precisely the same cofactor. -/
theorem totient_mul_support_smooth {A u : ℕ}
    (hA : 0 < A) (hu : 0 < u) (hsub : u.primeFactors ⊆ A.primeFactors) :
    Nat.totient (A*u) = u * Nat.totient A := by
  have hpf : (A*u).primeFactors = A.primeFactors := by
    rw [Nat.primeFactors_mul (ne_of_gt hA) (ne_of_gt hu)]
    exact Finset.union_eq_left.mpr hsub
  have h1 := Nat.totient_mul_prod_primeFactors (A*u)
  rw [hpf] at h1
  have h2 := Nat.totient_mul_prod_primeFactors A
  have hr : 0 < ∏ p ∈ A.primeFactors, p := supportRadical_pos A
  apply Nat.mul_right_cancel hr
  calc
    Nat.totient (A*u) * (∏ p ∈ A.primeFactors, p) =
        (A*u) * (∏ p ∈ A.primeFactors, (p-1)) := h1
    _ = u * (A * (∏ p ∈ A.primeFactors, (p-1))) := by ring
    _ = u * (Nat.totient A * (∏ p ∈ A.primeFactors, p)) := by rw [h2]
    _ = (u * Nat.totient A) * (∏ p ∈ A.primeFactors, p) := by ring

/-- Complete support-level construction: when the two reduced radical
    totients are cross-smooth, the prescribed pair is coprime and balanced. -/
theorem cross_smooth_support_construct {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hc : A.Coprime B)
    (hleft : (Nat.totient B / Nat.gcd (Nat.totient A) (Nat.totient B)).primeFactors ⊆ A.primeFactors)
    (hright : (Nat.totient A / Nat.gcd (Nat.totient A) (Nat.totient B)).primeFactors ⊆ B.primeFactors) :
    let a := Nat.totient A
    let b := Nat.totient B
    let g := Nat.gcd a b
    let x := A*(b/g)
    let y := B*(a/g)
    x.Coprime y ∧ Nat.totient x = Nat.totient y := by
  dsimp only
  let a := Nat.totient A
  let b := Nat.totient B
  let g := Nat.gcd a b
  let α := a/g
  let β := b/g
  have ha : 0 < a := Nat.totient_pos.mpr hA
  have hb : 0 < b := Nat.totient_pos.mpr hB
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hα : 0 < α := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hβ : 0 < β := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hL : β.primeFactors ⊆ A.primeFactors := hleft
  have hR : α.primeFactors ⊆ B.primeFactors := hright
  have hpfX : (A*β).primeFactors = A.primeFactors := by
    rw [Nat.primeFactors_mul (ne_of_gt hA) (ne_of_gt hβ), Finset.union_eq_left.mpr hL]
  have hpfY : (B*α).primeFactors = B.primeFactors := by
    rw [Nat.primeFactors_mul (ne_of_gt hB) (ne_of_gt hα), Finset.union_eq_left.mpr hR]
  have hcop : (A*β).Coprime (B*α) := by
    apply (Nat.disjoint_primeFactors (ne_of_gt (Nat.mul_pos hA hβ))
                                     (ne_of_gt (Nat.mul_pos hB hα))).mp
    rw [hpfX, hpfY]
    exact hc.disjoint_primeFactors
  have hphiX : Nat.totient (A*β) = β*a := totient_mul_support_smooth hA hβ hL
  have hphiY : Nat.totient (B*α) = α*b := totient_mul_support_smooth hB hα hR
  have hga : α*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hgb : β*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  refine ⟨hcop, ?_⟩
  rw [hphiX, hphiY, ← hga, ← hgb]
  ring

/-- Equal-totient coprime pairs are uniquely determined by their two prime
    supports, even without the adjacency assumption. -/
theorem equal_totient_pair_support_unique {x y x' y' : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hc : x.Coprime y) (hc' : x'.Coprime y')
    (hphi : Nat.totient x = Nat.totient y)
    (hphi' : Nat.totient x' = Nat.totient y')
    (hsx : x.primeFactors = x'.primeFactors)
    (hsy : y.primeFactors = y'.primeFactors) : x = x' ∧ y = y' := by
  have hRx : supportRadical x = supportRadical x' := by simp [supportRadical, hsx]
  have hRy : supportRadical y = supportRadical y' := by simp [supportRadical, hsy]
  have h := equal_totient_support_identity hx hy hc hphi
  have h' := equal_totient_support_identity hx' hy' hc' hphi'
  dsimp only at h h'
  rw [← hRx, ← hRy] at h'
  let g := Nat.gcd (Nat.totient (supportRadical x)) (Nat.totient (supportRadical y))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.totient_pos.mpr (supportRadical_pos x))
  constructor
  · apply Nat.mul_left_cancel hg
    exact h.1.trans h'.1.symm
  · apply Nat.mul_left_cancel hg
    exact h.2.trans h'.2.symm


/-- A pair of disjoint squarefree radicals occurs for a coprime equal-totient
    pair iff the reduced radical totients are supported on the opposite cofactors. -/
theorem squarefree_support_iff {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hc : A.Coprime B)
    (hsqA : Squarefree A) (hsqB : Squarefree B) :
    (∃ x y, 0 < x ∧ 0 < y ∧ x.Coprime y ∧
      Nat.totient x = Nat.totient y ∧ supportRadical x = A ∧ supportRadical y = B) ↔
    ((Nat.totient B / Nat.gcd (Nat.totient A) (Nat.totient B)).primeFactors ⊆ A.primeFactors ∧
     (Nat.totient A / Nat.gcd (Nat.totient A) (Nat.totient B)).primeFactors ⊆ B.primeFactors) := by
  constructor
  · rintro ⟨x, y, hx, hy, hcop, hphi, hRx, hRy⟩
    have hrec := equal_totient_support_cofactors hx hy hcop hphi
    change x / supportRadical x = supportPhi y / Nat.gcd (supportPhi x) (supportPhi y) ∧
           y / supportRadical y = supportPhi x / Nat.gcd (supportPhi x) (supportPhi y) at hrec
    rw [← totient_supportRadical x, ← totient_supportRadical y, hRx, hRy] at hrec
    have hsubx := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd x)) (ne_of_gt hx)
    have hsuby := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd y)) (ne_of_gt hy)
    change (x / supportRadical x).primeFactors ⊆ x.primeFactors at hsubx
    change (y / supportRadical y).primeFactors ⊆ y.primeFactors at hsuby
    rw [hRx, hrec.1] at hsubx
    rw [hRy, hrec.2] at hsuby
    have hfx : x.primeFactors = A.primeFactors := by
      rw [← Nat.primeFactors_prod_primeFactors x]
      change (supportRadical x).primeFactors = A.primeFactors
      rw [hRx]
    have hfy : y.primeFactors = B.primeFactors := by
      rw [← Nat.primeFactors_prod_primeFactors y]
      change (supportRadical y).primeFactors = B.primeFactors
      rw [hRy]
    rw [hfx] at hsubx
    rw [hfy] at hsuby
    exact ⟨hsubx, hsuby⟩
  · rintro ⟨hleft, hright⟩
    let a := Nat.totient A
    let b := Nat.totient B
    let g := Nat.gcd a b
    let α := a/g
    let β := b/g
    have ha : 0 < a := Nat.totient_pos.mpr hA
    have hb : 0 < b := Nat.totient_pos.mpr hB
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
    have hα : 0 < α := Nat.div_pos (Nat.gcd_le_left b ha) hg
    have hβ : 0 < β := Nat.div_pos (Nat.gcd_le_right a hb) hg
    have hL : β.primeFactors ⊆ A.primeFactors := hleft
    have hR : α.primeFactors ⊆ B.primeFactors := hright
    have hpfX : (A*β).primeFactors = A.primeFactors := by
      rw [Nat.primeFactors_mul (ne_of_gt hA) (ne_of_gt hβ), Finset.union_eq_left.mpr hL]
    have hpfY : (B*α).primeFactors = B.primeFactors := by
      rw [Nat.primeFactors_mul (ne_of_gt hB) (ne_of_gt hα), Finset.union_eq_left.mpr hR]
    have hconstruction := cross_smooth_support_construct hA hB hc hleft hright
    change (A*β).Coprime (B*α) ∧ Nat.totient (A*β) = Nat.totient (B*α) at hconstruction
    refine ⟨A*β, B*α, Nat.mul_pos hA hβ, Nat.mul_pos hB hα,
      hconstruction.1, hconstruction.2, ?_, ?_⟩
    · rw [supportRadical, hpfX, Nat.prod_primeFactors_of_squarefree hsqA]
    · rw [supportRadical, hpfY, Nat.prod_primeFactors_of_squarefree hsqB]


/-- Explicit inputs for a coprime equal-totient pair. -/
theorem equal_totient_support_values {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y) :
    let A := supportRadical x
    let B := supportRadical y
    let a := Nat.totient A
    let b := Nat.totient B
    let g := Nat.gcd a b
    x = A*(b/g) ∧ y = B*(a/g) := by
  have hrec := equal_totient_support_cofactors hx hy hc hphi
  change x / supportRadical x = supportPhi y / Nat.gcd (supportPhi x) (supportPhi y) ∧
         y / supportRadical y = supportPhi x / Nat.gcd (supportPhi x) (supportPhi y) at hrec
  rw [← totient_supportRadical x, ← totient_supportRadical y] at hrec
  dsimp only
  constructor
  · rw [← hrec.1]
    exact (Nat.mul_div_cancel' (show supportRadical x ∣ x from Nat.prod_primeFactors_dvd x)).symm
  · rw [← hrec.2]
    exact (Nat.mul_div_cancel' (show supportRadical y ∣ y from Nat.prod_primeFactors_dvd y)).symm

/-- Exact necessary and sufficient support-level criterion for adjacency.
    Both cross-smoothness and the unit determinant are indispensable. -/
theorem adjacent_support_iff {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hc : A.Coprime B)
    (hsqA : Squarefree A) (hsqB : Squarefree B) :
    (∃ n, 0 < n ∧ Nat.totient n = Nat.totient (n+1) ∧
      supportRadical n = A ∧ supportRadical (n+1) = B) ↔
    (let a := Nat.totient A
     let b := Nat.totient B
     let g := Nat.gcd a b
     (b/g).primeFactors ⊆ A.primeFactors ∧
     (a/g).primeFactors ⊆ B.primeFactors ∧
     B*(a/g) = A*(b/g)+1) := by
  dsimp only
  constructor
  · rintro ⟨n, hn, hphi, hRx, hRy⟩
    have hcop : n.Coprime (n+1) := by simp
    have hsub := (squarefree_support_iff hA hB hc hsqA hsqB).mp
      ⟨n, n+1, hn, by omega, hcop, hphi, hRx, hRy⟩
    have hval := equal_totient_support_values hn (by omega : 0 < n+1) hcop hphi
    dsimp only at hval
    rw [hRx, hRy] at hval
    refine ⟨hsub.1, hsub.2, ?_⟩
    rw [← hval.1, ← hval.2]
  · rintro ⟨hleft, hright, hdelta⟩
    obtain ⟨x, y, hx, hy, hcop, hphi, hRx, hRy⟩ :=
      (squarefree_support_iff hA hB hc hsqA hsqB).mpr ⟨hleft, hright⟩
    have hval := equal_totient_support_values hx hy hcop hphi
    dsimp only at hval
    rw [hRx, hRy] at hval
    have hxy : y = x+1 := by rw [hval.1, hval.2]; exact hdelta
    refine ⟨x, hx, ?_, hRx, ?_⟩
    · simpa [← hxy] using hphi
    · simpa [← hxy] using hRy


/-- The product of the distinct support primes is squarefree, including at zero. -/
theorem supportRadical_squarefree (n : ℕ) : Squarefree (supportRadical n) := by
  unfold supportRadical
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq ↦ ?_)
    (fun _ hp ↦ (Nat.mem_primeFactors.mp hp).1.squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
    (Nat.mem_primeFactors.mp hq).1).mpr hpq

/-- The unit determinant for the reduced totients is equivalent to the
unreduced cross-product determinant being their gcd. -/
theorem reduced_unit_determinant_iff {A B a b : ℕ} (ha : 0 < a) :
    B * (a / Nat.gcd a b) = A * (b / Nat.gcd a b) + 1 ↔
      B * a = A * b + Nat.gcd a b := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : (a/g)*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hgb : (b/g)*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  change B*(a/g) = A*(b/g)+1 ↔ B*a = A*b+g
  constructor
  · intro h
    calc
      B*a = B*((a/g)*g) := by rw [hga]
      _ = (B*(a/g))*g := by ring
      _ = (A*(b/g)+1)*g := by rw [h]
      _ = A*b+g := by rw [add_mul, one_mul, mul_assoc, hgb]
  · intro h
    apply Nat.mul_right_cancel hg
    calc
      (B*(a/g))*g = B*a := by rw [mul_assoc, hga]
      _ = A*b+g := h
      _ = (A*(b/g)+1)*g := by rw [add_mul, one_mul, mul_assoc, hgb]

/-- The support-existence criterion with the determinant written before
cancellation by the common gcd. -/
theorem adjacent_support_iff_cross_determinant {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hc : A.Coprime B)
    (hsqA : Squarefree A) (hsqB : Squarefree B) :
    (∃ n, 0 < n ∧ Nat.totient n = Nat.totient (n+1) ∧
      supportRadical n = A ∧ supportRadical (n+1) = B) ↔
    (let a := Nat.totient A
     let b := Nat.totient B
     let g := Nat.gcd a b
     (b/g).primeFactors ⊆ A.primeFactors ∧
     (a/g).primeFactors ⊆ B.primeFactors ∧
     B*a = A*b+g) := by
  rw [adjacent_support_iff hA hB hc hsqA hsqB]
  dsimp only
  rw [reduced_unit_determinant_iff (Nat.totient_pos.mpr hA)]

/-- Exact criterion for a particular index and its prescribed squarefree
supports; the final equation fixes the index, rather than merely asserting
that some collision has these supports. -/
theorem collision_with_support_iff {n A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hc : A.Coprime B)
    (hsqA : Squarefree A) (hsqB : Squarefree B) :
    (Nat.totient n = Nat.totient (n+1) ∧
      supportRadical n = A ∧ supportRadical (n+1) = B) ↔
    (let a := Nat.totient A
     let b := Nat.totient B
     let g := Nat.gcd a b
     (b/g).primeFactors ⊆ A.primeFactors ∧
     (a/g).primeFactors ⊆ B.primeFactors ∧
     B*a = A*b+g ∧ n = A*(b/g)) := by
  dsimp only
  constructor
  · rintro ⟨hphi, hRA, hRB⟩
    have hn : 0 < n := Nat.totient_pos.mp (by
      rw [hphi]
      exact Nat.totient_pos.mpr (by omega))
    have hcriterion := (adjacent_support_iff_cross_determinant hA hB hc hsqA hsqB).mp
      ⟨n, hn, hphi, hRA, hRB⟩
    dsimp only at hcriterion
    have hvalues := equal_totient_support_values hn (by omega : 0 < n+1)
      (show n.Coprime (n+1) by simp) hphi
    dsimp only at hvalues
    rw [hRA, hRB] at hvalues
    exact ⟨hcriterion.1, hcriterion.2.1, hcriterion.2.2, hvalues.1⟩
  · rintro ⟨hleft, hright, hdet, hindex⟩
    obtain ⟨m, hm, hphi, hRm, hRm1⟩ :=
      (adjacent_support_iff_cross_determinant hA hB hc hsqA hsqB).mpr
        ⟨hleft, hright, hdet⟩
    have hvalues := equal_totient_support_values hm (by omega : 0 < m+1)
      (show m.Coprime (m+1) by simp) hphi
    dsimp only at hvalues
    rw [hRm, hRm1] at hvalues
    have hmn : m = n := hvalues.1.trans hindex.symm
    subst m
    exact ⟨hphi, hRm, hRm1⟩

/-- An index itself is a collision precisely when its two actual radicals
satisfy cross-smoothness and the unit determinant, and the index equals the
reconstructed left member. The reconstruction condition is explicit. -/
theorem collision_iff_support_conditions (n : ℕ) :
    Nat.totient n = Nat.totient (n+1) ↔
    (let A := supportRadical n
     let B := supportRadical (n+1)
     let a := Nat.totient A
     let b := Nat.totient B
     let g := Nat.gcd a b
     (b/g).primeFactors ⊆ A.primeFactors ∧
     (a/g).primeFactors ⊆ B.primeFactors ∧
     B*(a/g) = A*(b/g)+1 ∧
     n = A*(b/g)) := by
  dsimp only
  let A := supportRadical n
  let B := supportRadical (n+1)
  let a := Nat.totient A
  let b := Nat.totient B
  let g := Nat.gcd a b
  change Nat.totient n = Nat.totient (n+1) ↔
    (b/g).primeFactors ⊆ A.primeFactors ∧
    (a/g).primeFactors ⊆ B.primeFactors ∧
    B*(a/g) = A*(b/g)+1 ∧ n = A*(b/g)
  have hA : 0 < A := supportRadical_pos n
  have hB : 0 < B := supportRadical_pos (n+1)
  have hc : A.Coprime B := (show n.Coprime (n+1) by simp).of_dvd
    (show A ∣ n from Nat.prod_primeFactors_dvd n)
    (show B ∣ n+1 from Nat.prod_primeFactors_dvd (n+1))
  constructor
  · intro hphi
    have hn : 0 < n := Nat.totient_pos.mp (by
      rw [hphi]
      exact Nat.totient_pos.mpr (by omega))
    have hcriterion := (adjacent_support_iff hA hB hc
      (supportRadical_squarefree n) (supportRadical_squarefree (n+1))).mp
        ⟨n, hn, hphi, rfl, rfl⟩
    change (b/g).primeFactors ⊆ A.primeFactors ∧
      (a/g).primeFactors ⊆ B.primeFactors ∧ B*(a/g) = A*(b/g)+1 at hcriterion
    have hvalues := equal_totient_support_values hn (by omega : 0 < n+1)
      (show n.Coprime (n+1) by simp) hphi
    change n = A*(b/g) ∧ n+1 = B*(a/g) at hvalues
    exact ⟨hcriterion.1, hcriterion.2.1, hcriterion.2.2, hvalues.1⟩
  · rintro ⟨hleft, hright, hdet, hindex⟩
    have hphi := (cross_smooth_support_construct hA hB hc hleft hright).2
    change Nat.totient (A*(b/g)) = Nat.totient (B*(a/g)) at hphi
    rw [hdet] at hphi
    rw [hindex]
    exact hphi

/-- Exact parameterization of the collision indices by disjoint squarefree
supports: the reduced totients must be cross-smooth, the cross-products must
have determinant `g`, and the index is the reconstructed left member. -/
theorem collision_iff_exists_support_determinant (n : ℕ) :
    Nat.totient n = Nat.totient (n+1) ↔
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A.Coprime B ∧ Squarefree A ∧ Squarefree B ∧
      (let a := Nat.totient A
       let b := Nat.totient B
       let g := Nat.gcd a b
       (b/g).primeFactors ⊆ A.primeFactors ∧
       (a/g).primeFactors ⊆ B.primeFactors ∧
       B*a = A*b+g ∧ n = A*(b/g)) := by
  constructor
  · intro hphi
    let A := supportRadical n
    let B := supportRadical (n+1)
    have hc : A.Coprime B := (show n.Coprime (n+1) by simp).of_dvd
      (show A ∣ n from Nat.prod_primeFactors_dvd n)
      (show B ∣ n+1 from Nat.prod_primeFactors_dvd (n+1))
    refine ⟨A, B, supportRadical_pos n, supportRadical_pos (n+1), hc,
      supportRadical_squarefree n, supportRadical_squarefree (n+1), ?_⟩
    have h := (collision_iff_support_conditions n).mp hphi
    dsimp only at h ⊢
    refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
    exact (reduced_unit_determinant_iff (Nat.totient_pos.mpr (supportRadical_pos n))).mp h.2.2.1
  · rintro ⟨A, B, hA, hB, hc, _hsqA, _hsqB, hleft, hright, hdet, hindex⟩
    have hphi := (cross_smooth_support_construct hA hB hc hleft hright).2
    have hdelta := (reduced_unit_determinant_iff (Nat.totient_pos.mpr hA)).mpr hdet
    rw [hdelta] at hphi
    rw [hindex]
    exact hphi

/-- The arithmetic core of the largest-prime obstruction. The two displayed
    alternatives correspond to the two orientations of a unit determinant. -/
theorem unit_determinant_prime_bound {p A B a b g : ℕ}
    (_hp : 0 < p) (_hA : 1 < A) (_hB : 1 < B)
    (ha : 0 < a) (haA : a < A) (hbB : b < B) (hgb : g ≤ b)
    (hdet : p*(B*a) = p*(A*b) + B*a + g ∨
            p*(B*a) + g = p*(A*b) + B*a) :
    p < A*B := by
  let u := B*a
  let v := A*b
  have hBu : B ≤ u := by dsimp [u]; nlinarith
  have hgu : g < u := by omega
  have hvu : v < u := by
    by_contra! hbad
    have hm : p*u ≤ p*v := Nat.mul_le_mul_left p hbad
    change p*u = p*v+u+g ∨ p*u+g = p*v+u at hdet
    rcases hdet with hd | hd <;> omega
  have hp1 : p ≤ p*(u-v) := by
    have hdiff : 1 ≤ u-v := by omega
    simpa using Nat.mul_le_mul_left p hdiff
  have hp2 : p*(u-v) ≤ u+g := by
    rw [Nat.mul_sub_left_distrib]
    change p*u = p*v+u+g ∨ p*u+g = p*v+u at hdet
    rcases hdet with hd | hd <;> omega
  have hle : B*(a+1) ≤ B*A := Nat.mul_le_mul_left B (by omega)
  have hu_bound : u+g < A*B := by dsimp [u]; nlinarith
  omega


/-- If the prime-containing radical has a second factor, a unit totient
    collision forces that prime below the product of the other radicals. -/
theorem adjacent_prime_radical_bound {x y p A : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hcop : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y)
    (hadj : y = x+1 ∨ x = y+1)
    (hp : Nat.Prime p) (hA : 1 < A) (hpA : p.Coprime A)
    (hR : supportRadical x = p*A) (hB : 1 < supportRadical y) :
    p < A*supportRadical y := by
  let B := supportRadical y
  let a := Nat.totient A
  let b := Nat.totient B
  let g := Nat.gcd (Nat.totient (supportRadical x)) b
  have ha : 0 < a := Nat.totient_pos.mpr (by omega)
  have haA : a < A := Nat.totient_lt A hA
  have hb : 0 < b := Nat.totient_pos.mpr (by omega)
  have hbB : b < B := Nat.totient_lt B hB
  have hgb : g ≤ b := Nat.gcd_le_right _ hb
  have hphiR : Nat.totient (supportRadical x) = (p-1)*a := by
    rw [hR, Nat.totient_mul hpA, Nat.totient_prime hp]
  have h := equal_totient_support_identity hx hy hcop hphi
  dsimp only at h
  change g*x = supportRadical x*b ∧ g*y = B*Nat.totient (supportRadical x) at h
  rw [hR] at h
  rw [Nat.totient_mul hpA, Nat.totient_prime hp] at h
  have hshift : p*(B*a) = B*((p-1)*a)+B*a := by
    calc
      p*(B*a) = ((p-1)+1)*(B*a) := by rw [Nat.sub_add_cancel hp.one_le]
      _ = B*((p-1)*a)+B*a := by ring
  have hdet : p*(B*a) = p*(A*b)+B*a+g ∨
              p*(B*a)+g = p*(A*b)+B*a := by
    rcases hadj with hyx | hxy
    · left
      rw [hyx] at h
      nlinarith [h.1, h.2, hshift]
    · right
      rw [hxy] at h
      nlinarith [h.1, h.2, hshift]
  exact unit_determinant_prime_bound hp.pos hA hB ha haA hbB hgb hdet


/-- A prime strictly larger than every prime divisor of m cannot divide φ(m). -/
theorem large_prime_not_dvd_totient {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m)
    (hmax : ∀ q ∈ m.primeFactors, q < p) : ¬ p ∣ Nat.totient m := by
  intro hd
  rw [Nat.totient_eq_div_primeFactors_mul] at hd
  rcases hp.dvd_mul.mp hd with hdquot | hdprod
  · have hpm : p ∣ m := hdquot.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd m))
    have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, ne_of_gt hm⟩
    exact (lt_irrefl p) (hmax p hp_mem)
  · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q-1)).mp hdprod
    have hqprime := (Nat.mem_primeFactors.mp hq).1
    have hqpos : 0 < q-1 := by have := hqprime.two_le; omega
    have hp_le : p ≤ q-1 := Nat.le_of_dvd hqpos hpq
    have hq_lt : q < p := hmax q hq
    omega

/-- A prime whose square divides m also divides φ(m). -/
theorem prime_square_dvd_totient {p m : ℕ}
    (hp : Nat.Prime p) (hpm : p^2 ∣ m) : p ∣ Nat.totient m := by
  have hphi : Nat.totient (p^2) ∣ Nat.totient m := Nat.totient_dvd_of_dvd hpm
  have hdiv : p ∣ Nat.totient (p^2) := by
    rw [Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
    norm_num
  exact hdiv.trans hphi

/-- In any equal-totient pair, a prime larger than the opposite support occurs
    with exponent exactly one on its own side. -/
theorem large_prime_square_not_dvd {x y p : ℕ}
    (hy : 0 < y) (hphi : Nat.totient x = Nat.totient y) (hp : Nat.Prime p)
    (hmax : ∀ q ∈ y.primeFactors, q < p) : ¬ p^2 ∣ x := by
  intro hsquare
  have ht : p ∣ Nat.totient x := prime_square_dvd_totient hp hsquare
  rw [hphi] at ht
  exact (large_prime_not_dvd_totient hp hy hmax) ht

/-- A nonprime input containing p only once has another prime factor. -/
theorem other_prime_of_nonsquare {x p : ℕ}
    (_hx : 0 < x) (hp : Nat.Prime p) (hpx : p ∣ x)
    (hnot : ¬p^2 ∣ x) (hcomposite : ¬ Nat.Prime x) :
    ∃ q, Nat.Prime q ∧ q ∣ x ∧ q ≠ p := by
  obtain ⟨k, hk⟩ := hpx
  have hk_ne_one : k ≠ 1 := by
    intro h
    subst k
    simp only [mul_one] at hk
    exact hcomposite (hk ▸ hp)
  have hpk : ¬ p ∣ k := by
    intro hpk
    have hsquare : p*p ∣ x := by
      rw [hk]
      exact Nat.mul_dvd_mul_left p hpk
    apply hnot
    simpa [pow_two] using hsquare
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk_ne_one
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hk]
    exact dvd_mul_of_dvd_right hqk p
  · intro heq
    subst q
    exact hpk hqk


/-- Remove one prime from a radical with at least two prime factors. -/
theorem supportRadical_split {x p : ℕ}
    (hx : 0 < x) (hp : Nat.Prime p) (hpx : p ∣ x)
    (hother : ∃ q, Nat.Prime q ∧ q ∣ x ∧ q ≠ p) :
    ∃ A, 1 < A ∧ p.Coprime A ∧ supportRadical x = p*A := by
  let S := x.primeFactors
  let A := ∏ q ∈ S.erase p, q
  have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, hpx, ne_of_gt hx⟩
  obtain ⟨q, hq, hqx, hqp⟩ := hother
  have hqS : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq, hqx, ne_of_gt hx⟩
  have hqerase : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hqp, hqS⟩
  have hApos : 0 < A := by
    dsimp [A]
    apply Finset.prod_pos
    intro r hr
    exact (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hr).2).1.pos
  have hqA : q ∣ A := Finset.dvd_prod_of_mem (fun q : ℕ => q) hqerase
  have hAle : 1 < A := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hApos hqA)
  have hpA : p.Coprime A := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp hd
    have hrprime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hr).2).1
    have hEq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrprime).mp hpr
    exact (Finset.mem_erase.mp hr).1 hEq.symm
  have hR : supportRadical x = p*A := by
    symm
    exact Finset.mul_prod_erase S (fun q : ℕ => q) hpS
  exact ⟨A, hAle, hpA, hR⟩

/-- For a coprime equal-totient adjacent pair, if p is the largest prime on
    the p-containing side and that side is composite, then p² is smaller
    than the radical of the pair's product. -/
theorem large_prime_square_lt_product_radical {x y p : ℕ}
    (hx : 0 < x) (hy : 1 < y) (hcop : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y)
    (hadj : y = x+1 ∨ x = y+1)
    (hp : Nat.Prime p) (hpx : p ∣ x)
    (hmax : ∀ q ∈ y.primeFactors, q < p)
    (hcomposite : ¬ Nat.Prime x) :
    p*p < supportRadical (x*y) := by
  have hsquare := large_prime_square_not_dvd (by omega : 0 < y) hphi hp hmax
  obtain ⟨q, hq, hqx, hqp⟩ := other_prime_of_nonsquare hx hp hpx hsquare hcomposite
  obtain ⟨A, hA, hpA, hR⟩ := supportRadical_split hx hp hpx ⟨q, hq, hqx, hqp⟩
  have hB : 1 < supportRadical y := by
    obtain ⟨r, hr, hry⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
    have hrmem : r ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hry, by omega⟩
    have hrdvd : r ∣ supportRadical y := Finset.dvd_prod_of_mem (fun r : ℕ => r) hrmem
    exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (supportRadical_pos y) hrdvd)
  have hbound := adjacent_prime_radical_bound hx (by omega : 0 < y) hcop hphi hadj hp hA hpA hR hB
  have hRad : supportRadical (x*y) = supportRadical x * supportRadical y := by
    unfold supportRadical
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  rw [hRad, hR]
  nlinarith [Nat.mul_lt_mul_of_pos_left hbound hp.pos]


/-- Global obstruction: after the first two tiny collisions, the largest
    prime in the product has square strictly below its radical. -/
theorem collision_largest_prime_squared_lt_radical {n p : ℕ}
    (hn : 3 < n) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors)
    (hmax : ∀ q ∈ (n*(n+1)).primeFactors, q ≤ p) :
    p*p < supportRadical (n*(n+1)) := by
  have hp := (Nat.mem_primeFactors.mp hpmem).1
  have hpprod := (Nat.mem_primeFactors.mp hpmem).2.1
  have hcop : n.Coprime (n+1) := by simp
  have hncomp : ¬ Nat.Prime n := by
    intro hprime
    have heq := (Erdos1003.Partial.collision_prime_left_exact n).mp ⟨hprime, hphi⟩
    omega
  have hn1comp : ¬ Nat.Prime (n+1) := by
    intro hprime
    have heq := Erdos1003.Partial.solution_with_prime_successor hphi hprime
    omega
  have hprod0 : n*(n+1) ≠ 0 := by positivity
  rcases hp.dvd_mul.mp hpprod with hpn | hpn1
  · have hpn1_not : ¬p ∣ n+1 := by
      intro hp1
      have hd := Nat.dvd_gcd hpn hp1
      rw [hcop.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    have hmaxR : ∀ q ∈ (n+1).primeFactors, q < p := by
      intro q hq
      have hd : n+1 ∣ n*(n+1) := dvd_mul_left (n+1) n
      have hqprod := Nat.primeFactors_mono hd hprod0 hq
      have hle := hmax q hqprod
      have hne : q ≠ p := by
        intro heq
        subst q
        exact hpn1_not (Nat.mem_primeFactors.mp hq).2.1
      omega
    exact large_prime_square_lt_product_radical (by omega) (by omega) hcop hphi
      (Or.inl rfl) hp hpn hmaxR hncomp
  · have hpn_not : ¬p ∣ n := by
      intro hp0
      have hd := Nat.dvd_gcd hp0 hpn1
      rw [hcop.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    have hmaxL : ∀ q ∈ n.primeFactors, q < p := by
      intro q hq
      have hd : n ∣ n*(n+1) := dvd_mul_right n (n+1)
      have hqprod := Nat.primeFactors_mono hd hprod0 hq
      have hle := hmax q hqprod
      have hne : q ≠ p := by
        intro heq
        subst q
        exact hpn_not (Nat.mem_primeFactors.mp hq).2.1
      omega
    have h := large_prime_square_lt_product_radical (by omega : 0 < n+1) (by omega : 1 < n)
      hcop.symm hphi.symm (Or.inr rfl) hp hpn1 hmaxL hn1comp
    simpa [mul_comm] using h


/-- Apart from the 15,16 support shape, a unit determinant puts the singled-out
    prime below three quarters of the product of the remaining radicals. -/
theorem unit_determinant_three_quarters {p A B g : ℕ}
    (hp : Nat.Prime p) (hA : 1 < A) (hB : 1 < B) (hpA : p.Coprime A)
    (hg : 0 < g) (hgb : g ≤ Nat.totient B)
    (hdet : p*(B*Nat.totient A) = p*(A*Nat.totient B) + B*Nat.totient A + g ∨
            p*(B*Nat.totient A) + g = p*(A*Nat.totient B) + B*Nat.totient A) :
    4*p < 3*(A*B) ∨ (p=5 ∧ A=3 ∧ B=2) := by
  let a := Nat.totient A
  let b := Nat.totient B
  let u := B*a
  let v := A*b
  let c := u-v
  have ha : 0 < a := Nat.totient_pos.mpr (by omega)
  have haA : a < A := Nat.totient_lt A hA
  have hbB : b < B := Nat.totient_lt B hB
  have hBu : B ≤ u := by dsimp [u]; nlinarith
  have hgu : g < u := by change g ≤ b at hgb; omega
  have hvu : v < u := by
    by_contra! hbad
    have hm : p*u ≤ p*v := Nat.mul_le_mul_left p hbad
    change p*u = p*v+u+g ∨ p*u+g = p*v+u at hdet
    rcases hdet with hd | hd <;> omega
  have hcpos : 0 < c := by dsimp [c]; omega
  have hcdet : p*c = u+g ∨ p*c+g = u := by
    dsimp [c]
    rw [Nat.mul_sub_left_distrib]
    change p*u = p*v+u+g ∨ p*u+g = p*v+u at hdet
    rcases hdet with hd | hd <;> omega
  have hup : u+g < A*B := by
    have hle : B*(a+1) ≤ B*A := Nat.mul_le_mul_left B (by omega)
    change g ≤ b at hgb
    dsimp [u]
    nlinarith
  by_cases hc1 : c = 1
  · have hAB : A=2 ∨ B=2 := by
      by_contra! hh
      have hA3 : 2 < A := by omega
      have hB3 : 2 < B := by omega
      have heu : Even u := (Nat.totient_even hA3).mul_left B
      have hev : Even v := (Nat.totient_even hB3).mul_left A
      have hu_eq : u = v+1 := by dsimp [c] at hc1; omega
      obtain ⟨r, hr⟩ := heu
      obtain ⟨s, hs⟩ := hev
      omega
    rcases hAB with hA2 | hB2
    · left
      have ha1 : a=1 := by simp [a, hA2]
      have hC : B = 2*b+1 := by dsimp [c, u, v] at hc1; rw [hA2, ha1] at hc1; omega
      have hp_le : p ≤ B+g := by rw [hc1] at hcdet; dsimp [u] at hcdet; rw [ha1] at hcdet; omega
      change g ≤ b at hgb
      rw [hA2]
      nlinarith
    · have hb1 : b=1 := by simp [b, hB2]
      have hg1 : g=1 := by change g ≤ b at hgb; omega
      have hC : 2*a = A+1 := by dsimp [c, u, v] at hc1; rw [hB2, hb1] at hc1; omega
      have hpalt : p=A ∨ p=A+2 := by
        rw [hc1] at hcdet
        dsimp [u] at hcdet
        rw [hB2, hg1] at hcdet
        omega
      have hp_ne : p ≠ A := by
        intro heq
        have hp1 : p=1 := hpA.eq_one_of_dvd (by rw [heq])
        exact hp.ne_one hp1
      have hp_eq : p=A+2 := hpalt.resolve_left hp_ne
      by_cases hAge : 5 ≤ A
      · left
        rw [hB2, hp_eq]
        nlinarith
      · right
        have hA3 : A=3 := by omega
        exact ⟨by omega, hA3, hB2⟩
  · left
    have hc2 : 2 ≤ c := by omega
    have hmul : 2*p ≤ p*c := by nlinarith
    rcases hcdet with hd | hd <;> nlinarith


/-- Three-quarters refinement, expressed directly for adjacent coprime inputs. -/
theorem adjacent_prime_radical_three_quarters {x y p A : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hcop : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y)
    (hadj : y = x+1 ∨ x = y+1)
    (hp : Nat.Prime p) (hA : 1 < A) (hpA : p.Coprime A)
    (hR : supportRadical x = p*A) (hB : 1 < supportRadical y) :
    4*p < 3*(A*supportRadical y) ∨
      (p=5 ∧ A=3 ∧ supportRadical y=2) := by
  let B := supportRadical y
  let a := Nat.totient A
  let b := Nat.totient B
  let g := Nat.gcd (Nat.totient (supportRadical x)) b
  have hb : 0 < b := Nat.totient_pos.mpr (by omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.totient_pos.mpr (supportRadical_pos x))
  have hgb : g ≤ b := Nat.gcd_le_right _ hb
  have h := equal_totient_support_identity hx hy hcop hphi
  dsimp only at h
  change g*x = supportRadical x*b ∧ g*y = B*Nat.totient (supportRadical x) at h
  rw [hR] at h
  rw [Nat.totient_mul hpA, Nat.totient_prime hp] at h
  have hshift : p*(B*a) = B*((p-1)*a)+B*a := by
    calc
      p*(B*a) = ((p-1)+1)*(B*a) := by rw [Nat.sub_add_cancel hp.one_le]
      _ = B*((p-1)*a)+B*a := by ring
  have hdet : p*(B*a) = p*(A*b)+B*a+g ∨
              p*(B*a)+g = p*(A*b)+B*a := by
    rcases hadj with hyx | hxy
    · left
      rw [hyx] at h
      nlinarith [h.1, h.2, hshift]
    · right
      rw [hxy] at h
      nlinarith [h.1, h.2, hshift]
  exact unit_determinant_three_quarters hp hA hB hpA hg hgb hdet

/-- Largest-prime three-quarters bound, with the sole exceptional pair. -/
theorem large_prime_four_squares_bound {x y p : ℕ}
    (hx : 0 < x) (hy : 1 < y) (hcop : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y)
    (hadj : y = x+1 ∨ x = y+1)
    (hp : Nat.Prime p) (hpx : p ∣ x)
    (hmax : ∀ q ∈ y.primeFactors, q < p)
    (hcomposite : ¬ Nat.Prime x) :
    4*(p*p) < 3*supportRadical (x*y) ∨ (x=15 ∧ y=16) := by
  have hsquare := large_prime_square_not_dvd (by omega : 0 < y) hphi hp hmax
  obtain ⟨q, hq, hqx, hqp⟩ := other_prime_of_nonsquare hx hp hpx hsquare hcomposite
  obtain ⟨A, hA, hpA, hR⟩ := supportRadical_split hx hp hpx ⟨q, hq, hqx, hqp⟩
  have hB : 1 < supportRadical y := by
    obtain ⟨r, hr, hry⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
    have hrmem : r ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hry, by omega⟩
    have hrdvd : r ∣ supportRadical y := Finset.dvd_prod_of_mem (fun r : ℕ => r) hrmem
    exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (supportRadical_pos y) hrdvd)
  have hbound := adjacent_prime_radical_three_quarters hx (by omega : 0 < y)
    hcop hphi hadj hp hA hpA hR hB
  have hRad : supportRadical (x*y) = supportRadical x * supportRadical y := by
    unfold supportRadical
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  rcases hbound with hbound | ⟨hp5, hA3, hB2⟩
  · left
    rw [hRad, hR]
    nlinarith [Nat.mul_lt_mul_of_pos_left hbound hp.pos]
  · right
    have hRx15 : supportRadical x = 15 := by rw [hR, hp5, hA3]
    have hv := equal_totient_support_values hx (by omega : 0 < y) hcop hphi
    dsimp only at hv
    rw [hRx15, hB2] at hv
    have hφ15 : Nat.totient 15 = 8 := by decide
    rw [hφ15, Nat.totient_two] at hv
    norm_num at hv
    exact hv


/-- Except at n=15, the largest prime factor P satisfies 4P² < 3rad(n(n+1)). -/
theorem collision_largest_prime_four_squares_lt_three_radical {n p : ℕ}
    (hn : 3 < n) (hnot15 : n ≠ 15) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors)
    (hmax : ∀ q ∈ (n*(n+1)).primeFactors, q ≤ p) :
    4*(p*p) < 3*supportRadical (n*(n+1)) := by
  have hp := (Nat.mem_primeFactors.mp hpmem).1
  have hpprod := (Nat.mem_primeFactors.mp hpmem).2.1
  have hcop : n.Coprime (n+1) := by simp
  have hncomp : ¬ Nat.Prime n := by
    intro hprime
    have heq := (Erdos1003.Partial.collision_prime_left_exact n).mp ⟨hprime, hphi⟩
    omega
  have hn1comp : ¬ Nat.Prime (n+1) := by
    intro hprime
    have heq := Erdos1003.Partial.solution_with_prime_successor hphi hprime
    omega
  have hprod0 : n*(n+1) ≠ 0 := by positivity
  rcases hp.dvd_mul.mp hpprod with hpn | hpn1
  · have hpn1_not : ¬p ∣ n+1 := by
      intro hp1
      have hd := Nat.dvd_gcd hpn hp1
      rw [hcop.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    have hmaxR : ∀ q ∈ (n+1).primeFactors, q < p := by
      intro q hq
      have hd : n+1 ∣ n*(n+1) := dvd_mul_left (n+1) n
      have hqprod := Nat.primeFactors_mono hd hprod0 hq
      have hle := hmax q hqprod
      have hne : q ≠ p := by
        intro heq
        subst q
        exact hpn1_not (Nat.mem_primeFactors.mp hq).2.1
      omega
    have h := large_prime_four_squares_bound (by omega : 0 < n) (by omega : 1 < n+1)
      hcop hphi (Or.inl rfl) hp hpn hmaxR hncomp
    rcases h with h | h
    · exact h
    · exact False.elim (hnot15 h.1)
  · have hpn_not : ¬p ∣ n := by
      intro hp0
      have hd := Nat.dvd_gcd hp0 hpn1
      rw [hcop.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    have hmaxL : ∀ q ∈ n.primeFactors, q < p := by
      intro q hq
      have hd : n ∣ n*(n+1) := dvd_mul_right n (n+1)
      have hqprod := Nat.primeFactors_mono hd hprod0 hq
      have hle := hmax q hqprod
      have hne : q ≠ p := by
        intro heq
        subst q
        exact hpn_not (Nat.mem_primeFactors.mp hq).2.1
      omega
    have h := large_prime_four_squares_bound (by omega : 0 < n+1) (by omega : 1 < n)
      hcop.symm hphi.symm (Or.inr rfl) hp hpn1 hmaxL hn1comp
    rcases h with h | h
    · simpa [mul_comm] using h
    · omega

/-- The same bound holds for every prime divisor, not just the largest. -/
theorem collision_any_prime_four_squares_lt_three_radical {n p : ℕ}
    (hn : 3 < n) (hnot15 : n ≠ 15) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors) :
    4*(p*p) < 3*supportRadical (n*(n+1)) := by
  let S := (n*(n+1)).primeFactors
  have hs : S.Nonempty := ⟨p, hpmem⟩
  let P := S.max' hs
  have hPmem : P ∈ S := S.max'_mem hs
  have hPmax : ∀ q ∈ S, q ≤ P := by intro q hq; exact S.le_max' q hq
  have hpP : p ≤ P := S.le_max' p hpmem
  have h := collision_largest_prime_four_squares_lt_three_radical hn hnot15 hphi hPmem hPmax
  have hsq : p*p ≤ P*P := Nat.mul_self_le_mul_self hpP
  nlinarith


/-- A Euclid-style prime close to the product of the remaining support primes
    yields an explicit quadratic bound, so bounded distance cannot give an
    infinite family. -/
theorem collision_near_euclid_quadratic_bound {n p c : ℕ}
    (hn : 3 < n) (hnot15 : n ≠ 15) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors)
    (hR : supportRadical (n*(n+1)) = p*(p+c)) :
    n < 12*c*c := by
  have hp := (Nat.mem_primeFactors.mp hpmem).1
  have hstrong := collision_any_prime_four_squares_lt_three_radical hn hnot15 hphi hpmem
  rw [hR] at hstrong
  have hp_lt : p < 3*c := by
    by_contra! hbad
    have hmul : p*(3*c) ≤ p*p := Nat.mul_le_mul_left p hbad
    nlinarith
  have hcpos : 0 < c := by have := hp.pos; omega
  have hlt1 : p*(p+c) < (3*c)*(p+c) :=
    Nat.mul_lt_mul_of_pos_right hp_lt (by have := hp.pos; omega)
  have hlt2 : (3*c)*(p+c) < (3*c)*(4*c) :=
    Nat.mul_lt_mul_of_pos_left (by omega : p+c < 4*c) (by omega : 0 < 3*c)
  have hlt : p*(p+c) < (3*c)*(4*c) := hlt1.trans hlt2
  have hnrad := Erdos1003.Partial.collision_succ_lt_radical (by omega : 1 < n) hphi
  change n+1 < supportRadical (n*(n+1)) at hnrad
  rw [hR] at hnrad
  nlinarith

/-- The extreme Euclid choice p = product(other support primes) - 1
    occurs only at the pair 15,16, once n>3. -/
theorem collision_euclid_minus_one_exact {n p : ℕ}
    (hn : 3 < n) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors)
    (hR : supportRadical (n*(n+1)) = p*(p+1)) : n = 15 := by
  by_contra hne
  have hbound := collision_near_euclid_quadratic_bound hn hne hphi hpmem hR
  have hnsmall : n < 12 := by norm_num at hbound ⊢; exact hbound
  interval_cases n <;> revert hphi <;> decide

end Erdos1003.Descent
