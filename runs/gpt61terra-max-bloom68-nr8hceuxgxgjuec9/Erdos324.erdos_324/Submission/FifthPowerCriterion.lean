import Mathlib

/-!
A partial result for Erdős 324: an exact primitive-gap criterion for the
affine fifth-power family. The missing-modulus hypothesis is not proved.
-/

open Polynomial
namespace Independent324TailAndSidon

/-- If there is no solution at all, every integer polynomial has a strict-pair
    collision beyond every prescribed index bound. -/
theorem disproof_forces_tails
    (h : ¬ ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ)))
    (f : ℤ[X]) (L : ℕ) :
    ∃ a b c d : ℕ, L ≤ a ∧ L ≤ c ∧ a < b ∧ c < d ∧
      (a,b) ≠ (c,d) ∧
      f.eval (a : ℤ) + f.eval (b : ℤ) = f.eval (c : ℤ) + f.eval (d : ℤ) := by
  classical
  by_contra hno
  apply h
  refine ⟨f.comp (X + C (L : ℤ)), ?_⟩
  intro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  change a < b at hab
  change c < d at hcd
  by_contra hp
  have hp' : (L+a,L+b) ≠ (L+c,L+d) := by
    intro he
    apply hp
    apply Prod.ext
    · have := congrArg Prod.fst he
      omega
    · have := congrArg Prod.snd he
      omega
  have heq' : f.eval ((L+a : ℕ) : ℤ) + f.eval ((L+b : ℕ) : ℤ) =
      f.eval ((L+c : ℕ) : ℤ) + f.eval ((L+d : ℕ) : ℤ) := by
    simp only [eval_comp, eval_add, eval_X, eval_C] at heq
    simpa only [Nat.cast_add, add_comm] using heq
  exact hno ⟨L+a,L+b,L+c,L+d,by omega,by omega,by omega,by omega,hp',heq'⟩

/-- Any nontrivial pair collision in a strictly increasing sequence is nested,
    after possibly exchanging the two pairs. -/
theorem collision_nested (f : ℕ → ℕ) (hmono : StrictMono f) (a b c d : ℕ)
    (hab : a < b) (hcd : c < d) (hne : (a,b) ≠ (c,d))
    (heq : f a + f b = f c + f d) :
    (a < c ∧ c < d ∧ d < b) ∨ (c < a ∧ a < b ∧ b < d) := by
  have hac : a ≠ c := by
    intro hac
    have hfb : f b = f d := by rw [hac] at heq; omega
    have hbd : b = d := hmono.injective hfb
    exact hne (Prod.ext hac hbd)
  by_cases hac' : a < c
  · left
    refine ⟨hac',hcd,?_⟩
    by_contra! hbd
    have h₁ := hmono hac'
    have h₂ := hmono.monotone hbd
    omega
  · right
    have hca : c < a := by omega
    refine ⟨hca,hab,?_⟩
    by_contra! hdb
    have h₁ := hmono hca
    have h₂ := hmono.monotone hdb
    omega

/-- A universal negative answer would imply nontrivial fifth-power collisions
    arbitrarily far out inside every infinite arithmetic progression. -/
theorem disproof_forces_fifth_collisions_in_every_progression
    (h : ¬ ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ)))
    (q r L : ℕ) (hq : 0 < q) :
    ∃ a b c d : ℕ, L ≤ a ∧ a < c ∧ c < d ∧ d < b ∧
      (q*a+r)^5 + (q*b+r)^5 = (q*c+r)^5 + (q*d+r)^5 := by
  let f : ℤ[X] := (C (q : ℤ) * X + C (r : ℤ))^5
  obtain ⟨a,b,c,d,ha,hc,hab,hcd,hne,heq⟩ := disproof_forces_tails h f L
  have heqN : (q*a+r)^5 + (q*b+r)^5 = (q*c+r)^5 + (q*d+r)^5 := by
    dsimp only [f] at heq
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X] at heq
    exact_mod_cast heq
  have hmono : StrictMono (fun i : ℕ => (q*i+r)^5) := by
    intro x y hxy
    apply Nat.pow_lt_pow_left _ (by norm_num)
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy hq) r
  rcases collision_nested _ hmono a b c d hab hcd hne heqN with h1 | h2
  · exact ⟨a,b,c,d,ha,h1.1,h1.2.1,h1.2.2,heqN⟩
  · exact ⟨c,d,a,b,hc,h2.1,h2.2.1,h2.2.2,heqN.symm⟩

/-- The only difference between restricted and ordinary Sidon for a strictly
    increasing sequence is a possible nontrivial three-term progression. -/
theorem strict_iff_ordinary_of_no_three_term_AP
    (f : ℕ → ℕ) (hmono : StrictMono f)
    (hno : ∀ a b c : ℕ, a < b → b < c → f a + f c ≠ f b + f b) :
    ({(a,b) : ℕ × ℕ | a < b}.InjOn (fun (a,b) => f a + f b)) ↔
    ({(a,b) : ℕ × ℕ | a ≤ b}.InjOn (fun (a,b) => f a + f b)) := by
  have hdouble (i a b : ℕ) (hab : a < b) : f i + f i ≠ f a + f b := by
    intro heq
    have hai : a < i := by
      by_contra! hia
      have h₁ := hmono.monotone hia
      have h₂ := hmono hab
      omega
    have hib : i < b := by
      by_contra! hbi
      have h₁ := hmono.monotone hbi
      have h₂ := hmono hab
      omega
    apply hno a i b hai hib
    exact heq.symm
  constructor
  · intro hstrict ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
    change a ≤ b at hab
    change c ≤ d at hcd
    change f a + f b = f c + f d at heq
    by_cases h1 : a = b
    · subst b
      by_cases h2 : c = d
      · subst d
        have hf : f a = f c := by omega
        have he : a = c := hmono.injective hf
        subst c
        rfl
      · have hc : c < d := lt_of_le_of_ne hcd h2
        exact False.elim (hdouble a c d hc heq)
    · have ha : a < b := lt_of_le_of_ne hab h1
      by_cases h2 : c = d
      · subst d
        exact False.elim (hdouble c a b ha heq.symm)
      · have hc : c < d := lt_of_le_of_ne hcd h2
        exact hstrict ha hc heq
  · intro hfull ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
    change a < b at hab
    change c < d at hcd
    exact hfull (le_of_lt hab) (le_of_lt hcd) heq

/-- Darmon--Merel's no-three-term progression theorem (here passed as a
    hypothesis, as it is not currently formalized in Mathlib) makes the
    restricted and ordinary fifth-power Sidon conjectures equivalent. -/
theorem fifth_strict_iff_ordinary
    (hDM : ∀ a b c : ℕ, a < b → b < c → a^5+c^5 ≠ b^5+b^5) :
    ({(a,b) : ℕ × ℕ | a < b}.InjOn (fun (a,b) => a^5+b^5)) ↔
    ({(a,b) : ℕ × ℕ | a ≤ b}.InjOn (fun (a,b) => a^5+b^5)) := by
  apply strict_iff_ordinary_of_no_three_term_AP (fun n : ℕ => n^5)
  · intro a b hab
    exact Nat.pow_lt_pow_left hab (by norm_num)
  · exact hDM

end Independent324TailAndSidon


open Polynomial
namespace Independent324Primitive

/-- Divide a positive nested fifth-power collision by its common gcd while
    preserving a coprime congruence modulus. -/
theorem primitive_extraction
    (q A B C D : ℕ) (hA : 0 < A) (hAC : A < C) (hCD : C < D) (hDB : D < B)
    (hcop : q.Coprime A) (hdivB : q ∣ B-A) (hdivC : q ∣ C-A) (hdivD : q ∣ D-A)
    (heq : A^5+B^5 = C^5+D^5) :
    ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧ q.Coprime a ∧
      q ∣ b-a ∧ q ∣ c-a ∧ q ∣ d-a ∧ a^5+b^5 = c^5+d^5 := by
  let g := Nat.gcd A (Nat.gcd B (Nat.gcd C D))
  have hgA : g ∣ A := Nat.gcd_dvd_left _ _
  have hgB : g ∣ B := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgC : g ∣ C := dvd_trans (Nat.gcd_dvd_right _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgD : g ∣ D := dvd_trans (Nat.gcd_dvd_right _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hgpos : 0 < g := by
    by_contra! hz
    have hz' : g = 0 := by omega
    rw [hz'] at hgA
    simp only [zero_dvd_iff] at hgA
    omega
  let a := A/g
  let b := B/g
  let c := C/g
  let d := D/g
  have hga : g*a = A := Nat.mul_div_cancel' hgA
  have hgb : g*b = B := Nat.mul_div_cancel' hgB
  have hgc : g*c = C := Nat.mul_div_cancel' hgC
  have hgd : g*d = D := Nat.mul_div_cancel' hgD
  have ha : 0 < a := by nlinarith
  have hac : a < c := (Nat.mul_lt_mul_left hgpos).mp (by rw [hga,hgc]; exact hAC)
  have hcd : c < d := (Nat.mul_lt_mul_left hgpos).mp (by rw [hgc,hgd]; exact hCD)
  have hdb : d < b := (Nat.mul_lt_mul_left hgpos).mp (by rw [hgd,hgb]; exact hDB)
  have hgcd : Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 := by
    dsimp only [a,b,c,d]
    rw [Nat.gcd_div hgC hgD, Nat.gcd_div hgB (Nat.dvd_gcd hgC hgD),
      Nat.gcd_div hgA (Nat.dvd_gcd hgB (Nat.dvd_gcd hgC hgD))]
    change g/g = 1
    exact Nat.div_self hgpos
  have hcopg : q.Coprime g := hcop.of_dvd_right hgA
  have hdivB' : q ∣ g*(b-a) := by
    rw [Nat.mul_sub_left_distrib, hgb, hga]
    exact hdivB
  have hdivC' : q ∣ g*(c-a) := by
    rw [Nat.mul_sub_left_distrib, hgc, hga]
    exact hdivC
  have hdivD' : q ∣ g*(d-a) := by
    rw [Nat.mul_sub_left_distrib, hgd, hga]
    exact hdivD
  have hcop_a : q.Coprime a := hcop.of_dvd_right (by rw [← hga]; exact dvd_mul_left a g)
  have hdivB'' : q ∣ b-a := hcopg.dvd_of_dvd_mul_left hdivB'
  have hdivC'' : q ∣ c-a := hcopg.dvd_of_dvd_mul_left hdivC'
  have hdivD'' : q ∣ d-a := hcopg.dvd_of_dvd_mul_left hdivD'
  have hsum : a^5+b^5 = c^5+d^5 := by
    have heqm : g^5*(a^5+b^5) = g^5*(c^5+d^5) := by
      rw [← hga, ← hgb, ← hgc, ← hgd] at heq
      simp only [mul_pow] at heq
      nlinarith only [heq]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hgpos 5) heqm
  exact ⟨a,b,c,d,ha,hac,hcd,hdb,hgcd,hcop_a,hdivB'',hdivC'',hdivD'',hsum⟩

/-- Normalize a nested fifth-power collision in the progression 1 mod q. -/
theorem progression_collision_to_primitive (q a b c d : ℕ) (hq : 0 < q)
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (heq : (q*a+1)^5 + (q*b+1)^5 = (q*c+1)^5 + (q*d+1)^5) :
    ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧ q.Coprime a ∧
      q ∣ b-a ∧ q ∣ c-a ∧ q ∣ d-a ∧ a^5+b^5 = c^5+d^5 := by
  let A := q*a+1
  let B := q*b+1
  let C := q*c+1
  let D := q*d+1
  have hA : 0 < A := by dsimp only [A]; omega
  have hAC : A < C := by dsimp only [A,C]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hac hq) 1
  have hCD : C < D := by dsimp only [C,D]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hcd hq) 1
  have hDB : D < B := by dsimp only [D,B]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hdb hq) 1
  have hcop : q.Coprime A := by
    dsimp only [A]
    rw [add_comm]
    exact (Nat.coprime_add_mul_left_right q 1 a).2 (Nat.coprime_one_right q)
  have hdivB : q ∣ B-A := by
    dsimp only [B,A]
    rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right q (b-a)
  have hdivC : q ∣ C-A := by
    dsimp only [C,A]
    rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right q (c-a)
  have hdivD : q ∣ D-A := by
    dsimp only [D,A]
    rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right q (d-a)
  exact primitive_extraction q A B C D hA hAC hCD hDB hcop hdivB hdivC hdivD heq

/-- A disproof would force primitive, positive, distinct fifth-power collisions
    whose differences are divisible by every prescribed positive modulus. -/
theorem disproof_forces_unbounded_primitive_fifth_collisions
    (h : ¬ ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ)))
    (q : ℕ) (hq : 0 < q) :
    ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧ q.Coprime a ∧
      q ∣ b-a ∧ q ∣ c-a ∧ q ∣ d-a ∧ a^5+b^5 = c^5+d^5 := by
  obtain ⟨a,b,c,d,_,hac,hcd,hdb,heq⟩ :=
    Independent324TailAndSidon.disproof_forces_fifth_collisions_in_every_progression h q 1 0 hq
  exact progression_collision_to_primitive q a b c d hq hac hcd hdb heq

/-- If a progression modulus admits no primitive fifth-power collision in a
    unit residue class, the explicit affine fifth power has unique pair sums. -/
theorem affine_fifth_of_no_congruent_primitive
    (q : ℕ) (hq : 0 < q)
    (hno : ∀ a b c d : ℕ, 0 < a → a < c → c < d → d < b →
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 → q.Coprime a →
      q ∣ b-a → q ∣ c-a → q ∣ d-a → a^5+b^5 = c^5+d^5 → False) :
    {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) =>
        ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (a : ℤ) +
        ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (b : ℤ)) := by
  intro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  change a < b at hab
  change c < d at hcd
  by_contra hne
  have heqN : (q*a+1)^5+(q*b+1)^5 = (q*c+1)^5+(q*d+1)^5 := by
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X] at heq
    exact_mod_cast heq
  have hmono : StrictMono (fun i : ℕ => (q*i+1)^5) := by
    intro x y hxy
    apply Nat.pow_lt_pow_left _ (by norm_num)
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy hq) 1
  have hprim : ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧ q.Coprime a ∧
      q ∣ b-a ∧ q ∣ c-a ∧ q ∣ d-a ∧ a^5+b^5 = c^5+d^5 := by
    rcases Independent324TailAndSidon.collision_nested _ hmono a b c d hab hcd hne heqN with h1 | h2
    · exact progression_collision_to_primitive q a b c d hq h1.1 h1.2.1 h1.2.2 heqN
    · exact progression_collision_to_primitive q c d a b hq h2.1 h2.2.1 h2.2.2 heqN.symm
  obtain ⟨u,v,w,z,hu,huw,hwz,hzv,hg,hc,hb,hd,he,hsum⟩ := hprim
  exact hno u v w z hu huw hwz hzv hg hc hb hd he hsum

/-- If primitive fifth-power collisions have bounded inner gap, the indicated
    affine fifth-power polynomial explicitly solves the strict-pair problem. -/
theorem bounded_primitive_fifth_explicit
    (M : ℕ)
    (hbound : ∀ a b c d : ℕ, 0 < a → a < c → c < d → d < b →
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 →
      a^5+b^5 = c^5+d^5 → c-a ≤ M) :
    {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) =>
        ((C (((M+1 : ℕ) : ℤ)) * X + C 1)^5 : ℤ[X]).eval (a : ℤ) +
        ((C (((M+1 : ℕ) : ℤ)) * X + C 1)^5 : ℤ[X]).eval (b : ℤ)) := by
  let q : ℕ := M+1
  have hq : 0 < q := by dsimp only [q]; omega
  intro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  change a < b at hab
  change c < d at hcd
  by_contra hne
  have heqN : (q*a+1)^5+(q*b+1)^5 = (q*c+1)^5+(q*d+1)^5 := by
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X] at heq
    dsimp only [q]
    exact_mod_cast heq
  have hmono : StrictMono (fun i : ℕ => (q*i+1)^5) := by
    intro x y hxy
    apply Nat.pow_lt_pow_left _ (by norm_num)
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy hq) 1
  have hprim : ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧ q.Coprime a ∧
      q ∣ b-a ∧ q ∣ c-a ∧ q ∣ d-a ∧ a^5+b^5 = c^5+d^5 := by
    rcases Independent324TailAndSidon.collision_nested _ hmono a b c d hab hcd hne heqN with h1 | h2
    · exact progression_collision_to_primitive q a b c d hq h1.1 h1.2.1 h1.2.2 heqN
    · exact progression_collision_to_primitive q c d a b hq h2.1 h2.2.1 h2.2.2 heqN.symm
  obtain ⟨u,v,w,z,hu,huw,hwz,hzv,hg,_,_,hdiv,_,hsum⟩ := hprim
  have hbnd := hbound u v w z hu huw hwz hzv hg hsum
  have hqle : q ≤ w-u := Nat.le_of_dvd (by omega) hdiv
  dsimp only [q] at hqle
  omega


end Independent324Primitive




open Polynomial
namespace Independent324Criterion

/-- A collision in any unit residue class can be scaled into the progression
    1 modulo q, and hence defeats the affine fifth-power candidate. -/
theorem collision_in_unit_class_refutes_affine_fifth
    (q a b c d : ℕ) (hq : 0 < q)
    (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hcop : q.Coprime a) (hdivB : q ∣ b-a) (hdivC : q ∣ c-a) (hdivD : q ∣ d-a)
    (heq : a^5+b^5 = c^5+d^5) :
    ¬ {(i,j) : ℕ × ℕ | i < j}.InjOn
      (fun (i,j) =>
        ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (i : ℤ) +
        ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (j : ℤ)) := by
  obtain ⟨m,hmq,hm⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop.symm (by omega : q ≠ 0)
  let t := m+q
  have ht : 0 < t := by dsimp only [t]; omega
  have hmodA : a*t ≡ 1 [MOD q] := by
    change (a*t)%q = 1%q
    dsimp only [t]
    rw [mul_add, Nat.add_mul_mod_self_right]
    exact hm
  have hAB : a ≡ b [MOD q] := (Nat.modEq_iff_dvd' (by omega)).2 hdivB
  have hAC : a ≡ c [MOD q] := (Nat.modEq_iff_dvd' (by omega)).2 hdivC
  have hAD : a ≡ d [MOD q] := (Nat.modEq_iff_dvd' (by omega)).2 hdivD
  have hmodB : b*t ≡ 1 [MOD q] := (hAB.mul_right t).symm.trans hmodA
  have hmodC : c*t ≡ 1 [MOD q] := (hAC.mul_right t).symm.trans hmodA
  have hmodD : d*t ≡ 1 [MOD q] := (hAD.mul_right t).symm.trans hmodA
  have lift (x : ℕ) (hxpos : 0 < x) (hxmod : x ≡ 1 [MOD q]) : ∃ i, x = q*i+1 := by
    have hxdiv : q ∣ x-1 := (Nat.modEq_iff_dvd' (by omega)).1 hxmod.symm
    obtain ⟨i,hi⟩ := hxdiv
    exact ⟨i,by omega⟩
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  obtain ⟨i,hi⟩ := lift (a*t) (Nat.mul_pos ha ht) hmodA
  obtain ⟨j,hj⟩ := lift (b*t) (Nat.mul_pos hb ht) hmodB
  obtain ⟨k,hk⟩ := lift (c*t) (Nat.mul_pos hc ht) hmodC
  obtain ⟨l,hl⟩ := lift (d*t) (Nat.mul_pos hd ht) hmodD
  have hik : i < k := by
    have hh := Nat.mul_lt_mul_of_pos_right hac ht
    rw [hi,hk] at hh
    nlinarith only [hh,hq]
  have hkl : k < l := by
    have hh := Nat.mul_lt_mul_of_pos_right hcd ht
    rw [hk,hl] at hh
    nlinarith only [hh,hq]
  have hlj : l < j := by
    have hh := Nat.mul_lt_mul_of_pos_right hdb ht
    rw [hl,hj] at hh
    nlinarith only [hh,hq]
  have hij : i < j := by omega
  have hscaled : (q*i+1)^5+(q*j+1)^5 = (q*k+1)^5+(q*l+1)^5 := by
    have hscale : (a*t)^5+(b*t)^5=(c*t)^5+(d*t)^5 := by
      calc
        (a*t)^5+(b*t)^5 = (a^5+b^5)*t^5 := by ring
        _ = (c^5+d^5)*t^5 := by rw [heq]
        _ = (c*t)^5+(d*t)^5 := by ring
    simpa only [hi,hj,hk,hl] using hscale
  intro hinj
  have heval : ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (i : ℤ) +
      ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (j : ℤ) =
      ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (k : ℤ) +
      ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (l : ℤ) := by
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X]
    exact_mod_cast hscaled
  have hp : (i,j) = (k,l) := hinj hij hkl heval
  have he : i = k := congrArg Prod.fst hp
  omega

/-- The exact arithmetic criterion for the explicit candidate `(qX+1)^5`. -/
theorem affine_fifth_iff_no_primitive_congruent_collision (q : ℕ) (hq : 0 < q) :
    ({(i,j) : ℕ × ℕ | i < j}.InjOn
      (fun (i,j) =>
        ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (i : ℤ) +
        ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (j : ℤ))) ↔
    ¬ ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧ q.Coprime a ∧
      q ∣ b-a ∧ q ∣ c-a ∧ q ∣ d-a ∧ a^5+b^5 = c^5+d^5 := by
  constructor
  · intro hinj ⟨a,b,c,d,ha,hac,hcd,hdb,_,hcop,hB,hC,hD,heq⟩
    exact collision_in_unit_class_refutes_affine_fifth q a b c d hq ha hac hcd hdb hcop hB hC hD heq hinj
  · intro hno
    apply Independent324Primitive.affine_fifth_of_no_congruent_primitive q hq
    intro a b c d ha hac hcd hdb hg hcop hB hC hD heq
    exact hno ⟨a,b,c,d,ha,hac,hcd,hdb,hg,hcop,hB,hC,hD,heq⟩

end Independent324Criterion


open scoped Polynomial
open Polynomial
namespace Sidon324PrimitiveGaps

/-- A primitive tuple is coprime to any common divisor of its three gaps. -/
lemma primitive_unit_for_gap_modulus (q a b c d : ℕ)
    (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d)
    (hprim : Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1)
    (hB : q ∣ b-a) (hC : q ∣ c-a) (hD : q ∣ d-a) : q.Coprime a := by
  let g := Nat.gcd q a
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hga : g ∣ a := Nat.gcd_dvd_right _ _
  have hgb : g ∣ b := by
    have h := dvd_add hga (dvd_trans hgq hB)
    have he : a+(b-a)=b := Nat.add_sub_of_le hab
    rwa [he] at h
  have hgc : g ∣ c := by
    have h := dvd_add hga (dvd_trans hgq hC)
    have he : a+(c-a)=c := Nat.add_sub_of_le hac
    rwa [he] at h
  have hgd : g ∣ d := by
    have h := dvd_add hga (dvd_trans hgq hD)
    have he : a+(d-a)=d := Nat.add_sub_of_le had
    rwa [he] at h
  have hg : g ∣ Nat.gcd a (Nat.gcd b (Nat.gcd c d)) :=
    Nat.dvd_gcd hga (Nat.dvd_gcd hgb (Nat.dvd_gcd hgc hgd))
  rw [hprim] at hg
  exact Nat.dvd_one.mp hg

/-- Exact arithmetic criterion for the affine fifth-power polynomial in terms
    of primitive collisions and the gcd of their three common differences. -/
theorem affine_fifth_iff_no_primitive_gapdiv (q : ℕ) (hq : 0 < q) :
    ({(i,j) : ℕ × ℕ | i < j}.InjOn
      (fun (i,j) =>
        ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (i : ℤ) +
        ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (j : ℤ))) ↔
    ¬ ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
      Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧
      q ∣ Nat.gcd (b-a) (Nat.gcd (c-a) (d-a)) ∧ a^5+b^5=c^5+d^5 := by
  rw [Independent324Criterion.affine_fifth_iff_no_primitive_congruent_collision q hq]
  constructor
  · intro hno ⟨a,b,c,d,ha,hac,hcd,hdb,hprim,hdiv,heq⟩
    have hB : q ∣ b-a := dvd_trans hdiv (Nat.gcd_dvd_left _ _)
    have hC : q ∣ c-a := dvd_trans hdiv (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hD : q ∣ d-a := dvd_trans hdiv (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hcop := primitive_unit_for_gap_modulus q a b c d (by omega) (by omega) (by omega) hprim hB hC hD
    exact hno ⟨a,b,c,d,ha,hac,hcd,hdb,hprim,hcop,hB,hC,hD,heq⟩
  · intro hno ⟨a,b,c,d,ha,hac,hcd,hdb,hprim,_,hB,hC,hD,heq⟩
    have hdiv : q ∣ Nat.gcd (b-a) (Nat.gcd (c-a) (d-a)) :=
      Nat.dvd_gcd hB (Nat.dvd_gcd hC hD)
    exact hno ⟨a,b,c,d,ha,hac,hcd,hdb,hprim,hdiv,heq⟩

/-- This is an exact criterion for success within the affine fifth-power
    subfamily, not an equivalence with Erdős 324 for all polynomials. -/
theorem affine_fifth_family_iff_missing_modulus :
    (∃ q : ℕ, 0 < q ∧
      {(i,j) : ℕ × ℕ | i < j}.InjOn
        (fun (i,j) =>
          ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (i : ℤ) +
          ((C (q : ℤ) * X + C 1)^5 : ℤ[X]).eval (j : ℤ))) ↔
    (∃ q : ℕ, 0 < q ∧
      ¬ ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
        Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧
        q ∣ Nat.gcd (b-a) (Nat.gcd (c-a) (d-a)) ∧ a^5+b^5=c^5+d^5) := by
  constructor
  · rintro ⟨q,hq,hinj⟩
    exact ⟨q,hq,(affine_fifth_iff_no_primitive_gapdiv q hq).mp hinj⟩
  · rintro ⟨q,hq,hno⟩
    exact ⟨q,hq,(affine_fifth_iff_no_primitive_gapdiv q hq).mpr hno⟩

end Sidon324PrimitiveGaps

open Polynomial

/-- A missing primitive-gap modulus would supply an explicit integer-polynomial
    witness. This implication does not establish the missing-modulus hypothesis. -/
theorem missing_primitive_modulus_gives_polynomial
    (h : ∃ q : ℕ, 0 < q ∧
      ¬ ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
        Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧
        q ∣ Nat.gcd (b-a) (Nat.gcd (c-a) (d-a)) ∧ a^5+b^5=c^5+d^5) :
    ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ)) := by
  obtain ⟨q, hq, hno⟩ := h
  refine ⟨(C (q : ℤ) * X + C 1)^5, ?_⟩
  exact (Sidon324PrimitiveGaps.affine_fifth_iff_no_primitive_gapdiv q hq).mpr hno
