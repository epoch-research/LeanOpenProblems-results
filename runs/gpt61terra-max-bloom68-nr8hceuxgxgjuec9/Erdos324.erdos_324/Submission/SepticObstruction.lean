import Mathlib

/-!
A partial result for Erdős 324. A Pell orbit gives collisions on every tail
for an explicit two-parameter family of monic seventh-degree polynomials.
This is not an obstruction for all polynomials.
-/

open Polynomial

namespace SepticObstruction

set_option maxHeartbeats 0

def base (x : ℤ) : ℤ :=
  x^7 + 5229*x^5 + 25244163*x^3 + 84268633743*x

/-- The relevant increment equation contains a Pell conic as a factor. -/
theorem base_identity (x y : ℤ) :
    base (x+24) - base (x-24) - base (y+3) + base (y-3) =
      42*(2*x^2-y^2+3150)*
        (4*x^4+2*x^2*y^2+y^4+20160*x^2+6930*y^2+32715900) := by
  dsimp [base]
  ring

def orbit : ℕ → ℤ × ℤ
  | 0 => (165,240)
  | n+1 =>
      (3*(orbit n).1+2*(orbit n).2,
       4*(orbit n).1+3*(orbit n).2)

theorem orbit_pell (n : ℕ) :
    (orbit n).2^2 - 2*(orbit n).1^2 = 3150 := by
  induction n with
  | zero => norm_num [orbit]
  | succ n ih =>
      change (4*(orbit n).1+3*(orbit n).2)^2 -
        2*(3*(orbit n).1+2*(orbit n).2)^2 = 3150
      nlinarith [ih]

theorem orbit_bounds (n : ℕ) :
    (n : ℤ)+165 ≤ (orbit n).1 ∧ (orbit n).1+28 ≤ (orbit n).2 := by
  induction n with
  | zero => norm_num [orbit]
  | succ n ih =>
      change ((n+1 : ℕ) : ℤ)+165 ≤ 3*(orbit n).1+2*(orbit n).2 ∧
        3*(orbit n).1+2*(orbit n).2+28 ≤
          4*(orbit n).1+3*(orbit n).2
      simp only [Nat.cast_add, Nat.cast_one]
      have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
      omega

theorem base_collision (x y : ℤ) (h : y^2-2*x^2=3150) :
    base (x-24)+base (y+3) = base (x+24)+base (y-3) := by
  have hz : 2*x^2-y^2+3150=0 := by linarith
  have hi := base_identity x y
  rw [hz] at hi
  simp only [mul_zero, zero_mul] at hi
  linarith

/-- Scaling the base polynomial and shifting the input preserves its Pell
    collisions. The coefficient parameter `q` must be positive. -/
noncomputable def family (q r : ℕ) : ℤ[X] :=
  (X + C (r : ℤ))^7 +
    C (5229*(q : ℤ)^2) * (X + C (r : ℤ))^5 +
    C (25244163*(q : ℤ)^4) * (X + C (r : ℤ))^3 +
    C (84268633743*(q : ℤ)^6) * (X + C (r : ℤ))


/-- The family really has the advertised monic degree seven. -/
theorem family_monic_degree (q r : ℕ) : (family q r).IsMonicOfDegree 7 := by
  let p : ℤ[X] := X + C (r : ℤ)
  have hm : (p^7).IsMonicOfDegree 7 := by
    apply IsMonicOfDegree.mk
    · exact natDegree_pow_X_add_C 7 (r : ℤ)
    · exact (monic_X_add_C (r : ℤ)).pow 7
  have h5 : (C (5229*(q : ℤ)^2) * p^5).natDegree ≤ 5 := by
    calc
      _ ≤ (p^5).natDegree := natDegree_C_mul_le _ _
      _ = 5 := natDegree_pow_X_add_C 5 (r : ℤ)
  have h3 : (C (25244163*(q : ℤ)^4) * p^3).natDegree ≤ 3 := by
    calc
      _ ≤ (p^3).natDegree := natDegree_C_mul_le _ _
      _ = 3 := natDegree_pow_X_add_C 3 (r : ℤ)
  have h1 : (C (84268633743*(q : ℤ)^6) * p).natDegree ≤ 1 := by
    calc
      _ ≤ p.natDegree := natDegree_C_mul_le _ _
      _ = 1 := natDegree_X_add_C (r : ℤ)
  exact ((hm.add_right (by omega : (C (5229*(q : ℤ)^2) * p^5).natDegree < 7)).add_right
    (by omega : (C (25244163*(q : ℤ)^4) * p^3).natDegree < 7)).add_right
      (by omega : (C (84268633743*(q : ℤ)^6) * p).natDegree < 7)

theorem eval_family (q r : ℕ) (t : ℤ) :
    (family q r).eval ((q : ℤ)*t-(r : ℤ)) = (q : ℤ)^7 * base t := by
  simp only [family, eval_add, eval_pow, eval_mul, eval_X, eval_C, base]
  ring


/-- The first collision in the Pell orbit, for the shifted base polynomial. -/
theorem first_example :
    (family 1 1).eval 140 + (family 1 1).eval 242 = 56326768817725440 ∧
    (family 1 1).eval 188 + (family 1 1).eval 236 = 56326768817725440 := by
  norm_num [family, eval_add, eval_pow, eval_mul, eval_X, eval_C]

/-- Every tail contains a strict collision for each member of the family.
    Its four indices even lie in a single residue class modulo `q`. -/
theorem family_collision (q r N : ℕ) (hq : 0 < q) :
    ∃ a c d b : ℕ, N ≤ a ∧ a < c ∧ c < d ∧ d < b ∧
      a % q = (q - r % q) % q ∧
      a % q = c % q ∧ c % q = d % q ∧ d % q = b % q ∧
      (family q r).eval (a : ℤ) + (family q r).eval (b : ℤ) =
        (family q r).eval (c : ℤ) + (family q r).eval (d : ℤ) := by
  let n := N+r
  let x := (orbit n).1
  let y := (orbit n).2
  have hb := orbit_bounds n
  have hx : (N : ℤ)+(r : ℤ)+165 ≤ x := by
    simpa only [n, Nat.cast_add] using hb.1
  have hy : x+28 ≤ y := hb.2
  have hqz : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hx24 : 0 ≤ x-24 := by omega
  have hqprod : 0 ≤ ((q : ℤ)-1)*(x-24) :=
    mul_nonneg (by omega) hx24
  let a : ℤ := (q : ℤ)*(x-24)-(r : ℤ)
  let c : ℤ := (q : ℤ)*(x+24)-(r : ℤ)
  let d : ℤ := (q : ℤ)*(y-3)-(r : ℤ)
  let b : ℤ := (q : ℤ)*(y+3)-(r : ℤ)
  have ha : (N : ℤ) ≤ a := by dsimp [a]; nlinarith
  have hac : a < c := by dsimp [a,c]; nlinarith
  have hcd : c < d := by
    dsimp [c,d]
    have hp : 0 < (q : ℤ)*(y-x-27) := mul_pos (by omega) (by omega)
    nlinarith
  have hdb : d < b := by dsimp [d,b]; nlinarith
  have ha0 : 0 ≤ a := by omega
  have hc0 : 0 ≤ c := by omega
  have hd0 : 0 ≤ d := by omega
  have hb0 : 0 ≤ b := by omega
  have ea : (a.toNat : ℤ)=a := Int.toNat_of_nonneg ha0
  have ec : (c.toNat : ℤ)=c := Int.toNat_of_nonneg hc0
  have ed : (d.toNat : ℤ)=d := Int.toNat_of_nonneg hd0
  have eb : (b.toNat : ℤ)=b := Int.toNat_of_nonneg hb0
  have hmod (t : ℤ) :
      ((q : ℤ)*t-(r : ℤ)) % (q : ℤ) = (-(r : ℤ)) % (q : ℤ) := by
    calc
      _ = (-(r : ℤ) + t*(q : ℤ)) % (q : ℤ) := by congr 1; ring
      _ = (-(r : ℤ)) % (q : ℤ) := Int.add_mul_emod_self_right _ _ _
  have hma : a % (q : ℤ) = (-(r : ℤ)) % (q : ℤ) := hmod (x-24)
  have hmc : c % (q : ℤ) = (-(r : ℤ)) % (q : ℤ) := hmod (x+24)
  have hmd : d % (q : ℤ) = (-(r : ℤ)) % (q : ℤ) := hmod (y-3)
  have hmb : b % (q : ℤ) = (-(r : ℤ)) % (q : ℤ) := hmod (y+3)
  have same (z t : ℤ) (hz : 0 ≤ z) (ht : 0 ≤ t)
      (hzmod : z % (q : ℤ) = (-(r : ℤ)) % (q : ℤ))
      (htmod : t % (q : ℤ) = (-(r : ℤ)) % (q : ℤ)) :
      z.toNat % q = t.toNat % q := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod, Int.natCast_emod,
      Int.toNat_of_nonneg hz, Int.toNat_of_nonneg ht, hzmod, htmod]
  have hpell : y^2-2*x^2=3150 := orbit_pell n
  have hbase := base_collision x y hpell
  have he : (family q r).eval a + (family q r).eval b =
      (family q r).eval c + (family q r).eval d := by
    dsimp only [a,b,c,d]
    simp only [eval_family, ← mul_add, hbase]
  have hres : a.toNat % q = (q - r % q) % q := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod, ea, hma, Int.natCast_mod,
      Int.natCast_sub (Nat.mod_lt r hq).le, Int.natCast_mod,
      Int.neg_emod_eq_sub_emod]
    exact (Int.sub_emod_emod _ _ _).symm
  refine ⟨a.toNat,c.toNat,d.toNat,b.toNat,?_,?_,?_,?_,hres,?_,?_,?_,?_⟩
  · exact_mod_cast (show (N:ℤ) ≤ (a.toNat:ℤ) by simpa [ea] using ha)
  · exact_mod_cast (show (a.toNat:ℤ) < (c.toNat:ℤ) by simpa [ea,ec] using hac)
  · exact_mod_cast (show (c.toNat:ℤ) < (d.toNat:ℤ) by simpa [ec,ed] using hcd)
  · exact_mod_cast (show (d.toNat:ℤ) < (b.toNat:ℤ) by simpa [ed,eb] using hdb)
  · exact same a c ha0 hc0 hma hmc
  · exact same c d hc0 hd0 hmc hmd
  · exact same d b hd0 hb0 hmd hmb
  · simpa only [ea,eb,ec,ed] using he

/-- No member of the family has injective strict-pair sums. -/
theorem family_not_injon (q r : ℕ) (hq : 0 < q) :
    ¬ {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => (family q r).eval (a:ℤ) + (family q r).eval (b:ℤ)) := by
  intro hinj
  obtain ⟨a,c,d,b,_,hac,hcd,hdb,_,_,_,_,he⟩ := family_collision q r 0 hq
  have hab : a < b := lt_trans hac (lt_trans hcd hdb)
  have hp : (a,b)=(c,d) := hinj hab hcd he
  exact (ne_of_lt hac) (congrArg Prod.fst hp)


/-- For any prescribed residue class, there is a monic septic with
    collisions on every tail entirely within that class. -/
theorem exists_monic_septic_collision_in_class (q s : ℕ)
    (hq : 0 < q) (hs : s < q) :
    ∃ f : ℤ[X], f.IsMonicOfDegree 7 ∧ ∀ N : ℕ,
      ∃ a c d b : ℕ, N ≤ a ∧ a < c ∧ c < d ∧ d < b ∧
        a % q = s ∧ c % q = s ∧ d % q = s ∧ b % q = s ∧
        f.eval (a : ℤ)+f.eval (b : ℤ) =
          f.eval (c : ℤ)+f.eval (d : ℤ) := by
  let r := q-s
  have hr : (q-r%q)%q = s := by
    dsimp [r]
    by_cases hs0 : s=0
    · subst s
      simp
    · have hlt : q-s < q := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self hs.le, Nat.mod_eq_of_lt hs]
  refine ⟨family q r, family_monic_degree q r, ?_⟩
  intro N
  obtain ⟨a,c,d,b,ha,hac,hcd,hdb,hres,hacmod,hcdmod,hdbmod,he⟩ :=
    family_collision q r N hq
  have hca : a % q = s := hres.trans hr
  have hcc : c % q = s := hacmod.symm.trans hca
  have hdd : d % q = s := hcdmod.symm.trans hcc
  have hbb : b % q = s := hdbmod.symm.trans hdd
  exact ⟨a,c,d,b,ha,hac,hcd,hdb,hca,hcc,hdd,hbb,he⟩

end SepticObstruction
