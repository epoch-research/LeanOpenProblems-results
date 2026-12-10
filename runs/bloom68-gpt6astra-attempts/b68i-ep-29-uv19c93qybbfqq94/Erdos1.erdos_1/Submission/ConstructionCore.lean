import FormalConjecturesUtil

/-!
# Algebra, coprimality, and labels for the recursive construction

The parameters satisfy `N' = 2N²` and `T' = T(2N-T)`. A finite-field
orbit argument proves that every complementary factor `N-T` is coprime
to every translation parameter. Prefix counts on a two-jump cycle then
control its residue-fiber labels and yield a criterion for injective sums.
-/

namespace Erdos1Construction

section Algebra
variable {R : Type*} [CommRing R]

theorem leftCongruence (N T p c u : R) :
    (2*N^2)*((2*N-T)*u-2*p*c)-2*((N-T)*p)*(2*N*c) =
      2*N*(2*N-T)*(N*u-2*p*c) := by ring

theorem rightCongruence (N T p c : R) :
    (2*N^2)*(2*p*c)-2*((N-T)*p)*(2*(N-T)*c) =
      4*p*(T*(2*N-T))*c := by ring

end Algebra

/- A periodic orbit cannot reach a different fixed point. No finiteness or
injectivity of the iterated function is assumed. -/

theorem periodic_avoids_fixed {α : Type*} (f : α → α) (x y : α)
    (d : ℕ) (hd : 0 < d) (hp : Function.IsPeriodicPt f d x)
    (hy : Function.IsFixedPt f y) (hxy : x ≠ y) (k : ℕ) :
    f^[k] x ≠ y := by
  intro h
  have hxk : Function.IsPeriodicPt f^[k] d x := hp.iterate k
  have hyk : Function.IsPeriodicPt f^[k] d y := (hy.iterate k).isPeriodicPt d
  apply hxy
  exact hxk.eq_of_apply_eq_same hyk hd (h.trans (hy.iterate k).eq.symm)

theorem return_via_zero_avoids_one {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (j k : ℕ)
    (hj : (fun x : K => (1+x^2)/2)^[j] (1/2) = 0) :
    (fun x : K => (1+x^2)/2)^[k] (1/2) ≠ 1 := by
  let f : K → K := fun x => (1+x^2)/2
  have hp : Function.IsPeriodicPt f (j+1) (1/2) := by
    change f^[j+1] (1/2) = 1/2
    rw [Function.iterate_succ_apply']
    change (1+((fun x : K => (1+x^2)/2)^[j] (1/2))^2)/2 = 1/2
    rw [hj]
    simp
  have hfix : Function.IsFixedPt f 1 := by
    change (1+(1 : K)^2)/2 = 1
    simp only [one_pow]
    norm_num only [show (1 : K)+1=2 by ring]
    exact div_self h2
  have hne : (1/2 : K) ≠ 1 := by
    intro h
    have h12 : (1 : K) = 2 := by simpa using (div_eq_iff h2).mp h
    have h10 : (1 : K) = 0 := by linear_combination -h12
    exact one_ne_zero h10
  exact periodic_avoids_fixed f (1/2) 1 (j+1) (by omega) hp hfix hne k

/- A label that changes only when a monotone counter changes is constant
on every plateau. This formalizes both forward-edge labels at once. -/

theorem label_constant_on_plateau {α : Type*}
    (b : ℕ → ℕ) (F : ℕ → α) (hb : Monotone b)
    (hs : ∀ i, b (i+1) = b i → F (i+1) = F i)
    (i d : ℕ) (heq : b i = b (i+d)) : F i = F (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hm : b i = b (i+d) := le_antisymm (hb (by omega)) (by
        calc
          b (i+d) ≤ b (i+(d+1)) := hb (by omega)
          _ = b i := heq.symm)
      have hh : b (i+d+1) = b (i+d) := by
        calc
          b (i+d+1) = b i := by simpa [Nat.add_assoc] using heq.symm
          _ = b (i+d) := hm
      calc
        F i = F (i+d) := ih hm
        _ = F (i+d+1) := (hs (i+d) hh).symm
        _ = F (i+d.succ) := by congr 1

theorem cycle_plateau {α : Type*}
    (b : ℕ → ℕ) (F : ℕ → α) (N T j : ℕ)
    (hT : 0 < T) (hb : Monotone b) (h0 : b 0 = 0) (hN : b N = T)
    (hF : F N = F 0) (hs : ∀ i, b (i+1) = b i → F (i+1) = F i)
    (hj : j ≤ N) (hdiv : T ∣ b j) : F j = F 0 := by
  have hle : b j ≤ T := hN ▸ hb hj
  rcases hdiv with ⟨q,hq⟩
  have hqle : q ≤ 1 := by nlinarith
  have hcases : b j = 0 ∨ b j = T := by
    rcases (show q=0 ∨ q=1 by omega) with h | h <;> simp [hq,h]
  rcases hcases with h | h
  · simpa using (label_constant_on_plateau b F hb hs 0 j (by simp [h0,h])).symm
  · have hp : F j = F (j+(N-j)) :=
      label_constant_on_plateau b F hb hs j (N-j) (by rw [Nat.add_sub_of_le hj,hN,h])
    simpa [Nat.add_sub_of_le hj,hF] using hp

/- The key modular-chain implication, in prefix-counter form. This avoids
assuming graph components are in bijection with residues. -/

theorem cycle_residue_label {α : Type*}
    (b : ℕ → ℕ) (F : ℕ → α) (X : ℕ → ℤ) (N T j : ℕ)
    (hT : 0 < T) (hcop : IsCoprime (T : ℤ) (N : ℤ))
    (hb : Monotone b) (h0 : b 0 = 0) (hN : b N = T)
    (hF : F N = F 0) (hs : ∀ i, b (i+1) = b i → F (i+1) = F i)
    (hj : j ≤ N)
    (hX : X j-X 0 = (j : ℤ)*T-(b j : ℤ)*N)
    (hres : (T : ℤ) ∣ X j-X 0) : F j = F 0 := by
  have hm : (T : ℤ) ∣ (b j : ℤ)*N := by
    have hz := dvd_sub (dvd_mul_left (T : ℤ) (j : ℤ)) hres
    convert hz using 1 <;> first | rfl | (rw [hX]; ring)
  have hd : (T : ℤ) ∣ (b j : ℤ) := hcop.dvd_of_dvd_mul_right hm
  have hdn : T ∣ b j := by exact_mod_cast hd
  exact cycle_plateau b F N T j hT hb h0 hN hF hs hj hdn

/- Conclude injectivity without presupposing that target subset sums tile.
Only the unit 2p is needed in this direction; N need not be cancelled. -/

theorem target_injective {S : Type*} (X Y H : S → ℤ) (N T q : ℤ)
    (hT : T ≠ 0) (hq : IsCoprime T q) (hX : Function.Injective X)
    (hcong : ∀ u, T ∣ N*Y u-q*X u)
    (hlabel : ∀ u v, T ∣ X u-X v →
      Y u = Y v ∧ X u-X v = T*(H u-H v)) :
    Function.Injective (fun u => T*H u+Y u) := by
  intro u v h
  have hdy : T ∣ Y u-Y v := by
    refine ⟨H v-H u, ?_⟩
    linear_combination h
  have hc : T ∣ N*(Y u-Y v)-q*(X u-X v) := by
    convert dvd_sub (hcong u) (hcong v) using 1 <;> first | rfl | ring
  have hm : T ∣ q*(X u-X v) := by
    have he := dvd_sub (dvd_mul_of_dvd_right hdy N) hc
    convert he using 1 <;> first | rfl | ring
  have hl := hlabel u v (hq.dvd_of_dvd_mul_left hm)
  have hh : H u = H v := by
    have hz : T*(H u-H v) = 0 := by linear_combination h - hl.1
    have : H u-H v=0 := (mul_eq_zero.mp hz).resolve_left hT
    omega
  apply hX
  have : X u-X v=0 := by rw [hl.2,hh,sub_self,mul_zero]
  omega

/- The actual parameter recurrence: all-level coprimality, not just the
abstract orbit mechanism or a finite gcd grid. -/

def parameters : ℕ → ℤ × ℤ
  | 0 => (2,1)
  | k+1 => let (N,T) := parameters k
           (2*N^2,T*(2*N-T))

def auxN (k : ℕ) : ℤ := (parameters k).1

def auxT (k : ℕ) : ℤ := (parameters k).2

@[simp] theorem auxN_zero : auxN 0=2 := rfl
@[simp] theorem auxT_zero : auxT 0=1 := rfl
@[simp] theorem auxN_succ (k : ℕ) : auxN (k+1)=2*(auxN k)^2 := rfl
@[simp] theorem auxT_succ (k : ℕ) : auxT (k+1)=auxT k*(2*auxN k-auxT k) := rfl

theorem auxT_mod_two (k : ℕ) : (auxT k : ZMod 2)=1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      push_cast [auxT_succ]
      rw [ih]
      simp only [one_mul]
      rw [show (2 : ZMod 2)=0 by decide]
      norm_num
      decide

theorem auxN_nonzero_cast {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (auxN k : K) ≠ 0 := by
  induction k with
  | zero => simpa using h2
  | succ k ih =>
      rw [auxN_succ]
      push_cast
      exact mul_ne_zero h2 (pow_ne_zero 2 ih)

def normalized {K : Type*} [Field K] (k : ℕ) : K :=
  ((auxN k-auxT k : ℤ) : K)/(auxN k : K)

theorem normalized_zero {K : Type*} [Field K] : (normalized 0 : K)=1/2 := by
  norm_num [normalized]

theorem normalized_succ {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (normalized (k+1) : K)=(1+(normalized k)^2)/2 := by
  have hN := auxN_nonzero_cast h2 k
  unfold normalized
  rw [auxN_succ,auxT_succ]
  push_cast
  field_simp
  ring

theorem normalized_iterate {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (normalized k : K)=(fun x : K => (1+x^2)/2)^[k] (1/2) := by
  induction k with
  | zero => simpa using (normalized_zero (K := K))
  | succ k ih => rw [normalized_succ h2,Function.iterate_succ_apply',ih]

theorem all_parameter_coprime (j k : ℕ) : IsCoprime (auxN j-auxT j) (auxT k) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp hA hT
  have hzA : ((auxN j-auxT j : ℤ) : ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hA)
  have hzT : (auxT k : ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hT)
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    have h10 : (1 : ZMod 2)=0 := (auxT_mod_two k).symm.trans hzT
    exact one_ne_zero h10
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
  have hj : (normalized j : ZMod p)=0 := by simp [normalized,hzA]
  have hk : (normalized k : ZMod p)=1 := by
    simp [normalized,Int.cast_sub,hzT,auxN_nonzero_cast h2 k]
  rw [normalized_iterate h2 j] at hj
  rw [normalized_iterate h2 k] at hk
  exact return_via_zero_avoids_one h2 j k hj hk

end Erdos1Construction
