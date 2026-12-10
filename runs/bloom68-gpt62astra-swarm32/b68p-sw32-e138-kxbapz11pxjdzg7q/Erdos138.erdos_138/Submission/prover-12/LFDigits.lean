import FormalConjecturesUtil

/-! # A residue vector with parallel digit directions on its collision fibers -/
namespace Erdos138.LF

/-- Base-`b` digit in place `j`. -/
def rawDigit (b n j : ℕ) : ℕ := n / b^j % b

/-- The first `h` digits, from lowest place upwards. -/
def digitVec (b h n : ℕ) : Fin h → ℕ := fun i => rawDigit b n i.val

/-- Compressed address in `(ℤ/M)^h`. -/
def digitLabel (b h M n : ℕ) : Fin h → ZMod M := fun i => digitVec b h n i

/-- The carry into place `j`, as a function of the progression index `t`. -/
def radixCarry (b a d j t : ℕ) : ℕ := (a % b^j + t * (d % b^j)) / b^j

theorem quotient_on_AP {b : ℕ} (hb : 0 < b) (a d j t : ℕ) :
    (a+t*d)/b^j = a/b^j + t*(d/b^j) + radixCarry b a d j t := by
  let B := b^j
  have hB : 0 < B := pow_pos hb _
  have he : a+t*d = (a%B+t*(d%B)) + B*(a/B+t*(d/B)) := by
    calc a+t*d = (a%B+B*(a/B)) + t*(d%B+B*(d/B)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
         _ = _ := by ring
  change (a+t*d)/B = _
  rw [he,Nat.add_mul_div_left _ _ hB]
  simp [radixCarry,B,add_comm]

theorem radixCarry_le {b : ℕ} (hb : 0 < b) (a d j t : ℕ) : radixCarry b a d j t ≤ t := by
  let B := b^j
  have hB : 0 < B := pow_pos hb _
  apply Nat.le_of_lt_succ
  rw [radixCarry,Nat.div_lt_iff_lt_mul hB]
  calc a%B+t*(d%B) < B+t*(d%B) := Nat.add_lt_add_right (Nat.mod_lt _ hB) _
       _ ≤ B+t*B := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mod_lt _ hB).le) _
       _ = t.succ*B := by rw [Nat.succ_eq_add_one]; ring

theorem rawDigit_cast_eq (b n j : ℕ) : (rawDigit b n j : ℤ) = (n/b^j : ℕ) - (b:ℤ)*(n/b^(j+1) : ℕ) := by
  have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (n/b^j) b)
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at e
  push_cast at e; dsimp [rawDigit]; omega

theorem rawDigit_on_AP {b : ℕ} (hb : 0 < b) (a d j t : ℕ) :
    (rawDigit b (a+t*d) j : ℤ) = (rawDigit b a j : ℤ) + t * (rawDigit b d j : ℤ) +
      radixCarry b a d j t - (b:ℤ)*radixCarry b a d (j+1) t := by
  simp only [rawDigit_cast_eq, quotient_on_AP hb, Nat.cast_add, Nat.cast_mul]; ring

theorem digitLabel_on_AP {b : ℕ} (hb : 0 < b) (h M a d t : ℕ) (j : Fin h) :
    digitLabel b h M (a+t*d) j = digitLabel b h M a j + (t:ZMod M)*digitLabel b h M d j +
      (radixCarry b a d j t: ZMod M) - (b:ZMod M)*radixCarry b a d (j.val+1) t := by
  have e := congrArg (Int.cast : ℤ → ZMod M) (rawDigit_on_AP hb a d j t)
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,digitLabel,digitVec] using e

/-- Vanishing of two-by-two minors of digit increments between any pairs of colliding
labels (the two labels may be different). -/
theorem digitLabel_parallel (b h M k : ℕ) (hb : 0 < b) (hcop : b.Coprime M)
    (hM : 2*k^2 < M) (a d t u v w : ℕ) (ht : t<k) (hu : u<k) (hv : v<k) (hw : w<k)
    (e₁ : digitLabel b h M (a+t*d) = digitLabel b h M (a+u*d))
    (e₂ : digitLabel b h M (a+v*d) = digitLabel b h M (a+w*d)) :
    ∀ i : Fin h, ((t:ℤ)-u)*((digitVec b h (a+v*d) i:ℤ) - digitVec b h (a+w*d) i) =
      ((v:ℤ)-w)*((digitVec b h (a+t*d) i:ℤ) - digitVec b h (a+u*d) i) := by
  let c (j s : ℕ) : ℤ := radixCarry b a d j s
  let E (j : ℕ) := ((t:ℤ)-u)*(c j v-c j w) - ((v:ℤ)-w)*(c j t-c j u)
  have sm (j : ℕ) : |E j| < (M:ℤ) := by
    have hci (i : ℕ) (hi : i < k) : 0 ≤ c j i ∧ c j i ≤ k := ⟨by dsimp [c]; positivity,
      by dsimp [c]; exact_mod_cast (radixCarry_le hb a d j i).trans hi.le⟩
    have hca {i i' : ℕ} (hi : i < k) (hi' : i' < k) : |c j i-c j i'| ≤ k := by
      obtain ⟨_,_⟩ := hci _ hi; obtain ⟨_,_⟩ := hci _ hi'; rw [abs_le]; omega
    have hdif {i i' : ℕ} (hi : i < k) (hi' : i' < k) : |(i:ℤ)-i'| ≤ k := by rw [abs_le]; omega
    have h₁ := mul_le_mul (hdif ht hu) (hca hv hw) (abs_nonneg _) (by positivity : 0 ≤ (k:ℤ))
    have h₂ := mul_le_mul (hdif hv hw) (hca ht hu) (abs_nonneg _) (by positivity : 0 ≤ (k:ℤ))
    have ha := abs_sub_le (((t:ℤ)-u)*(c j v-c j w)) 0 (((v:ℤ)-w)*(c j t-c j u))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at ha
    have hm : 2*(k:ℤ)^2 < M := by exact_mod_cast hM
    dsimp [E]; nlinarith
  let D (j s : ℕ) : ℤ := rawDigit b (a+s*d) j
  have cross (j : ℕ) : ((t:ℤ)-u)*(D j v - D j w)-((v:ℤ)-w)*(D j t - D j u) = E j - b * E (j+1) := by
    dsimp only [E,c,D]; simp only [rawDigit_on_AP hb]; ring
  have erec (i : Fin h) : (E i.val : ZMod M) - (b:ZMod M)*(E (i.val+1):ZMod M) = 0 := by
    have z := congrArg (Int.cast : ℤ → ZMod M) (cross i.val)
    have e3 := congrFun e₁ i
    have e4 := congrFun e₂ i
    dsimp only [digitLabel,digitVec] at e3 e4
    simpa only [D,Int.cast_sub,Int.cast_mul,Int.cast_natCast,e3,e4,sub_self,mul_zero] using z.symm
  have allz (j : ℕ) (hj : j ≤ h) : E j = 0 := by
    induction j with
    | zero => simp [E,c,radixCarry]
    | succ i ih =>
      have ee := erec ⟨i,by omega⟩
      simp only [ih (by omega),Int.cast_zero,zero_sub,neg_eq_zero] at ee
      have ez : (E (i+1) : ZMod M) = 0 := (ZMod.isUnit_iff_coprime .. |>.mpr hcop).mul_left_cancel (by simpa using ee)
      exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ez) (sm _)
  intro i; apply sub_eq_zero.mp
  change _*(D i.val v-D i.val w) - _*(D i.val t-D i.val u) = 0
  simp only [cross,allz i.val i.isLt.le,allz (i.val+1) i.isLt,Int.mul_zero,sub_self]

/-- A length-`h` digit word encodes each natural below `b^h` uniquely. -/
theorem digitVec_injective {b h x y : ℕ} (hx : x < b^h) (hy : y < b^h)
    (e : digitVec b h x = digitVec b h y) : x=y := by
  have down (l : ℕ) (hl : l ≤ h) : x/b^(h-l) = y/b^(h-l) := by
    induction l with
    | zero => simp [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy]
    | succ l ih =>
      let n := h-(l+1)
      have hn : n < h := by dsimp [n]; omega
      have h1 := congrFun e ⟨n,hn⟩
      change (x/b^n)%b = (y/b^n)%b at h1
      have hh := ih (by omega)
      have e' : h-l=n+1 := by dsimp [n]; omega
      rw [e',pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hh
      calc x/b^n = (x/b^n)%b + b*(x/b^n/b) := (Nat.mod_add_div ..).symm
           _ = (y/b^n)%b + b*(y/b^n/b) := by rw [h1,hh]
           _ = _ := Nat.mod_add_div ..
  simpa using down h le_rfl

/-- A bounded common positive-curvature witness, usable for every progression whether
or not it has a repeated label.  In the injective case the parallelism condition is
vacuous away from the diagonal, so the all-ones vector suffices. -/
theorem exists_parallel_digit_slope (b h M k a d : ℕ) (hb : 0 < b) (hh : 0 < h) (hk : 0 < k)
    (hd : 0 < d) (hc : b.Coprime M) (hM : 2*k^2 < M)
    (box : ∀ t : Fin k, a+t.val*d < b^h) :
    ∃ g : ℕ, 0 < g ∧ g ≤ k ∧ ∃ V : Fin h → ℤ, (∃ i, V i ≠ 0) ∧ (∀ i, |V i| ≤ b) ∧
      ∀ t u : Fin k, digitLabel b h M (a+t.val*d) = digitLabel b h M (a+u.val*d) →
        ∀ i : Fin h, (g:ℤ)*((digitVec b h (a+t.val*d) i:ℤ)-digitVec b h (a+u.val*d) i) =
              ((t.val:ℤ)-u.val) * V i := by
  let L (t : Fin k) := digitLabel b h M (a+t.val*d)
  let X (t : Fin k) := digitVec b h (a+t.val*d)
  by_cases coll : ∃ u v : Fin k, u < v ∧ L v = L u
  · obtain ⟨u,v,huv,e⟩ := coll
    let g := v.val-u.val
    let V (i : Fin h) : ℤ := (X v i : ℤ) - X u i
    have huv' : u.val < v.val := huv
    have eg : (g:ℤ) = (v.val:ℤ)-u.val := Int.ofNat_sub huv'.le
    refine ⟨g, Nat.sub_pos_of_lt huv', (Nat.sub_le ..).trans v.isLt.le, V, ?_, ?_, ?_⟩
    · by_contra! he
      have eqX : X v = X u := by
        funext i
        have hVi : (X v i : ℤ) - X u i = 0 := he i
        exact_mod_cast sub_eq_zero.mp hVi
      have hn := digitVec_injective (box v) (box u) eqX
      have hvu := Nat.mul_right_cancel hd (Nat.add_left_cancel hn)
      omega
    · intro i; change |(rawDigit b (a+v.val*d) i.val:ℤ)-rawDigit b (a+u.val*d) i.val| ≤ b
      have hv := Nat.mod_lt ((a+v.val*d)/b^i.val) hb
      have hu := Nat.mod_lt ((a+u.val*d)/b^i.val) hb
      rw [abs_le]; dsimp only [rawDigit]; omega
    · intro t w e' i
      rw [eg]
      exact digitLabel_parallel b h M k hb hc hM a d v.val u.val t.val w.val v.isLt u.isLt t.isLt w.isLt e e' i
  · refine ⟨1, by decide, hk, fun _ => 1, ⟨⟨0,hh⟩, by norm_num⟩, fun _ => by simpa using (show 1 ≤ b by omega), ?_⟩
    intro t u e i
    have etu : t = u := by
      rcases lt_trichotomy t u with lt|eq|gt
      · exact False.elim (coll ⟨t,u,lt,e.symm⟩)
      · exact eq
      · exact False.elim (coll ⟨u,t,gt,e⟩)
    subst u; simp

end Erdos138.LF
