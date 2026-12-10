import Submission.ECommon
import Submission.EDigDefs
import Submission.EDigRatio
import Submission.EDigStride
import Submission.EDigQuad
import Submission.ECarryCount
import Submission.EDigCountAux
import Submission.EDigSize

/-! Digit profiles for progressions. -/
namespace E138
namespace Dig
open Finset

private theorem L_lt_ub (B m k n : ℕ) (hB : 0 < B) : L B m k n < ub B m k := by
  rw [ub, Nat.lt_succ_iff, L]
  calc
    _  ≤  ∑ _i : Fin m, radix k ^ m * B := by
      apply sum_le_sum
      intro i _
      apply Nat.mul_le_mul
      · apply Nat.pow_le_pow_right (by simp [radix]) i.isLt.le
      · exact le_of_lt (Nat.mod_lt _ hB)
    _ = _ := by simp [mul_assoc]

private def label (B m k : ℕ) (hB : 0 < B) (n : ℕ) : Fin (ub B m k) :=
  ⟨L B m k n, L_lt_ub _ _ _ _ hB⟩

private theorem value_lt' {N k : ℕ} (e : Edge N k) (t : Fin k) : value e t < N := by
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : t.val  ≤  k-1)) _) e.property.2

private theorem q_bound' (B m k n : ℕ) (hB : 0 < B) : Q B m n  ≤  quadBound B m k := by
  have H (i : Fin m) : dig B i.val n  ≤  B+1 := (Nat.mod_lt _ hB).le.trans (by omega)
  calc
    _  ≤  ∑ _i : Fin m, (B+1)^2 := by apply sum_le_sum; intro i _; exact Nat.pow_le_pow_left (H i) _
    _ = m*(B+1)^2 := by simp
    _  ≤  ((m+1)*(k+1)^4) * (B+1)^4 := by
      gcongr
      · calc m  ≤  m+1 := by omega
             _  ≤  _ := Nat.le_mul_of_pos_right _ (by positivity)
      all_goals norm_num

private theorem quadratic_profile {B m k : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hBR : radix k < B)
    (edge : Edge (B^m) k) : ∃ A : ℕ, 0 < A ∧ A  ≤  quadBound B m k ∧
      ∀ y, QuadraticFiber ((label B m k (by simp [radix] at hBR; omega)) ∘ value edge)
        ((Q B m) ∘ value edge) A y := by
  classical
  have hB : 0 < B := by have := hBR; simp [radix] at this; omega
  let ww := label B m k hB ∘ value edge
  let w : Fin k → ℕ := fun t => L B m k (value edge t)
  let z := Q B m ∘ value edge
  have hL {t u : Fin k} : ww t = ww u ↔ w t = w u := Fin.ext_iff
  by_cases hinj : Function.Injective w
  · refine ⟨1, by omega, Nat.succ_le_of_lt (by unfold quadBound; positivity), fun y => ?_⟩
    apply quadraticFiber_subsingleton
    refine Finset.card_le_one.mpr (fun u hu v hv => ?_)
    apply hinj (hL.mp ?_)
    exact ((mem_fiber _ _ _).mp hu).trans ((mem_fiber _ _ _).mp hv).symm
  obtain ⟨r,s,hrs,hrw⟩ : ∃ r s : Fin k, r < s ∧ w r = w s := by
    simp only [Function.Injective, not_forall, exists_prop] at hinj
    obtain ⟨r,s,hw,hrn⟩ := hinj
    rcases lt_or_gt_of_ne hrn with h | h
    · exact ⟨r,s,h,hw⟩
    · exact ⟨s,r,h,hw.symm⟩
  let a := edge.val.1.val
  let d := edge.val.2.val
  let C (j : Fin m) (t : Fin k) := car B (j.val+1) a d t.val
  have hC : ∀j t, C j t  ≤  k := fun j t => (car_le_t hB).trans t.isLt.le
  let F (t : Fin k) : ℤ := ∑ j : Fin m, (radix k : ℤ)^j.val * C j t
  have hw (t : Fin k) : (w t : ℤ) = L B m k a + (t.val:ℤ)*L B m k d + ((radix k:ℤ)-B) * F t :=
    label_eq hB (value_lt' edge t)
  let n : ℕ := s.val-r.val
  have hn : 0 < n := by dsimp [n]; omega
  have hn' : (n:ℤ) = (s.val:ℤ)-r.val := by rw [Nat.cast_sub hrs.le]
  have eq_iff (t u : Fin k) : w t = w u ↔
      ∀i, (n:ℤ)*((C i u:ℤ)-C i t)=((u.val:ℤ)-t.val)*((C i s:ℤ)-C i r) := by
    constructor
    · intro hu i
      rw [hn']
      exact carry_proportional w C _ _ rfl hBR hC hw hu hrw i
    · intro h
      have hdif : (n:ℤ)*(F u-F t) = ((u.val:ℤ)-t.val)*(F s-F r) := by
        simp only [F, ← Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        funext j
        have hq := h j
        linear_combination ((radix k:ℤ)^j.val)*hq
      have htw : (n:ℤ)*((w u:ℤ)-w t) = ((u.val:ℤ)-t.val)*((w s:ℤ)-w r) := by
        rw [hw u,hw t,hw s,hw r,hn']
        rw [hn'] at hdif
        linear_combination ((radix k:ℤ)-B)*hdif
      rw [hrw, sub_self, mul_zero] at htw
      rcases mul_eq_zero.mp htw with hzero | hzero
      · exact False.elim ((by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0) hzero)
      · exact_mod_cast (sub_eq_zero.mp hzero).symm
  obtain ⟨h, hh, hhk, ⟨u,hu⟩, hdv, hcx⟩ := Erdos138.floorCarry_stride w C (fun i => a % B^(i.val+1))
    (fun i => d % B^(i.val+1)) (fun i => B^(i.val+1)) (by intro; positivity)
    (fun _ _ => rfl) r s hrs hrw eq_iff
  let x (i : Fin m) (j : Fin k) := dig B i.val (value edge j)
  -- A shared slope in every digit is obtained by combining the carry slopes.
  let U (i : ℕ) : ℤ := if hj : 0 < i ∧ i  ≤  m then u ⟨i-1, by omega⟩ else 0
  have hUC (i : ℕ) (hi : i  ≤  m) :
      (n:ℤ)*U i = (h:ℤ)*((car B i a d s.val :ℤ)- car B i a d r.val) := by
    cases i with
    | zero => simp [U,car]
    | succ i => simpa [U,hi,C] using hu ⟨i,by omega⟩
  let V (i : Fin m) : ℤ := (h:ℤ)*dig B i.val d + U i.val - B*U (i.val+1)
  have hV0 (i : Fin m) : (n:ℤ)*V i = (h:ℤ)*((x i s:ℤ)-x i r) := by
    dsimp only [V,x,value]
    change _ = (h:ℤ)*((dig B i.val (a+s.val*d):ℤ)-dig B i.val (a+r.val*d))
    rw [dig_add_mul hB,dig_add_mul hB]
    have h₁ := hUC i.val i.isLt.le
    have h₂ := hUC (i.val+1) i.isLt
    linear_combination h₁ - (B:ℤ)*h₂ + (h:ℤ)*dig B i.val d*hn'
  have hPC (i : ℕ) (hi : i  ≤  m) {t b : Fin k} (hw : w t = w b) :
      (n:ℤ)*((car B i a d b.val :ℤ)-car B i a d t.val) =
      ((b.val:ℤ)-t.val)*((car B i a d s.val :ℤ)-car B i a d r.val) := by
    cases i with
    | zero => simp [car]
    | succ i => exact (eq_iff t b).mp hw ⟨i,by omega⟩
  have hV (t b : Fin k) (htb : w t = w b) (i : Fin m) :
      (h:ℤ)*((x i b:ℤ)-x i t) = ((b.val:ℤ)-t.val)*V i := by
    have hX : (n:ℤ)*((x i b:ℤ)-x i t) = ((b.val:ℤ)-t.val)*((x i s:ℤ)-x i r) := by
      change (n:ℤ)*((dig B i.val (a+b.val*d):ℤ)-dig B i.val (a+t.val*d)) =
        ((b.val:ℤ)-t.val)*((dig B i.val (a+s.val*d):ℤ)-dig B i.val (a+r.val*d))
      rw [dig_add_mul hB,dig_add_mul hB,dig_add_mul hB,dig_add_mul hB]
      linear_combination hPC i.val i.isLt.le htb - (B:ℤ)*hPC (i.val+1) i.isLt htb +
        ((b.val:ℤ)-t.val)*dig B i.val d*hn'
    apply (mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0))
    linear_combination (h:ℤ)*hX - ((b.val:ℤ)-t.val)*hV0 i
  let A := (∑ i, (V i)^2).toNat
  have hA0 : (0:ℤ)  ≤  ∑ i, (V i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : (A:ℤ) = ∑ i, (V i)^2 := Int.toNat_of_nonneg hA0
  have hApos : 0<A := by
    by_contra! h0
    have hz : (∑ i, (V i)^2 : ℤ) = 0 := by omega
    have hvv : ∀i, V i = 0 := by
      have := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (V i)) |>.mp hz
      intro i
      simpa using (this i (mem_univ _))
    have he (i) : x i r = x i s := by
      have ht := hV0 i
      simp [hvv i, hh.ne'] at ht
      omega
    have hneq : value edge r ≠ value edge s := by
      apply ne_of_lt
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hrs edge.property.1) _
    apply hneq
    rw [←dig_sum_decode (value_lt' edge r), ←dig_sum_decode (value_lt' edge s)]
    exact Finset.sum_congr rfl fun i _ => congrArg (B^i.val * ·) (he i)
  have hAbd : A  ≤  quadBound B m k := by
    have hVb (i) : |V i|  ≤  (k:ℤ)*B := by
      have hid (t) : (x i t : ℤ) < (B:ℤ) := by exact_mod_cast (show x i t < B from Nat.mod_lt _ hB)
      have ht := congrArg abs (hV0 i)
      simp only [abs_mul, abs_of_nonneg (Int.natCast_nonneg n), abs_of_nonneg (Int.natCast_nonneg h)] at ht
      have hu' : |(x i s:ℤ)-x i r|  ≤  (B:ℤ) := abs_le.mpr ⟨by linarith [hid r,(Nat.cast_nonneg (x i s): (0:ℤ) ≤ _)], by linarith [hid s,(Nat.cast_nonneg (x i r): (0:ℤ) ≤ _)]⟩
      calc
        |V i|  ≤  (n:ℤ)*|V i| := by nth_rw 1 [←one_mul |V i|]; gcongr; exact_mod_cast hn
        _ = (h:ℤ)*|(x i s:ℤ)-x i r| := ht
        _  ≤  _ := by gcongr
    have hsbd : (∑ i, (V i)^2)  ≤  (m:ℤ)*((k:ℤ)*B)^2 := by
      calc _  ≤  ∑ _i : Fin m, ((k:ℤ)*B)^2 := Finset.sum_le_sum fun i _ => by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hVb i) 2
           _ = _ := by simp
    rw [←hA] at hsbd
    have hAbd' : A  ≤  m*(k*B)^2 := by exact_mod_cast hsbd
    calc _  ≤  m*(k*B)^2 := hAbd'
         _  ≤  _ := by
           unfold quadBound
           rw [mul_pow,←mul_assoc]
           gcongr <;> omega
  refine ⟨A,hApos,hAbd,quadraticFiber_of_affine hh ww z x V ?_ ?_ ?_ (fun _ => rfl)⟩
  · exact fun t u hu ht => hdv t u ht (hL.mp hu)
  · exact fun t u hu b htb hbu hd => hL.mpr (hcx t b u htb hbu (hL.mp hu) hd)
  · exact fun t u hu i => hV t u (hL.mp hu) i
end Dig

/-- The digit projection has few trajectories, and its fibers parametrize genuine
integral quadratics with a common positive leading coefficient along each progression. -/
theorem digit_data (B m k : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m) (hB : 8*k^2+1 < B) :
    ∃ (U : ℕ) (lab : ℕ → Fin U) (q : ℕ → ℕ) (As : Edge (B^m) k → ℕ)
        (S : Finset ((Fin k → Fin U) × ℕ)), S.card ≤ sigBound B m k ∧ ∀ e,
      let w := lab ∘ value e
      let z := q ∘ value e
      (w,As e) ∈ S ∧ 0 < As e ∧ As e ≤ quadBound B m k ∧
        (∀ i, z i ≤ quadBound B m k) ∧ ∀ y, QuadraticFiber w z (As e) y := by
  classical
  have hb : 0 < B := by omega
  let lab := Dig.label B m k hb
  let wd (e : Edge (B^m) k) := lab ∘ value e
  let ad (e : Edge (B^m) k) := lab e.val.1.val
  let dd (e : Edge (B^m) k) := lab e.val.2.val
  let c (e : Edge (B^m) k) (i : Fin m) (t : Fin k) :=
    Dig.car B (i.val+1) e.val.1.val e.val.2.val t.val
  have H := Dig.quadratic_profile (B := B) hk hm hB
  choose As hpos hbd hquad using H
  obtain ⟨C,hC,hcar⟩ := carry_patterns k hk
  have hc (e : Edge (B^m) k) (i : Fin m) : c e i ∈ C := by
    let P := B^(i.val+1)
    have hp : 0<P := pow_pos hb _
    exact hcar P (e.val.1.val % P) (e.val.2.val % P) hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  have hdet (e e' : Edge (B^m) k) (ha : ad e = ad e') (hd : dd e = dd e')
      (hc : c e = c e') : wd e = wd e' := by
    funext t
    have h₁ := Dig.label_eq (m := m) (k := k) hb (Dig.value_lt' e t)
    have h₂ := Dig.label_eq (m := m) (k := k) hb (Dig.value_lt' e' t)
    have aa : Dig.L B m k e.val.1.val = Dig.L B m k e'.val.1.val := Fin.ext_iff.mp ha
    have bb : Dig.L B m k e.val.2.val = Dig.L B m k e'.val.2.val := Fin.ext_iff.mp hd
    apply Fin.ext
    change Dig.L B m k (value e t) = Dig.L B m k (value e' t)
    suffices H : (Dig.L B m k (value e t) : ℤ) = Dig.L B m k (value e' t) by exact_mod_cast H
    unfold value
    rw [h₁,h₂,aa,bb]
    change _ + _ * (∑ i, (Dig.radix k : ℤ)^i.val * c e i t) = _ + _ * (∑ i, (Dig.radix k : ℤ)^i.val * c e' i t)
    rw [hc]
  obtain ⟨S,hS,hmem⟩ := profile_count_aux wd ad dd C c As hbd hc hdet
  refine ⟨Dig.ub B m k,lab,Dig.Q B m,As,S,hS.trans ?_,fun e => ?_⟩
  · exact Dig.sig_size hk hb (hC.trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · exact ⟨hmem e,hpos e,hbd e,fun _ => Dig.q_bound' _ _ _ _ hb,hquad e⟩
end E138
