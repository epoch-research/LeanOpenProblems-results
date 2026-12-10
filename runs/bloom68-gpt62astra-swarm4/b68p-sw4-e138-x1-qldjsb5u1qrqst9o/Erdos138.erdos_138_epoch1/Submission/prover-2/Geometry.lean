import Submission.Shapes

/-! Carry-free comparison and common row geometry for the AP138 digit palette. -/
namespace AP138
namespace Geometry

open Finset

def ev {m : ℕ} (B : ℕ) (x : Fin m → ℤ) : ℤ := ∑ i, (B : ℤ)^i.val * x i

theorem ev_succ {B m : ℕ} (x : Fin (m+1) → ℤ) :
    ev B x = x 0 + B * ev B (fun i => x i.succ) := by
  rw [ev, Fin.sum_univ_succ, ev, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ']
  ac_rfl

theorem noCarry {m B : ℕ} (hB : 0<B) (x : Fin m → ℤ)
    (hx : ∀ i, |x i| < B) (he : ev B x = 0) : ∀ i, x i=0 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    rw [ev_succ] at he
    have h0 : x 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-ev B (fun i => x i.succ),by linarith⟩ (hx 0)
    rw [h0, zero_add] at he
    have ht := ih (fun i => x i.succ) (fun i => hx i.succ)
      ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast hB.ne'))
    exact Fin.cases h0 ht

theorem digits_ev_aux (B n m : ℕ) :
    (∑ i : Fin m, B^i.val * dig B n i.val) + B^m * (n / B^m) = n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h := Nat.mod_add_div (n/B^m) B
    change (∑ i : Fin m, B^i.val * dig B n i.val) + B^m * ((n/B^m)%B) + B^(m+1)*(n/B^(m+1))=n
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    nlinarith only [ih, congrArg (B^m * ·) h]

theorem digits_ev {B n m : ℕ} (hn : n<B^m) :
    ev B (fun i : Fin m => (dig B n i.val : ℤ)) = n := by
  have h : (∑ i : Fin m, B^i.val * dig B n i.val) = n := by
    simpa [Nat.div_eq_of_lt hn] using digits_ev_aux B n m
  simp only [ev]
  exact_mod_cast h

theorem dig_lt {B : ℕ} (hB : 0<B) (n i : ℕ) : dig B n i < B := Nat.mod_lt _ hB

theorem tag_quot {R U m n : ℕ} [NeZero R] (hU : 0<U) (i : Fin m) :
    (tag R U m n i).val = dig (R*U) n i / U := by
  apply Nat.mod_eq_of_lt
  exact (Nat.div_lt_iff_lt_mul hU).2 (dig_lt (Nat.mul_pos (NeZero.pos R) hU) ..)

theorem tag_bounds {R U m n : ℕ} [NeZero R] (hU : 0<U) (i : Fin m) :
    (tag R U m n i).val * U ≤ dig (R*U) n i ∧
    dig (R*U) n i < ((tag R U m n i).val+1)*U := by
  rw [tag_quot hU]
  exact ⟨Nat.div_mul_le_self .., (Nat.div_lt_iff_lt_mul hU).1 (Nat.lt_succ_self _)⟩

theorem diff_small {R U m n n' : ℕ} [NeZero R] (hU : 0<U) (hz : tag R U m n = tag R U m n')
    (i : Fin m) : |(dig (R*U) n i : ℤ) - dig (R*U) n' i| < U := by
  have h := tag_bounds (R:=R) (n:=n) hU i
  rw [hz] at h
  have h' := tag_bounds (R:=R) (n:=n') hU i
  simp only [Nat.add_mul, one_mul] at h h'
  rw [abs_lt]; omega

/-- Pair comparison abstracted from AP endpoints. -/
theorem cross {B k U m h h' : ℕ} (hU : 0<U) (hBU : 2*k*U ≤ B)
    (hh : h<k) (hh' : h'<k) (f g : Fin m → ℤ)
    (hf : ∀ i, |f i| < U) (hg : ∀ i, |g i| < U)
    (he : h' * ev B f = h * ev B g) : ∀ i, h' * f i = h * g i := by
  have hB : 0<B := lt_of_lt_of_le (Nat.mul_pos (by omega) hU) hBU
  have small (i : Fin m) : |(h':ℤ)*f i - (h:ℤ)*g i| < B := by
    have h1 := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (show (h':ℤ) < k by exact_mod_cast hh') (le_of_lt (hf i)) (by positivity) (by exact_mod_cast hU : (0:ℤ)<U)
    have h2 := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (show (h:ℤ) < k by exact_mod_cast hh) (le_of_lt (hg i)) (by positivity) (by exact_mod_cast hU : (0:ℤ)<U)
    have ha := abs_sub ((h':ℤ)*f i) ((h:ℤ)*g i)
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(h':ℤ)),abs_of_nonneg (by positivity : 0≤(h:ℤ))] at ha
    have hb : (2:ℤ)*k*U≤B := by exact_mod_cast hBU
    linarith
  have zero : ev B (fun i => (h':ℤ)*f i - (h:ℤ)*g i) = 0 := by
    simpa [ev, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm] using sub_eq_zero.mpr he
  exact fun i => sub_eq_zero.mp (noCarry hB _ small zero i)

/-- Integral generator of the lattice on a rational one-dimensional direction. -/
theorem primitive {m h : ℕ} (hh : 0 < h) (f : Fin m → ℤ) :
    ∃ (q : ℕ) (w : Fin m → ℤ), 0 < q ∧ q ≤ h ∧ (∀ i, h * w i = q * f i) ∧
      ∀ (l : ℕ) (g : Fin m → ℤ), (∀ i, h * g i = l * f i) →
        ∃ j : ℕ, l=q*j ∧ ∀ i, g i = j * w i := by
  classical
  let P (l : ℕ) := 0<l ∧ ∀ i, (h:ℤ) ∣ l*f i
  have ph : P h := ⟨hh, fun i => dvd_mul_right ..⟩
  have ex : ∃ l, P l := ⟨h,ph⟩
  let q := Nat.find ex
  have hq : P q := Nat.find_spec ex
  let w (i : Fin m) := ((q:ℤ)*f i)/h
  have hw (i : Fin m) : h*w i = q*f i := by
    rw [mul_comm]; exact Int.ediv_mul_cancel (hq.2 i)
  refine ⟨q,w,hq.1,Nat.find_min' ex ph, hw, ?_⟩
  intro l g hg
  have rem := Nat.mod_add_div l q
  have remZ : ((l%q:ℕ):ℤ) + (q:ℤ)*((l/q:ℕ):ℤ) = l := by exact_mod_cast rem
  have rem0 : l%q=0 := by
    by_contra hr
    apply Nat.find_min ex (Nat.mod_lt l hq.1)
    refine ⟨Nat.pos_of_ne_zero hr, fun i => ⟨g i - (l/q:ℕ)*w i,?_⟩⟩
    linear_combination (f i)*remZ - hg i + ((l/q:ℕ):ℤ)*hw i
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero rem0
  refine ⟨j,hj,fun i => ?_⟩
  apply mul_left_cancel₀ (by exact_mod_cast hh.ne' : (h:ℤ)≠0)
  rw [hg,hj,Nat.cast_mul]
  linear_combination -(j:ℤ)*hw i

def xat (B m a d : ℕ) {k : ℕ} (t : Fin k) (i : Fin m) : ℤ := dig B (a+t.val*d) i

theorem xat_ev {B m a d k : ℕ} (ha : a+(k-1)*d<B^m) (t : Fin k) :
    ev B (xat B m a d t) = (a:ℤ) + t.val*d := by
  have := digits_ev (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : t.val≤k-1)) a) ha)
  change ev B (fun i : Fin m => (dig B (a+t.val*d) i.val : ℤ)) = _
  simpa using this

theorem ev_diff {B m : ℕ} (f g : Fin m → ℤ) :
    ev B (fun i => f i - g i) = ev B f - ev B g := by simp [ev, mul_sub, Finset.sum_sub_distrib]

theorem repeat_ev {B m a d k : ℕ} (ha : a+(k-1)*d<B^m) {t u : Fin k} (h : t≤u) :
    ev B (fun i => xat B m a d u i - xat B m a d t i) = (u.val-t.val : ℕ)* (d:ℤ) := by
  rw [ev_diff,xat_ev ha,xat_ev ha,Nat.cast_sub (show t.val≤u.val from h)]; ring

theorem compare_pairs {k R U m a d : ℕ} [NeZero R] (hU : 0<U) (hR : 2*k≤R)
    (ha : a+(k-1)*d<(R*U)^m) {t u v l : Fin k} (htu : t≤u) (hvl : v≤l)
    (hu : tagWord k R U m a d u = tagWord k R U m a d t)
    (hl : tagWord k R U m a d l = tagWord k R U m a d v) :
    ∀ i : Fin m, ((l.val-v.val:ℕ):ℤ)*(xat (R*U) m a d u i-xat (R*U) m a d t i)=
      ((u.val-t.val:ℕ):ℤ)*(xat (R*U) m a d l i-xat (R*U) m a d v i) := by
  apply cross hU (Nat.mul_le_mul_right U hR) (by omega) (by omega)
  · exact diff_small hU hu
  · exact diff_small hU hl
  · rw [repeat_ev ha htu,repeat_ev ha hvl]; ring


theorem ev_smul {B m : ℕ} (j : ℤ) (f : Fin m → ℤ) :
    ev B (fun i => j * f i) = j * ev B f := by simp [ev,Finset.mul_sum,mul_left_comm]

theorem ev_translate {B m : ℕ} (f w : Fin m → ℤ) (j : ℤ) :
    ev B (fun i => f i + j*w i) = ev B f + j*ev B w := by
  simp [ev,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

theorem stride {k R U m a d : ℕ} [NeZero R] (hU : 0<U) (hR : 2*k≤R)
    (ha : a+(k-1)*d<(R*U)^m) {t u : Fin k} (htu : t<u)
    (hz : tagWord k R U m a d u = tagWord k R U m a d t) :
    ∃ (q : ℕ) (w : Fin m → ℤ), 0<q ∧ (∀ i, |w i| < U) ∧ ev (R*U) w = q*(d:ℤ) ∧
      ∀ {s l : Fin k}, s≤l → tagWord k R U m a d l = tagWord k R U m a d s →
        ∃ j : ℕ, l.val=s.val+q*j ∧ ∀ i,
          xat (R*U) m a d l i = xat (R*U) m a d s i + j*w i := by
  let h := u.val-t.val
  have hh : 0<h := Nat.sub_pos_of_lt (Fin.lt_def.1 htu)
  let f (i : Fin m) := xat (R*U) m a d u i - xat (R*U) m a d t i
  obtain ⟨q,w,hq,hqh,hw,hl⟩ := primitive hh f
  have hsmall (i : Fin m) : |w i| < U := by
    have hf : |f i| < U := diff_small hU hz i
    have he := congrArg abs (hw i)
    simp only [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤h),
      abs_of_nonneg (by positivity : (0:ℤ)≤q)] at he
    have hm := mul_le_mul_of_nonneg_right (show (q:ℤ) ≤ h by exact_mod_cast hqh) (abs_nonneg (f i))
    exact ((le_of_mul_le_mul_left (he.trans_le hm) (by exact_mod_cast hh : (0:ℤ)<h))).trans_lt hf
  have hev : ev (R*U) w = q*(d:ℤ) := by
    have hlift := congrArg (ev (R*U)) (funext hw)
    change ev (R*U) (fun i => (h:ℤ)*w i) = ev (R*U) (fun i => (q:ℤ)*f i) at hlift
    rw [ev_smul,ev_smul, show ev (R*U) f=h*(d:ℤ) from repeat_ev ha htu.le] at hlift
    exact mul_left_cancel₀ (by exact_mod_cast hh.ne' : (h:ℤ)≠0) (by rw [hlift]; ring)
  refine ⟨q,w,hq,hsmall,hev,?_⟩
  intro s l hsl hls
  have ce := compare_pairs hU hR ha htu.le hsl hz hls
  obtain ⟨j,hj,hx⟩ := hl _ _ (fun i => (ce i).symm)
  refine ⟨j,by have := Fin.le_iff_val_le_val.1 hsl; omega,?_⟩
  intro i
  have := hx i
  linarith

def sqNorm {m : ℕ} (w : Fin m → ℤ) : ℕ := ∑ i, (w i).natAbs^2

theorem sqNorm_int {m : ℕ} (w : Fin m → ℤ) : (sqNorm w : ℤ) = ∑ i, (w i)^2 := by
  simp [sqNorm, Nat.cast_sum]

theorem sqNorm_lt {B m : ℕ} (w : Fin m → ℤ) (hbnd : ∀ i, |w i| ≤ B) :
    sqNorm w < 1+m*B^2 := by
  have hbnd' (i : Fin m) : (w i).natAbs ≤ B := by
    exact_mod_cast (by simpa only [Int.natCast_natAbs] using hbnd i : ((w i).natAbs:ℤ) ≤ (B:ℤ))
  have := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) _ => Nat.pow_le_pow_left (hbnd' i) 2)
  simpa [sqNorm, Nat.lt_one_add_iff] using this

theorem square_row {m : ℕ} (x w : Fin m → ℤ) (j : ℕ) :
    ∑ i, (x i+(j:ℤ)*w i)^2 = polyVal (∑ i,(x i)^2) (∑ i,2*x i*w i) (sqNorm w) j := by
  simp only [polyVal,sqNorm_int,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem energy_int {B m a d k : ℕ} (t : Fin k) :
    ((eWord k B m a d t):ℤ) = ∑ i, (xat B m a d t i)^2 := by simp [eWord,energy,xat]


theorem x_bounds {R U k m a d : ℕ} [NeZero R] (hU : 0<U)
    {t : Fin k} {z : Fin m → Fin R} (hz : tagWord k R U m a d t=z) (i : Fin m) :
    (z i).val* (U:ℤ) ≤ xat (R*U) m a d t i ∧ xat (R*U) m a d t i < ((z i).val+1)*(U:ℤ) := by
  have h := tag_bounds (R:=R) (n:=a+t.val*d) hU i
  change tag R U m (a + t.val*d) = z at hz
  rw [hz] at h
  unfold xat; exact_mod_cast h

theorem inBox {R U k m a d : ℕ} [NeZero R] (hU : 0<U) (ha : a+(k-1)*d<(R*U)^m)
    {t : Fin k} {z : Fin m → Fin R} (y : Fin m → ℤ)
    (hy : ∀ i, (z i).val* (U:ℤ) ≤ y i ∧ y i < ((z i).val+1)*(U:ℤ))
    (he : ev (R*U) y = a+t.val*(d:ℤ)) :
    tagWord k R U m a d t = z ∧ xat (R*U) m a d t = y := by
  let B := R*U
  have hB : 0<B := Nat.mul_pos (NeZero.pos R) hU
  have heq : xat B m a d t = y := by
    apply funext
    have hdif : ev B (fun i => xat B m a d t i-y i)=0 := by rw [ev_diff,xat_ev ha,he]; ring
    apply fun i => sub_eq_zero.mp (noCarry hB _ ?_ hdif i)
    intro i
    have h1 : 0 ≤ xat B m a d t i := by unfold xat; positivity
    have h2 : xat B m a d t i < (B:ℤ) := by unfold xat; exact_mod_cast dig_lt hB (a+t.val*d) i.val
    have h3 := hy i
    have h4 : ((z i).val+1)*(U:ℤ) ≤ B := by
      exact_mod_cast Nat.mul_le_mul_right U (z i).isLt
    have : 0≤(z i).val*(U:ℤ) := by positivity
    rw [abs_lt]; omega
  refine ⟨?_,heq⟩
  funext i; apply Fin.ext
  change (tag R U m (a+t.val*d) i).val=_
  rw [tag_quot hU]
  apply Nat.div_eq_of_lt_le
  · have := (hy i).1; rw [← heq] at this; unfold xat B at this; exact_mod_cast this
  · have := (hy i).2; rw [← heq] at this; unfold xat B at this; exact_mod_cast this

theorem affine_bounds {l u x w : ℤ} {j J : ℕ} (hj : j≤J) (hx : l≤x ∧ x<u)
    (hy : l≤x+(J:ℤ)*w ∧ x+(J:ℤ)*w<u) : l≤x+(j:ℤ)*w ∧ x+(j:ℤ)*w<u := by
  have h : (j:ℤ)≤J := by exact_mod_cast hj
  by_cases hw : 0≤w
  · have h1 := mul_le_mul_of_nonneg_right h hw
    have h2 := mul_nonneg (Int.natCast_nonneg j) hw
    omega
  · have h1 := mul_le_mul_of_nonpos_right h (le_of_lt (lt_of_not_ge hw))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg j) (le_of_lt (lt_of_not_ge hw))
    omega

/-- A bijection indexed by its actual cardinality can be used as a `PolyRow`. -/
theorem viaEnum {Z : Type*} {k n : ℕ} {w : Fin k → Z} {e : Fin k → ℕ} {z : Z} {D : ℕ}
    (A V : ℤ) (idx : Fin n ≃ ↥(row w z))
    (he : ∀ j, (e (idx j).val : ℤ)=polyVal A V D j.val) : PolyRow w e z D := by
  have hc : n=(row w z).card := by simpa using Fintype.card_congr idx
  subst n
  exact ⟨A,V,idx,he⟩

theorem smallRow {Z : Type*} {k : ℕ} {w : Fin k → Z} {e : Fin k → ℕ} {z : Z} (D : ℕ)
    (h : (row w z).card ≤ 1) : PolyRow w e z D := by
  classical
  let s := row w z
  let idx := s.equivFin.symm
  refine ⟨∑ t∈s, (e t:ℤ),0,idx,?_⟩
  intro j
  have hj : j.val=0 := by have := j.isLt; omega
  rw [polyVal,hj]; simp only [Nat.cast_zero, mul_zero, zero_pow (by decide : 2≠0), add_zero]
  have hs : s={(idx j).val} := Finset.ext (fun t => by
    simp only [Finset.mem_singleton]; constructor
    · intro ht; exact Finset.card_le_one.mp h t ht _ (idx j).property
    · rintro rfl; exact (idx j).property)
  simp [hs]


theorem makeRow {R U k m a d q : ℕ} [NeZero R] (hU : 0<U) (ha : a+(k-1)*d<(R*U)^m)
    (w : Fin m → ℤ) (hq : 0<q) (hev : ev (R*U) w=q*(d:ℤ))
    (hlat : ∀ {s l : Fin k}, s≤l → tagWord k R U m a d l=tagWord k R U m a d s →
      ∃ j : ℕ, l.val=s.val+q*j ∧ ∀ i, xat (R*U) m a d l i=xat (R*U) m a d s i+j*w i)
    (z : Fin m → Fin R) : PolyRow (tagWord k R U m a d) (eWord k (R*U) m a d) z (sqNorm w) := by
  classical
  let B := R*U
  let s := row (tagWord k R U m a d) z
  by_cases hs : s.Nonempty
  swap
  · apply smallRow
    have hc : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change s.card≤1; simp [hc]
  let lo := s.min' hs
  let hi := s.max' hs
  have mlo : lo∈s := s.min'_mem hs
  have mhi : hi∈s := s.max'_mem hs
  have zlo := mem_row.1 mlo
  have zhi := mem_row.1 mhi
  obtain ⟨J,hJ,hx⟩ := hlat (s.min'_le hi mhi : lo≤hi) (zhi.trans zlo.symm)
  let tj (j : Fin (J+1)) : Fin k := ⟨lo.val+q*j.val,by
    have hh := hi.isLt
    have hy := Nat.mul_le_mul_left q (by omega : j.val≤J)
    omega⟩
  have hfill (j : Fin (J+1)) : tj j ∈ s ∧ xat B m a d (tj j)=fun i => xat B m a d lo i+j.val*w i := by
    apply And.imp_left mem_row.2
    apply inBox hU ha
    · intro i
      apply affine_bounds (by omega : j.val≤J) (x_bounds hU zlo i)
      simpa only [hx i] using x_bounds hU zhi i
    · rw [ev_translate,xat_ev ha,hev]
      change _= (a:ℤ)+(↑(lo.val+q*j.val):ℤ)*↑d
      push_cast; ring
  let toRow (j : Fin (J+1)) : ↥s := ⟨tj j,(hfill j).1⟩
  have hinj : Function.Injective toRow := by
    intro i j he
    have h1 := congrArg (fun t : ↥s => t.val.val) he
    change lo.val+q*i.val=lo.val+q*j.val at h1
    exact Fin.ext (Nat.mul_left_cancel hq (Nat.add_left_cancel h1))
  have hsurj : Function.Surjective toRow := by
    intro t
    obtain ⟨j,hj,_⟩ := hlat (s.min'_le t.val t.property : lo≤t.val) ((mem_row.1 t.property).trans zlo.symm)
    have hh := Fin.le_iff_val_le_val.1 (s.le_max' t.val t.property : t.val≤hi)
    have hjle : q*j≤q*J := by omega
    let j' : Fin (J+1) := ⟨j, Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left hjle hq)⟩
    exact ⟨j',Subtype.ext (Fin.ext hj.symm)⟩
  let idx := Equiv.ofBijective toRow ⟨hinj,hsurj⟩
  apply viaEnum (∑ i,(xat B m a d lo i)^2) (∑ i,2*xat B m a d lo i*w i) idx
  intro j
  change (eWord k B m a d (tj j):ℤ)=_
  rw [energy_int,(hfill j).2]
  exact square_row _ _ _

end Geometry

open AP138.Geometry in
/-- A common positive leading coefficient governs the successive energy lists
across all repeated tags of a fixed arithmetic progression. -/
theorem ap_geometry (k R U m a d : ℕ) [NeZero R] (hk : 2 ≤ k) (hR : 2*k ≤ R)
    (hU : 0<U) (hd : 0<d) (ha : a+(k-1)*d < (R*U)^m) :
    ∃ D : ℕ, 0<D ∧ D<1+m*(R*U)^2 ∧ ∀ z,
      PolyRow (tagWord k R U m a d) (eWord k (R*U) m a d) z D := by
  classical
  let B := R*U
  have hB : 0<B := Nat.mul_pos (NeZero.pos R) hU
  by_cases hr : ∃ t u : Fin k, t<u ∧ tagWord k R U m a d u=tagWord k R U m a d t
  · obtain ⟨t,u,htu,hz⟩ := hr
    obtain ⟨q,w,hq,hw,he,hl⟩ := stride hU hR ha htu hz
    have hsome : ∃ i, w i ≠ 0 := by
      by_contra! h
      have he0 : ev B w=0 := by simp [ev,h]
      have hzero : (q:ℤ)*d=0 := he.symm.trans he0
      exact (by positivity : 0<(q:ℤ)*d).ne' hzero
    have hD : 0<sqNorm w := by
      obtain ⟨i,hi⟩ := hsome
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨i,Finset.mem_univ _, pow_pos (Nat.pos_of_ne_zero (fun hz => hi (Int.natAbs_eq_zero.mp hz))) 2⟩
    have hUB : U≤B := (by simpa [B] using Nat.mul_le_mul_right U (NeZero.pos R))
    exact ⟨_,hD,sqNorm_lt w (fun i => (le_of_lt (hw i)).trans (by exact_mod_cast hUB)),makeRow hU ha w hq he hl⟩
  · have hm : m≠0 := by
      intro hm; subst m; simp only [pow_zero] at ha
      have : 0 < (k-1)*d := Nat.mul_pos (by omega) hd
      omega
    refine ⟨1,by decide, by change 1 < 1+m*B^2; have := Nat.mul_pos (Nat.pos_of_ne_zero hm) (pow_pos hB 2); omega, fun z => smallRow 1 ?_⟩
    apply Finset.card_le_one.2
    intro t ht u hu
    have he := (mem_row.1 ht).trans (mem_row.1 hu).symm
    rcases lt_trichotomy t u with h|h|h
    · exact (hr ⟨t,u,h,he.symm⟩).elim
    · exact h
    · exact (hr ⟨u,t,h,he⟩).elim

#print axioms ap_geometry
end AP138
