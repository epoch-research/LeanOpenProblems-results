import Submission.Bezout

/-!
# Separation at infinity for varying gaps

To compare slopes `d/h` and `d'/g` use the common substitution `x=t^(-hg)`.
For gaps with `h<d`, the first correction to the normalized output to the
power `hg` does not depend on the choice of a branch at infinity.
-/
namespace Erdos478
noncomputable section
open Finset Matrix

lemma Deg.change {K : Type*} [Field K] {f : K → K} {n : ℕ} (hf : Deg f n) (g : ℕ) :
    Deg (fun t => f (t^g)) (n*g) := by
  obtain ⟨P,hP,e⟩ := hf
  exact ⟨P.comp (Polynomial.X ^ g),by rw [Polynomial.natDegree_comp,Polynomial.natDegree_X_pow];gcongr,
    fun t => by simp [Polynomial.eval_comp,e]⟩

namespace Shape
variable {K : Type*} [Field K] {a b : Shape} {D N : ℕ}

def order (a : Shape) := pole a.d a.h a.i a.k

def leading (a : Shape) := a.d^2 * a.k * (a.k-a.h)

def compatible (a b : Shape) : Prop :=
  a.order * b.h = b.order * a.h ∧ a.leading * b.h^2 = b.leading * a.h^2

def system (a b : Shape) (t : K) (u : K × K) : Prop :=
  fibre a.d a.h a.i (t^b.h) u.1 ∧ fibre b.d b.h b.i (t^a.h) u.2

def vectors (a b : Shape) (t : K) (u : K × K) (r : Fin a.h × Fin b.h) : K :=
  rise r.1 u.1 ((t^b.h)^a.d) * rise r.2 u.2 ((t^a.h)^b.d)

def V (a : Shape) (g : ℕ) (t v : K) := out a.d a.h a.i a.k (t^g) v

def W (a : Shape) (g : ℕ) (t v : K) :=
  outputCoeff a.d a.h a.i a.k (t^g) v * dq g ((a.V g t v)^a.h) 1 0

lemma out_w {t v : K} {g : ℕ} (ha : a.h ≤ a.d) (hf : fibre a.d a.h a.i (t^g) v) :
    a.V g t v ^ (a.h*g) - 1 = t^(a.h*g) * a.W g t v := by
  have h₁ : a.V g t v ^ a.h - 1 = t^(a.h*g)*outputCoeff a.d a.h a.i a.k (t^g) v := by
    unfold V
    rw [out_pow_eq ha hf,Nat.mul_comm a.h,pow_mul,add_comm,add_sub_cancel_right]
  rw [show a.V g t v ^ (a.h*g) = (a.V g t v ^ a.h)^g from pow_mul _ _ _,
    ← one_pow g (M := K)]
  rw [pow_sub,h₁,W,mul_assoc]

lemma lead_w {g : ℕ} (hg : 0 < g) (ha : a.ok D N) (hs : a.h < a.d) {v : K} (hv : v^a.h = 1) :
    ((a.order*g : ℕ) : K) * (((a.order*g : ℕ):K) + ((a.h*g : ℕ):K)) -
      2 * ((a.h*g : ℕ):K) * a.W g 0 v = ((a.leading*g^2 : ℕ) : K) := by
  have h₁ : a.h ≤ a.k := by
    have : D ≤ D^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    have := ha.2.1.trans ha.2.2.1
    have := ha.2.2.2.2.2
    omega
  have H := normCoeff_lead ha.1 hs.le a.i a.k hv
  simp only [normCoeff,correction,if_neg hs.ne',branchFactor,
    zero_pow (Nat.sub_pos_of_lt hs).ne',zero_mul,mul_zero,add_zero,sub_zero,mul_one] at H
  have hx : (out a.d a.h a.i a.k 0 v)^a.h = 1 := by
    rw [out_zero ha.1 hs.le,←pow_mul,Nat.mul_comm,pow_mul,hv,one_pow]
  simp only [W,V,zero_pow hg.ne',hx,dq_one,order,leading,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub h₁]
  linear_combination (g:K)^2 * H

def cmp (a b : Shape) (t : K) (u : K × K) :=
  if a.order*b.h = b.order*a.h then a.W b.h t u.1 - b.W a.h t u.2
  else t^(b.order*a.h - a.order*b.h) * a.V b.h t u.1 -
       t^(a.order*b.h - b.order*a.h) * b.V a.h t u.2

lemma cmp_zero {t v w r : K} (ht : t ≠ 0) (ha : a.h ≤ a.d) (hb : b.h ≤ b.d)
    (hf : system a b t (v,w)) (hx : a.V b.h t v = t^(a.order*b.h) * r)
    (hy : b.V a.h t w = t^(b.order*a.h) * r) : cmp a b t (v,w) = 0 := by
  unfold cmp
  split
  · next he =>
      have hi := out_w ha hf.1
      have hj := out_w hb hf.2
      rw [Nat.mul_comm b.h] at hj
      rw [hx,he] at hi
      rw [hy] at hj
      exact sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero _ ht) (hi.symm.trans hj))
  · simp only [hx,hy,←mul_assoc,←pow_add]
    rw [show b.order*a.h-a.order*b.h+a.order*b.h = a.order*b.h-b.order*a.h+b.order*a.h by omega,
      sub_self]

lemma ok.lead_lt (ha : a.ok D N) (hb : b.ok D N) : a.leading*b.h^2 < D^4*N^2 := by
  have ha' := ha.2.2.1
  have hb' := hb.2.1.trans hb.2.2.1
  have hk := ha.2.2.2.2.1
  have hd := ha.1.trans_le (ha.2.1.trans ha')
  have hn := Nat.zero_lt_of_lt hk
  calc
    _ ≤ D^2*a.k*a.k*D^2 := by unfold leading; gcongr;omega
    _ = D^4*a.k^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hk (by decide)) (pow_pos hd _)

lemma cmp_ne {p : ℕ} [CharP K p] (ha : a.ok D N) (hb : b.ok D N) (hs : a.h < a.d)
    (hs' : b.h < b.d) (hN : D^4*N^2 ≤ p) (hn : ¬ compatible a b)
    {v w : K} (hv : v^a.h = 1) (hw : w^b.h = 1) : cmp a b 0 (v,w) ≠ 0 := by
  unfold cmp
  split
  · next he =>
      intro H
      have e := sub_eq_zero.mp H
      have hi := lead_w hb.1 ha hs hv
      have hj := lead_w ha.1 hb hs' hw
      rw [Nat.mul_comm b.h a.h] at hj
      rw [he,e] at hi
      exact hn ⟨he,CharP.natCast_injOn_Iio K p
        (Set.mem_Iio.mpr ((ha.lead_lt hb).trans_le hN))
        (Set.mem_Iio.mpr ((hb.lead_lt ha).trans_le hN)) (hi.symm.trans hj)⟩
  · next he =>
      have hv' := branch_ne_zero ha.1 hv
      have hw' := branch_ne_zero hb.1 hw
      rcases lt_or_gt_of_ne he with H | H <;>
        simp [V,zero_pow ha.1.ne',zero_pow hb.1.ne',zero_pow (Nat.sub_pos_of_lt H).ne',
          Nat.sub_eq_zero_of_le H.le,out_zero ha.1 hs.le,out_zero hb.1 hs'.le,hv',hw']

/-- A polynomial action without tracking a degree bound. -/
def A (a b : Shape) (f : K → K × K → K) : Prop := ∃ n, Act (system a b) (vectors a b) f n

lemma A.sub {f g : K → K × K → K} (h : A a b f) (h' : A a b g) :
    A a b (fun t u => f t u - g t u) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  exact ⟨m+n,(hm.mono (by omega)).sub (hn.mono (by omega))⟩

lemma A.mul {f g : K → K × K → K} (h : A a b f) (h' : A a b g) :
    A a b (fun t u => f t u * g t u) := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨_,hg⟩ := h'
  exact ⟨_,hf.mul hg⟩

lemma A.pow {f : K → K × K → K} (h : A a b f) (k : ℕ) :
    A a b (fun t u => f t u ^ k) := by
  obtain ⟨_,hf⟩ := h
  exact ⟨_,hf.pow k⟩

lemma A.add {f g : K → K × K → K} (h : A a b f) (h' : A a b g) :
    A a b (fun t u => f t u + g t u) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  exact ⟨m+n,(hm.mono (by omega)).add (hn.mono (by omega))⟩

lemma A.rise (n : ℕ) {f g : K → K × K → K} (h : A a b f) (h' : A a b g) :
    A a b (fun t u => rise n (f t u) (g t u)) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨_,Act.rise n (hm.mono (Nat.le_add_right m l)) (hl.mono (Nat.le_add_left l m))⟩

lemma A.dr (n : ℕ) (c : K) {f g : K → K × K → K} (h : A a b f) (h' : A a b g) :
    A a b (fun t u => dr n (f t u) c (g t u)) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨_,Act.dr n c (hm.mono (Nat.le_add_right m l)) (hl.mono (Nat.le_add_left l m))⟩

lemma A.dq (n : ℕ) {f g : K → K × K → K} (h : A a b f) (h' : A a b g) :
    A a b (fun t u => dq n (f t u) (g t u) 0) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨_,Act.dq n (hm.mono (Nat.le_add_right m l)) (hl.mono (Nat.le_add_left l m))
    ((Act.const _).mono (Nat.zero_le _))⟩

lemma A.VW (c : Shape) (g : ℕ) {v : K × K → K} (hu : A a b (fun _ u => v u)) :
    A a b (fun t u => c.V g t (v u)) ∧ A a b (fun t u => c.W g t (v u)) := by
  have one : A (K := K) a b (fun _ _ => 1) := ⟨_,Act.const _⟩
  have pow : A (K := K) a b (fun t _ => t^g) := ⟨_,Act.power _⟩
  have s := pow.pow c.h
  have r := pow.pow c.d
  have q := pow.pow (c.d-c.h)
  have E : A a b (fun t u => c.V g t (v u)) := (one.rise _ s).mul (hu.rise _ r)
  have P : A a b (fun t u => rootDiff c.d c.h c.i (t^g) (v u)) :=
    (one.dr _ _ s).sub (q.mul (hu.dr _ _ r))
  have Q : A a b (fun t u => outDiff c.d c.h c.i c.k (t^g) (v u)) :=
    ((one.dr _ _ s).mul (hu.rise _ r)).add (q.mul (hu.dr _ _ r))
  exact ⟨E,((P.mul ((hu.pow c.h).dq _ one)).add (Q.mul (E.dq _ (hu.pow c.k)))).mul
    ((E.pow c.h).dq _ one)⟩

lemma cmp_act (ha : a.ok D N) (hb : b.ok D N) : A (K := K) a b (cmp a b) := by
  have u : A (K := K) a b (fun _ u => u.1) := by
    refine ⟨a.d*a.d*b.h,Act.of_shift ?_⟩
    rintro ⟨r,s⟩
    obtain ⟨l,f,g,hf,hg,hs⟩ := fibre_shift (K := K) ha.1 ha.2.1 a.i r
    refine ⟨(l,s),fun t => f (t^b.h),fun t => g (t^b.h),hf.change _,hg.change _,?_⟩
    intro t x hx
    simp only [vectors]
    linear_combination rise s.val x.2 ((t^a.h)^b.d) * hs (t^b.h) x.1 hx.1
  have v : A (K := K) a b (fun _ u => u.2) := by
    refine ⟨b.d*b.d*a.h,Act.of_shift ?_⟩
    rintro ⟨r,s⟩
    obtain ⟨l,f,g,hf,hg,hs⟩ := fibre_shift (K := K) hb.1 hb.2.1 b.i s
    refine ⟨(r,l),fun t => f (t^a.h),fun t => g (t^a.h),hf.change _,hg.change _,?_⟩
    intro t x hx
    simp only [vectors]
    linear_combination rise r.val x.1 ((t^b.h)^a.d) * hs (t^a.h) x.2 hx.2
  obtain ⟨u₁,u₂⟩ := A.VW a b.h u
  obtain ⟨v₁,v₂⟩ := A.VW b a.h v
  have pow (n : ℕ) : A (K := K) a b (fun t _ => t^n) := ⟨_,Act.power _⟩
  unfold cmp
  by_cases he : a.order*b.h = b.order*a.h
  · simp only [if_pos he]; exact u₂.sub v₂
  · simp only [if_neg he]; exact ((pow _).mul u₁).sub ((pow _).mul v₁)

end Shape
end
end Erdos478
