import Mathlib

/-!
# A height-free polynomial bound for the restricted pair-sum prime support

For `A` consisting of at least two positive integers with all distinct-index sums
supported on `S`, `positive_bound` proves `A.card ≤ 8 * S.card ^ 3`.
`cubic_bound` allows zero, losing at most one point. `erdos_126` gives the
corresponding limit with the greatest-lower-bound hypothesis of Erdős 126.
This file is independent of the challenge stubs.

The effective height `ht a b` is the reduced denominator of `(a-b)/(a+b)`.
The degree `e p a b` counts the antipodal residue levels above `v_p(2*a)`.
Two diameter endpoints suffice to cover `A` by `2 * S.card` antipodal balls.
The size of a ball is controlled by signed residue energies (`cluster_bound`).
-/

namespace E126Bound
open Finset
noncomputable section

/-! ## Height, diameter, and logarithmic decomposition -/

def g (a b : ℕ) := (a+b).gcd (a+a)
def ht (a b : ℕ) := (a+b) / g a b
private lemma g1 (a b : ℕ) : g a b ∣ a+b := Nat.gcd_dvd_left ..
private lemma g2 (a b : ℕ) : g a b ∣ a+a := Nat.gcd_dvd_right ..
private lemma g3 (a b : ℕ) : g a b ∣ b+b := by
  apply (Nat.dvd_add_iff_right (g2 a b)).mpr
  convert! dvd_add (g1 a b) (g1 a b) using 1; omega
private lemma g_pos {a b : ℕ} (ha : 0<a) : 0<g a b := Nat.gcd_pos_of_pos_left _ (by omega)
private lemma ht_g (a b : ℕ) : ht a b * g a b = a+b := Nat.div_mul_cancel (g1 a b)
private lemma ht_pos {a b : ℕ} (ha : 0<a) : 0<ht a b := Nat.div_pos (Nat.le_of_dvd (by omega) (g1 a b)) (g_pos ha)
private lemma ht_self {a : ℕ} (ha : 0<a) : ht a a = 1 := by simpa [ht,g] using Nat.div_self (by omega : 0<a+a)
private lemma ht_gt_one {a b : ℕ} (ha : 0<a) (hb : 0<b) (hab : a≠b) : 1<ht a b := by
  have hp := ht_pos (b:=b) ha
  by_contra! h
  have h1 : ht a b = 1 := by omega
  have he := ht_g a b
  rw [h1,one_mul] at he
  have hd := he ▸ g2 a b
  have := Nat.eq_of_dvd_of_lt_two_mul (by omega : a+a≠0) hd (by omega)
  omega
private lemma ht_diam {a b x : ℕ} (ha : 0<a) (hb : 0<b) (hx : 0<x) :
    ht a b ≤ (ht a x * ht b x)^2 := by
  have h1 : g a x * g b x ∣ (x+x)*(a+b) := by
    apply (Nat.dvd_add_iff_left (Nat.mul_dvd_mul (g3 a x) (g3 b x))).mpr
    have t := dvd_add (Nat.mul_dvd_mul (g1 a x) (g3 b x)) (Nat.mul_dvd_mul (g3 a x) (g1 b x))
    convert! t using 1; ring
  have h2 : g a x * g b x ∣ (x+x)*(a+a) := by
    rw [mul_comm (x+x)]; exact Nat.mul_dvd_mul (g2 a x) (g3 b x)
  have hd := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left] at hd
  have hg : g a x * g b x ≤ (x+x)*g a b := Nat.le_of_dvd (by have := g_pos (b:=b) ha; positivity) hd
  have hle : ht a b ≤ 2*(ht a x * ht b x) := by
    apply Nat.le_of_mul_le_mul_right (c:=g a x * g b x) _ (by have := g_pos (b:=x) ha; have := g_pos (b:=x) hb; positivity)
    calc
      ht a b * (g a x * g b x) ≤ ht a b * ((x+x)*g a b) := Nat.mul_le_mul_left _ hg
      _ = (a+b)*(x+x) := by rw [mul_left_comm, ht_g]; ring
      _ ≤ 2*((a+x)*(b+x)) := by nlinarith
      _ = 2*(ht a x * ht b x)*(g a x * g b x) := by rw [← ht_g a x,← ht_g b x]; ring
  by_cases e : a=b
  · rw [e,ht_self hb]; have hh := ht_pos (b:=x) hb; exact Nat.one_le_pow _ _ (Nat.mul_pos hh hh)
  have hv : 2≤ht a x * ht b x := by
    by_cases ax : a=x
    · have bx : b≠x := by omega
      have := ht_gt_one hb hx bx; rw [ax,ht_self hx,one_mul]; omega
    · have := ht_gt_one ha hx ax; have hbp := ht_pos (b:=x) hb
      simpa using (Nat.mul_le_mul this hbp : 2*1≤ht a x*ht b x)
  exact hle.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hv)

def e (p a b : ℕ) := (a+b).factorization p - (a+a).factorization p
private lemma e_eq {a b : ℕ} (ha : 0<a) (p : ℕ) : (ht a b).factorization p = e p a b := by
  unfold ht e g
  rw [Nat.factorization_div (Nat.gcd_dvd_left ..),Nat.factorization_gcd (by omega) (by omega)]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply]
  omega
private lemma log_fact {S : Finset ℕ} {n : ℕ} (h : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, (n.factorization p : ℝ)*Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ (by rwa [Nat.support_factorization]) _ (by simp)
private lemma log_fact_le (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ)*Real.log p ≤ Real.log n := by
  rw [log_fact (S:=S ∪ n.primeFactors) Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro i hi hni
  have hip := Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp hi).resolve_left hni)
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hip.one_lt.le))

private lemma log_ht {S : Finset ℕ} {a b : ℕ} (ha : 0<a) (hs : a≠b → (a+b).primeFactors ⊆ S) :
    Real.log (ht a b) = ∑ p ∈ S, (e p a b : ℝ)*Real.log p := by
  by_cases h : a=b
  · simp [h,ht_self (h ▸ ha),e]
  have hsub : (ht a b).primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (g1 a b)) (by omega)).trans (hs h)
  rw [log_fact hsub]
  simp only [e_eq ha]

end
end E126Bound

namespace E126Bound
open Finset
noncomputable section

/-! ## Signed residue layers and their diagonal and off-diagonal bounds -/

private def energy (J : Finset ℕ) (K : ℕ → ℕ → ℝ) := ∑ x ∈ J, ∑ y ∈ J, K x y
private lemma en_sum {ι : Type*} (J : Finset ℕ) (I : Finset ι) (F : ι → ℕ → ℕ → ℝ) :
    energy J (fun x y => ∑ r ∈ I, F r x y) = ∑ r ∈ I, energy J (F r) := by
  unfold energy
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
private lemma en_mul (J : Finset ℕ) (c : ℝ) (K : ℕ → ℕ → ℝ) :
    energy J (fun x y => c * K x y) = c * energy J K := by simp [energy,Finset.mul_sum]
private lemma en_sq (J : Finset ℕ) (f : ℕ → ℝ) :
    energy J (fun x y => f x * f y) = (∑ x ∈ J, f x)^2 := by
  simp only [energy,pow_two,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm
private def delta {Q : Type*} [DecidableEq Q] (x y : Q) : ℝ := if x=y then 1 else 0
private lemma dd {Q : Type*} [Fintype Q] [DecidableEq Q] (u v : Q) :
    (∑ r : Q, delta u r * delta v r) = delta u v := by
  rw [Finset.sum_eq_single u (fun r _ h => by simp [delta,Ne.symm h]) (by simp)]
  simp [delta,eq_comm]
private def signvec {Q : Type*} [Neg Q] [DecidableEq Q] (u r : Q) := delta u r - delta (-u) r
private lemma sign_prod {Q : Type*} [InvolutiveNeg Q] [Fintype Q] [DecidableEq Q] (u v : Q) :
    (∑ r : Q, signvec u r * signvec v r) = 2 * (delta u v - delta u (-v)) := by
  simp only [signvec,sub_mul,mul_sub,Finset.sum_sub_distrib,dd]
  simp only [delta,neg_eq_iff_eq_neg,neg_neg]
  ring
/-- At absolute modulus `p^(h+1)`, discard vertices past their row cutoff.
The kernel is same-residue minus opposite-residue on the remaining vertices. -/
private def layer (C : ℕ → ℕ) (p h x y : ℕ) : ℝ :=
  if h<C x ∧ h<C y then
    delta (x : ZMod (p^(h+1))) (y : ZMod (p^(h+1))) - delta (x : ZMod (p^(h+1))) (-(y : ZMod (p^(h+1))))
  else 0
private lemma layer_nonneg (J : Finset ℕ) {p : ℕ} (hp : p.Prime) (C : ℕ → ℕ) (h : ℕ) :
    0 ≤ energy J (layer C p h) := by
  let Q := ZMod (p^(h+1))
  have : NeZero (p^(h+1)) := NeZero.of_pos (pow_pos hp.pos _)
  let f (r : Q) (x : ℕ) : ℝ := if h<C x then signvec (x:Q) r else 0
  have ident : layer C p h = fun x y => (2:ℝ)⁻¹ * ∑ r : Q, f r x * f r y := by
    funext x y
    by_cases hx : h<C x <;> by_cases hy : h<C y <;> simp [layer,f,hx,hy,sign_prod,Q]
  rw [ident,en_mul,en_sum]
  refine mul_nonneg (by norm_num) (sum_nonneg ?_)
  intro r _
  simpa only [en_sq] using sq_nonneg (∑ x ∈ J, f r x)

private def v (p x y : ℕ) := (x+y).factorization p
/-- The largest sum-valuation in a row, including the diagonal. No opposite
match is ever lost by applying this cutoff separately at both ends. -/
private def cap (A : Finset ℕ) (p x : ℕ) := A.sup (v p x)
private def topH (A : Finset ℕ) (p : ℕ) := A.sup (cap A p)
private def localK (A : Finset ℕ) (p x y : ℕ) := ∑ h ∈ range (topH A p), layer (cap A p) p h x y
private lemma v_le {A : Finset ℕ} {y : ℕ} (hy : y∈A) (p x : ℕ) : v p x y ≤ cap A p x := le_sup hy
private lemma v_le' {A : Finset ℕ} {x : ℕ} (hx : x∈A) (p y : ℕ) : v p x y ≤ cap A p y := by
  simpa [v,add_comm] using v_le hx p y
private lemma cap_le {A : Finset ℕ} {x : ℕ} (hx : x∈A) (p : ℕ) : cap A p x ≤ topH A p := le_sup hx
private lemma res_minus (m x y : ℕ) : ((x : ZMod m) = -(y : ZMod m)) ↔ m ∣ x+y := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add,ZMod.natCast_eq_zero_iff]
private lemma res_same (m x y : ℕ) : ((x : ZMod m) = (y : ZMod m)) ↔ m ∣ Nat.dist x y := by
  wlog h : x≤y generalizing x y
  · rw [eq_comm, Nat.dist_comm]; exact this y x (by omega)
  rw [Nat.dist_eq_sub_of_le h,← ZMod.natCast_eq_zero_iff, Nat.cast_sub h, sub_eq_zero,eq_comm]
private lemma sum_lt {n b : ℕ} (hb : b≤n) :
    (∑ h ∈ range n, if h<b then (1:ℝ) else 0) = b := by
  rw [Finset.sum_boole]
  have hset : (range n).filter (· < b) = range b := by ext h; simp; omega
  simp [hset]
private lemma loc_diag {A : Finset ℕ} {x p : ℕ} (hx : x∈A) (h0 : 0<x) (hp : p.Prime) :
    localK A p x x = (cap A p x : ℝ) - (v p x x : ℝ) := by
  have he (h : ℕ) : layer (cap A p) p h x x = (if h<cap A p x then (1:ℝ) else 0) - (if h<v p x x then 1 else 0) := by
    have hr : (x : ZMod (p^(h+1)))= -(x : ZMod (p^(h+1))) ↔ h<v p x x :=
      (res_minus ..).trans ((hp.pow_dvd_iff_le_factorization (by omega)).trans (by rfl))
    have hv := v_le hx p x
    by_cases hc : h<cap A p x
    · simp [layer,hc,delta,hr]
    · simp [layer,hc,show ¬ h<v p x x by omega]
  simp only [localK,he,Finset.sum_sub_distrib,sum_lt (cap_le hx p),sum_lt ((v_le hx p x).trans (cap_le hx p))]
private lemma loc_off {A : Finset ℕ} {x y p : ℕ} (hx : x∈A) (hy : y∈A) (hxy : x≠y) (hp : p.Prime) :
    localK A p x y ≤ ((Nat.dist x y).factorization p : ℝ) - (v p x y : ℝ) := by
  let b := (Nat.dist x y).factorization p
  let t := min b (topH A p)
  have he (h : ℕ) (hm : h∈range (topH A p)) : layer (cap A p) p h x y ≤ (if h<t then (1:ℝ) else 0) - (if h<v p x y then 1 else 0) := by
    have hr : (x : ZMod (p^(h+1)))= -(y : ZMod (p^(h+1))) ↔ h<v p x y :=
      (res_minus ..).trans ((hp.pow_dvd_iff_le_factorization (by omega)).trans (by rfl))
    have hs : (x : ZMod (p^(h+1)))= (y : ZMod (p^(h+1))) ↔ h<t := by
      rw [res_same,hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hxy).ne']; change h<b ↔ _
      simp [t, Finset.mem_range.mp hm]
    have hvx := v_le hy p x; have hvy := v_le' hx p y
    by_cases hc : h<cap A p x ∧ h<cap A p y
    · simp [layer,hc,delta,hr,hs]
    · simp [layer,hc,show ¬h<v p x y by omega]; split <;> norm_num
  calc
    _ ≤ _ := Finset.sum_le_sum he
    _ = (t:ℝ) - v p x y := by rw [Finset.sum_sub_distrib,sum_lt (min_le_right ..),sum_lt (hvy_le_top)]
    _ ≤ _ := sub_le_sub_right (by exact_mod_cast min_le_left b (topH A p)) _
where hvy_le_top : v p x y ≤ topH A p := (v_le hy p x).trans (cap_le hx p)

end
end E126Bound

namespace E126Bound
open Finset
noncomputable section

private lemma loc_nonneg (A J : Finset ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ energy J (localK A p) := by
  unfold localK
  rw [en_sum]
  exact sum_nonneg fun h _ => layer_nonneg J hp _ h

/-- All vertices of `J` oppose the anchor for `t` common non-self-inverse levels;
on `J × J` the signed kernels at those levels are identically one. -/
private lemma loc_cluster {A J : Finset ℕ} {a p t : ℕ} (ha : a∈A) (h0 : 0<a)
    (hp : p.Prime) (ht : 0<t) (hne : J.Nonempty) (hs : J ⊆ A) (hj : ∀ x∈J, t ≤ e p a x) :
    (t:ℝ)*(J.card:ℝ)^2 ≤ energy J (localK A p) := by
  let I := Finset.Ico (v p a a) (v p a a + t)
  have hax (x : ℕ) (hx : x∈J) : v p a a+t ≤ v p a x := by
    have := hj x hx; change t ≤ v p a x - v p a a at this; omega
  have hi (h : ℕ) (hh : h∈I) : energy J (layer (cap A p) p h) = (J.card:ℝ)^2 := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hh
    have hc (x : ℕ) (hx : x∈J) : h<cap A p x := (hhi.trans_le (hax x hx)).trans_le (v_le' ha p x)
    let Q := ZMod (p^(h+1))
    have hres (x : ℕ) (hx : x∈J) : (x:Q)= -(a:Q) := by
      rw [res_minus,hp.pow_dvd_iff_le_factorization (by omega),add_comm x]
      exact hhi.trans_le (hax x hx)
    have hn : -(a:Q) ≠ (a:Q) := by
      intro he
      have hh := ((res_minus ..).mp he.symm)
      have h' := (hp.pow_dvd_iff_le_factorization (by omega)).mp hh
      exact (Nat.not_lt.mpr hlo) h'
    calc
      _ = ∑ x ∈ J, ∑ y ∈ J, (1:ℝ) := by
        apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
        simp only [layer, hc x hx, hc y hy, and_self, if_true]
        change delta (x:Q) (y:Q) - delta (x:Q) (-(y:Q)) = 1
        rw [hres x hx,hres y hy]
        dsimp [Q] at hn ⊢
        simp [delta,hn]
      _ = _ := by simp [sq]
  have hsubset : I ⊆ range (topH A p) := by
    obtain ⟨x,hx⟩ := hne
    intro h hh; exact mem_range.mpr (((Finset.mem_Ico.mp hh).2.trans_le (hax x hx)).trans_le ((v_le (hs hx) p a).trans (cap_le ha p)))
  calc
    _ = ∑ h ∈ I, energy J (layer (cap A p) p h) := by
      rw [sum_eq_card_nsmul hi]; simp [I, Nat.card_Ico]
    _ ≤ ∑ h ∈ range (topH A p), energy J (layer (cap A p) p h) :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun h _ _ => layer_nonneg _ hp _ h)
    _ = _ := (en_sum ..).symm

private def totalK (A S : Finset ℕ) (x y : ℕ) := ∑ p ∈ S, Real.log p * localK A p x y
private lemma w_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
/-- Absolute differences are smaller than sums; discarding primes outside `S`
can only decrease the difference side. -/
private lemma total_off {A S : Finset ℕ} {x y : ℕ} (hx : x∈A) (hy : y∈A) (hxy : x≠y)
    (hx0 : 0<x) (hy0 : 0<y) (hp : ∀ p∈S, Nat.Prime p) (hs : (x+y).primeFactors ⊆ S) : totalK A S x y ≤ 0 := by
  calc
    _ ≤ ∑ p ∈ S, (((Nat.dist x y).factorization p:ℝ)*Real.log p - (v p x y:ℝ)*Real.log p) := by
      apply sum_le_sum; intro p h
      rw [←sub_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (loc_off hx hy hxy (hp p h)) (w_pos (hp p h)).le
    _ = _ - Real.log (x+y : ℕ) := by rw [sum_sub_distrib,log_fact hs]; rfl
    _ ≤ Real.log (Nat.dist x y) - Real.log (x+y : ℕ) := sub_le_sub_right (log_fact_le S _) _
    _ ≤ 0 := by
      apply sub_nonpos.mpr (Real.log_le_log (by exact_mod_cast Nat.dist_pos_of_ne hxy) ?_)
      exact_mod_cast (show Nat.dist x y ≤ x+y by unfold Nat.dist; omega)

private lemma total_diag {A S : Finset ℕ} {x : ℕ} (hx : x∈A) (hx0 : 0<x)
    (hp : ∀ p∈S, Nat.Prime p) {R : ℝ} (hR : ∀ p∈S, ∀ y∈A, (e p x y : ℝ)*Real.log p ≤ R) :
    totalK A S x x ≤ S.card*R := by
  calc
    _ ≤ ∑ _p ∈ S, R := by
      apply sum_le_sum; intro p h
      obtain ⟨y,hy,hyv⟩ := A.exists_mem_eq_sup ⟨x,hx⟩ (v p x)
      change cap A p x = v p x y at hyv
      have hv := v_le hx p x
      rw [loc_diag hx hx0 (hp p h), ← Nat.cast_sub hv, hyv, mul_comm]
      exact hR p h y hy
    _ = _ := by simp

/-- Lower bound the energy by the dense residue block and upper bound it
by the diagonal, since every off-diagonal entry is nonpositive. -/
private lemma cluster_bound {A S J : Finset ℕ} {a p t : ℕ} (ha : a∈A) (h0 : ∀ x∈A, 0<x)
    (hpr : ∀ q∈S, Nat.Prime q) (hp : p∈S) (ht : 0<t) (hne : J.Nonempty) (hs : J ⊆ A)
    (hj : ∀ x∈J, t ≤ e p a x) (hsm : ∀ x∈A, ∀ y∈A, x≠y → (x+y).primeFactors ⊆ S)
    {R : ℝ} (hR : ∀ q∈S, ∀ x∈A, ∀ y∈A, (e q x y : ℝ)*Real.log q ≤ R) :
    ((t:ℝ)*Real.log p)*(J.card:ℝ) ≤ S.card*R := by
  have hl : Real.log p * ((t:ℝ)*(J.card:ℝ)^2) ≤ energy J (totalK A S) := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (loc_cluster ha (h0 a ha) (hpr p hp) ht hne hs hj) (w_pos (hpr p hp)).le
    _ ≤ ∑ q ∈ S, Real.log q * energy J (localK A q) := single_le_sum (fun q h => mul_nonneg (w_pos (hpr q h)).le (loc_nonneg A J (hpr q h))) hp
    _ = energy J (totalK A S) := by
      change _ = energy J (fun x y => ∑ q ∈ S, Real.log q * localK A q x y)
      rw [en_sum]; simp_rw [en_mul]
  have hu : energy J (totalK A S) ≤ (J.card:ℝ)*(S.card*R) := calc
    _ ≤ ∑ x ∈ J, ∑ y ∈ J, if x=y then (S.card:ℝ)*R else 0 := by
      apply sum_le_sum; intro x hx; apply sum_le_sum; intro y hy
      split <;> rename_i he
      · subst y; exact total_diag (hs hx) (h0 x (hs hx)) hpr (fun q h => hR q h x (hs hx))
      · exact total_off (hs hx) (hs hy) he (h0 x (hs hx)) (h0 y (hs hy)) hpr (hsm x (hs hx) y (hs hy) he)
    _ = _ := by simp
  have hpos : 0<(J.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  apply (mul_le_mul_iff_left₀ hpos).mp
  nlinarith only [hl.trans hu]

end
end E126Bound

namespace E126Bound
open Finset
noncomputable section

/-- A height-free cubic bound for positive integers with all distinct-index sums supported on S. -/
theorem positive_bound (A S : Finset ℕ) (hcard : 1 < A.card) (h0 : ∀ x∈A, 0<x)
    (hpr : ∀ p∈S, Nat.Prime p) (hsm : ∀ x∈A, ∀ y∈A, x≠y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 8*S.card^3 := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hcard
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := (A ×ˢ A).exists_max_image (fun u => ht u.1 u.2) ⟨(a,b),mem_product.mpr ⟨ha,hb⟩⟩
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  let R : ℝ := Real.log (ht i j)
  have hbnd (x : ℕ) (hx : x∈A) (y : ℕ) (hy : y∈A) : Real.log (ht x y) ≤ R :=
    Real.log_le_log (by exact_mod_cast ht_pos (b:=y) (h0 x hx)) (by exact_mod_cast hmax (x,y) (mem_product.mpr ⟨hx,hy⟩))
  have hr : 0<R := (Real.log_pos (by exact_mod_cast ht_gt_one (h0 a ha) (h0 b hb) hab)).trans_le (hbnd a ha b hb)
  have decomp (x : ℕ) (hx : x∈A) (y : ℕ) (hy : y∈A) := log_ht (h0 x hx) (hsm x hx y hy)
  have hs : S.Nonempty := by
    by_contra! h
    have := decomp i hi j hj
    simp only [h,Finset.sum_empty] at this; exact hr.ne' this
  have hk : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr hs
  have hR (p : ℕ) (hp : p∈S) (x : ℕ) (hx : x∈A) (y : ℕ) (hy : y∈A) : (e p x y:ℝ)*Real.log p ≤ R := by
    apply le_trans _ (hbnd x hx y hy); rw [decomp x hx y hy]
    exact single_le_sum (fun q hq => mul_nonneg (Nat.cast_nonneg (e q x y)) (w_pos (hpr q hq)).le) hp
  let B (x p : ℕ) := A.filter (fun y => R ≤ (4*(S.card:ℝ))*((e p x y:ℝ)*Real.log p))
  have size (x : ℕ) (hx : x∈A) (p : ℕ) (hp : p∈S) : (B x p).card ≤ 4*S.card^2 := by
    by_cases hne : (B x p).Nonempty
    · obtain ⟨z,hz,hzmin⟩ := (B x p).exists_min_image (e p x) hne
      have hcost := (mem_filter.mp hz).2
      have ht : 0 < e p x z := by
        by_contra! h; rw [Nat.le_zero.mp h] at hcost; simp only [Nat.cast_zero,zero_mul,mul_zero] at hcost; linarith
      have hcl := cluster_bound hx h0 hpr hp ht hne (filter_subset ..) hzmin hsm hR
      have hle : (B x p).card*R ≤ (4*(S.card:ℝ)^2)*R := calc
        _ ≤ (B x p).card * ((4*S.card)*((e p x z:ℝ)*Real.log p)) := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
        _ = (4*S.card)*(((e p x z:ℝ)*Real.log p)*(B x p).card) := by ring
        _ ≤ (4*S.card)*(S.card*R) := mul_le_mul_of_nonneg_left hcl (by positivity)
        _ = _ := by ring
      exact_mod_cast (mul_le_mul_iff_left₀ hr).mp hle
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have hit (x : ℕ) (hx : x∈A) (z : ℕ) (hz : z∈A) (hlarge : R ≤ 4*Real.log (ht x z)) : z∈S.biUnion (B x) := by
    have htotal : ∑ _p ∈ S, R/(4*S.card) ≤ ∑ p ∈ S, (e p x z:ℝ)*Real.log p := by
      rw [←decomp x hx z hz]; simp only [sum_const,nsmul_eq_mul]
      field_simp; nlinarith
    obtain ⟨p,hp,hh⟩ := exists_le_of_sum_le hs htotal
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hz,?_⟩⟩
    simpa [mul_comm] using (div_le_iff₀ (by positivity : (0:ℝ)<4*S.card)).mp hh
  have cover : A ⊆ S.biUnion (B i) ∪ S.biUnion (B j) := by
    intro z hz
    have hd := ht_diam (a:=i) (b:=j) (x:=z) (h0 i hi) (h0 j hj) (h0 z hz)
    have hh : R ≤ 2*(Real.log (ht i z)+Real.log (ht j z)) := calc
      _ ≤ Real.log (((ht i z:ℝ)*ht j z)^2) :=
        Real.log_le_log (by exact_mod_cast ht_pos (b:=j) (h0 i hi)) (by exact_mod_cast hd)
      _ = _ := by rw [Real.log_pow,Real.log_mul (by exact_mod_cast (ht_pos (b:=z) (h0 i hi)).ne') (by exact_mod_cast (ht_pos (b:=z) (h0 j hj)).ne')]; norm_num
    by_cases hi' : R ≤ 4*Real.log (ht i z)
    · exact mem_union_left _ (hit i hi z hz hi')
    · exact mem_union_right _ (hit j hj z hz (by linarith))
  have sizes (x : ℕ) (hx : x∈A) : (S.biUnion (B x)).card ≤ S.card*(4*S.card^2) := calc
    _ ≤ ∑ p ∈ S, (B x p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ S, 4*S.card^2 := sum_le_sum (size x hx)
    _ = _ := by simp
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le ..
    _ ≤ _ := Nat.add_le_add (sizes i hi) (sizes j hj)
    _ = _ := by ring

end
end E126Bound

namespace E126Bound
open Finset Filter

/-! ## The actual prime support, allowing zero, and the extremal limit -/

def pairSupport (A : Finset ℕ) := (∏ t ∈ A.offDiag, (t.1+t.2)).primeFactors

theorem cubic_bound (A : Finset ℕ) (h : 3≤A.card) : A.card - 1 ≤ 8*(pairSupport A).card^3 := by
  classical
  let B := A.erase 0
  have hB : A.card-1 ≤ B.card := by
    by_cases hh : 0∈A
    · simp [B,card_erase_of_mem hh]
    · simp [B,erase_eq_of_notMem hh]
  have hprod : (∏ t ∈ A.offDiag, (t.1+t.2)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr; intro ⟨a,b⟩ hab
    have hn : a≠b := (mem_offDiag.mp hab).2.2
    dsimp; omega
  apply hB.trans (positive_bound B (pairSupport A) (by omega) (fun x hx => Nat.pos_of_ne_zero (mem_erase.mp hx).1) (fun p hp => Nat.prime_of_mem_primeFactors hp) ?_)
  intro x hx y hy hxy
  have hmem : (x,y)∈A.offDiag := mem_offDiag.mpr ⟨(mem_erase.mp hx).2,(mem_erase.mp hy).2,hxy⟩
  exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem (f:=fun t : ℕ×ℕ => t.1+t.2) hmem) hprod

private lemma attained {f : ℕ → ℕ} (n : ℕ)
    (hf : IsGreatest {m | ∀ A : Finset ℕ, A.card=n → m ≤ (pairSupport A).card} (f n)) :
    ∃ A : Finset ℕ, A.card=n ∧ (pairSupport A).card=f n := by
  by_contra! hn
  have hm : ∀ A : Finset ℕ, A.card=n → f n + 1 ≤ (pairSupport A).card := by
    intro A hA
    have := hf.1 A hA; have := hn A hA; omega
  have := hf.2 hm; omega

/-- The Erdős 126 limit, with the defining predicate expanded as in the specification. -/
theorem erdos_126 (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset ℕ, A.card=n →
      m ≤ (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card} (f n)) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let M : ℝ := max 1 K
  have hm : 0<M := zero_lt_one.trans_le (le_max_left ..)
  have hh := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (s:=1) zero_lt_one).bound (c:=1/(16*M^3)) (by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh, eventually_ge_atTop 3] with n hn hn3
  obtain ⟨A,hA,hS⟩ := attained n (hf n)
  have hB := cubic_bound A (by omega)
  rw [hA,hS] at hB
  have hB' : n ≤ 16*(f n)^3 := by omega
  have hB'' : (n:ℝ) ≤ 16*(f n:ℝ)^3 := by exact_mod_cast hB'
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  change ‖Real.log (n:ℝ)^(3:ℝ)‖ ≤ _ * ‖(n:ℝ)^(1:ℝ)‖ at hn
  rw [Real.rpow_one,← Nat.cast_ofNat (R:=ℝ) (n:=3),Real.rpow_natCast] at hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hn
  have hnn : (Real.log (n:ℝ))^3*(16*M^3) ≤ n := by
    apply (le_div_iff₀ (by positivity)).mp
    convert! hn using 1; ring
  apply (le_max_right 1 K).trans ((le_div_iff₀ hlog).mpr ?_)
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  nlinarith only [hnn.trans hB'']


end E126Bound
