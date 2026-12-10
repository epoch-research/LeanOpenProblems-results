import FormalConjecturesUtil

/-! Finite anchor sampling for recovering residue-line witnesses. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Sample21
open Finset
variable {V G K : Type*} [DecidableEq V] [DecidableEq G] [DecidableEq K]

/-- Distinct observations occurring on the indicated line. -/
def cells (line : V→G) (val : V→K) (A : Finset V) (l : G) : Finset K :=
  (A.filter (fun x=>line x=l)).image val

def Fails (line : V→G) (val : V→K) (catalog : Finset G) (m : ℕ) (A : Finset V) (x : V) : Prop :=
  line x∈catalog ∧ val x∉cells line val A (line x) ∧ (cells line val A (line x)).card ≤ m

omit [DecidableEq V] in
lemma mem_cells (line : V→G) (val : V→K) (A : Finset V) (l : G) (t : K) :
    t∈cells line val A l ↔ ∃ x∈A, line x=l ∧ val x=t := by
  unfold cells; simp only [mem_image,mem_filter];aesop

lemma cells_insert_self (line : V→G) (val : V→K) (x : V) (A : Finset V) :
    cells line val (insert x A) (line x) = insert (val x) (cells line val A (line x)) := by
  simp [cells,filter_insert]

instance (line : V→G) (val : V→K) (cat : Finset G) (m : ℕ) (A : Finset V) (x : V) :
    Decidable (Fails line val cat m A x) := by unfold Fails; infer_instance

lemma leave_one_out (line : V→G) (val : V→K) (cat : Finset G) (m : ℕ) (S : Finset V) :
    (S.filter (fun x=>Fails line val cat m (S.erase x) x)).card  ≤  cat.card*(m+1) := by
  classical
  let T := S.filter (fun x=>Fails line val cat m (S.erase x) x)
  have hf : ∀ x∈T, Fails line val cat m (S.erase x) x := fun x hx => (mem_filter.mp hx).2
  change T.card  ≤  _
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo line (T:Set V) (cat:Set G) from fun x hx => (hf x hx).1)]
  calc
    _  ≤  ∑ _l∈cat, (m+1) := by
      apply sum_le_sum; intro l _
      let Tl := T.filter (fun x=>line x=l)
      change Tl.card ≤ m+1
      by_cases hne : Tl.Nonempty
      · obtain ⟨x,hx⟩ := hne
        have hxl : line x=l := (mem_filter.mp hx).2
        have xt : x∈T := (mem_filter.mp hx).1
        have xs : x∈S := (mem_filter.mp xt).1
        have small : (cells line val S l).card ≤ m+1 := by
          rw [← hxl,← insert_erase xs,cells_insert_self]
          exact (card_insert_le ..).trans (by simpa [xs] using Nat.succ_le_succ (hf x xt).2.2)
        apply (card_le_card_of_injOn val (t:=cells line val S l) ?_ ?_).trans small
        · intro a ha; apply (mem_cells ..).mpr
          exact ⟨a,(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2,rfl⟩
        · intro a ha b hb hab; by_contra hn
          have ha' : a∈T := (mem_filter.mp ha).1
          exact (hf a ha').2.1 ((mem_cells ..).mpr ⟨b,mem_erase.mpr ⟨Ne.symm hn,(mem_filter.mp (mem_filter.mp hb).1).1⟩,
             (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm, hab.symm⟩)
      · simp only [not_nonempty_iff_eq_empty.mp hne,card_empty,zero_le]
    _ = _ := by simp

section Slicing
variable {M : Type*} [AddCommMonoid M]

omit [DecidableEq G] [DecidableEq K] in
lemma sample_exchange (S : Finset V) (k : ℕ) (f : Finset V→V→M) :
    ∑ A ∈ S.powersetCard k, ∑ x∈S \ A,f A x =
    ∑ B ∈ S.powersetCard (k+1), ∑ x∈B,f (B.erase x) x := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩) (fun b _ => ⟨b.1.erase b.2,b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,x⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    obtain ⟨hA,hk⟩ := mem_powersetCard.mp h1
    obtain ⟨hx,hn⟩ := mem_sdiff.mp h2
    apply mem_sigma.mpr
    change insert x A∈S.powersetCard (k+1) ∧ x∈insert x A
    exact ⟨mem_powersetCard.mpr ⟨insert_subset hx hA, by rw [card_insert_of_notMem hn,hk]⟩, mem_insert_self ..⟩
  · rintro ⟨B,x⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    obtain ⟨hB,hk⟩ := mem_powersetCard.mp h1
    apply mem_sigma.mpr
    change B.erase x∈S.powersetCard k ∧ x∈S \ B.erase x
    exact ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans hB, by rw [card_erase_of_mem h2,hk]; omega⟩,mem_sdiff.mpr ⟨hB h2,notMem_erase x B⟩⟩
  · rintro ⟨A,x⟩ h; simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨B,x⟩ h; simp only [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨A,x⟩ h; simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]

end Slicing

omit [DecidableEq K] in
/-- A common set of at most `k` anchors controls weighted certification failures
simultaneously for all modular witnesses `q`. -/
theorem sample_bound {Q : Type*} {K₀ : Q→Type*} [∀ q, DecidableEq (K₀ q)] (S : Finset V) (k m : ℕ) (hk : k ≤ S.card)
    (qs : Finset Q) (line : Q→V→G) (val : (q:Q)→V→K₀ q) (cat : Q→Finset G) (w : Q→ℝ)
    (hw : ∀ q∈qs, 0≤w q) :
    ∃ A ∈ S.powersetCard k,
      (k+1:ℝ) * (∑ x∈S \ A, ∑ q∈qs, if Fails (line q) (val q) (cat q) m A x then w q else 0) ≤
      ((S.card-k:ℕ):ℝ) * (∑ q∈qs, (cat q).card*(m+1:ℝ)*w q) := by
  classical
  let budget := ∑ q∈qs, (cat q).card*(m+1:ℝ)*w q
  let fail (A : Finset V) (x : V) := ∑ q∈qs, if Fails (line q) (val q) (cat q) m A x then w q else 0
  have hpoint (B : Finset V) : ∑ x∈B, fail (B.erase x) x ≤ budget := by
    simp only [fail,budget]; rw [sum_comm]; apply sum_le_sum; intro q hq
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hw q hq)
    exact_mod_cast leave_one_out (line q) (val q) (cat q) m B
  have htot : (∑ A∈S.powersetCard k, ∑ x∈S \ A,fail A x) ≤ ((S.card.choose (k+1):ℕ):ℝ)*budget := by
    rw [sample_exchange]; simpa [nsmul_eq_mul] using
      (sum_le_sum (s:=S.powersetCard (k+1)) fun B _=>hpoint B)
  have hchoose : (k+1:ℝ)*(S.card.choose (k+1)) = (S.card.choose k)*((S.card-k:ℕ):ℝ) := by
    rw [mul_comm]; exact_mod_cast Nat.choose_succ_right_eq S.card k
  apply exists_le_of_sum_le (powersetCard_nonempty.mpr hk)
  change (∑ A∈S.powersetCard k, (k+1:ℝ)*(∑ x∈S \ A,fail A x)) ≤ ∑ _A∈S.powersetCard k, ((S.card-k:ℕ):ℝ)*budget
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_powersetCard,← mul_assoc,← hchoose,mul_assoc]
  exact mul_le_mul_of_nonneg_left htot (by positivity)

section Polynomial
open scoped Matrix Polynomial
open Polynomial
abbrev Box (d : ℕ) := Fin (d+1) × Fin (d+1)

def pol {d : ℕ} (c : Box d→ℤ) (u v : ℤ) : ℤ := ∑ ij, c ij * (u^(ij.1:ℕ) * v^(ij.2:ℕ))

lemma piece_bound {d : ℕ} {B u v : ℤ} (hB : 1≤B) (hu : |u|≤B) (hv : |v|≤B) (ij : Box d) :
    |u^(ij.1:ℕ)*v^(ij.2:ℕ)| ≤ B^(2*d) := by
  simp only [abs_mul,abs_pow]; refine le_trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _)
    (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity) (by positivity)) ?_
  rw [← pow_add]; apply pow_le_pow_right₀ hB
  omega

variable (u v : V→ℤ)

omit [DecidableEq V] [DecidableEq G] [DecidableEq K] in
lemma interpolate (A : Finset V) (d : ℕ) {B : ℤ} (hB : 1≤B) (hA : A.Nonempty)
    (hcard : 2*A.card ≤ (d+1)^2) (hbound : ∀ x∈A, |u x|≤B ∧ |v x|≤B) :
    ∃ c : Box d→ℤ, c≠0 ∧ (∀ x∈A, pol c (u x) (v x)=0) ∧
      ∀ ij, |c ij|≤ (d+1:ℤ)^2 * B^(2*d) := by
  classical
  let M : Matrix A (Box d) ℤ := fun i ij => (u i)^(ij.1:ℕ) * (v i)^(ij.2:ℕ)
  let := Matrix.seminormedAddCommGroup (m:=A) (n:=Box d) (α:=ℤ)
  have hn : Fintype.card (Box d) = (d+1)^2 := by simp [Box,pow_two]
  have hm : Fintype.card A = A.card := Fintype.card_coe _
  have hpA := card_pos.mpr hA
  obtain ⟨c,hc,hzero,hs⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M (by rw [hn,hm]; omega) (by simpa)
  refine ⟨c,hc,?_,?_⟩
  · intro x hx
    simpa [M,pol,Matrix.mulVec,dotProduct,mul_comm] using congrFun hzero ⟨x,hx⟩
  have hM : ‖M‖ ≤ (B:ℝ)^(2*d) := by
    rw [Matrix.norm_le_iff (by positivity)]
    intro i ij; rw [Int.norm_eq_abs,← Int.cast_abs]; exact_mod_cast piece_bound hB (hbound i i.property).1 (hbound i i.property).2 ij
  have hB' : (1:ℝ)≤B := by exact_mod_cast hB
  have hmn : (2:ℝ)*(Fintype.card A) ≤ Fintype.card (Box d) := by exact_mod_cast (show 2*Fintype.card A ≤ _ by rwa [hm,hn])
  have hp : (0:ℝ)<Fintype.card A := by exact_mod_cast (by rwa [hm] : 0<Fintype.card A)
  have hn2 : (1:ℝ)≤Fintype.card (Box d) := by exact_mod_cast (show 1 ≤ Fintype.card (Box d) by rw [hn]; omega)
  have hbnd := hs.trans (Real.rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le hn2 (le_max_left ..))
    ((div_le_one (by linarith : 0<(Fintype.card (Box d):ℝ)-Fintype.card A)).mpr (by linarith)))
  intro ij; have hval := (norm_le_pi_norm c ij).trans (hbnd.trans (mul_le_mul_of_nonneg_left
    (max_le (one_le_pow₀ hB') hM) (zero_le_one.trans hn2)))
  rw [Int.norm_eq_abs,← Int.cast_abs,hn] at hval; exact_mod_cast hval

omit [DecidableEq V] [DecidableEq G] [DecidableEq K] in
lemma pol_size {d : ℕ} {B C : ℤ} (hB : 1≤B) (c : Box d→ℤ) (hc : ∀ i, |c i|≤C)
    {a b : ℤ} (ha : |a|≤B) (hb : |b|≤B) : |pol c a b|≤ (d+1:ℤ)^2 * (C*B^(2*d)) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ij : Box d, C*B^(2*d) := by
      apply sum_le_sum; intro ij _; rw [abs_mul]
      apply mul_le_mul (hc ij) (piece_bound hB ha hb ij) (abs_nonneg _) (le_trans (abs_nonneg _) (hc ij))
    _ = _ := by simp [Box,pow_two]

noncomputable def onLine {d : ℕ} {q : ℕ} (c : Box d→ℤ) (r l : ZMod q) : Polynomial (ZMod q) :=
  ∑ ij, C (c ij : ZMod q) * (X^(ij.1:ℕ) * (C r-C l*X)^(ij.2:ℕ))

lemma degree_line {d q : ℕ} (c : Box d→ℤ) (r l : ZMod q) : (onLine c r l).natDegree≤2*d := by
  classical
  let f (ij : Box d) := C (c ij:ZMod q) * (X^(ij.1:ℕ) * (C r-C l*X)^(ij.2:ℕ))
  change (∑ ij, f ij).natDegree ≤ _
  have hlinear : (C r-C l*X).natDegree≤1 := (natDegree_sub_le _ _).trans (by simp [(natDegree_C_mul_le l X).trans (natDegree_X_le)])
  have hterm (ij : Box d) : (f ij).natDegree≤2*d := by
    refine (natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans ?_)
    have hx := @natDegree_X_pow_le (ZMod q) _ (ij.1:ℕ)
    have hy := (natDegree_pow_le (p:=C r-C l*X) (n:=(ij.2:ℕ))).trans (Nat.mul_le_mul_left _ hlinear)
    simp only [Nat.mul_one] at hy; omega
  exact Polynomial.natDegree_sum_le_of_forall_le univ f (fun i _ => hterm i)

lemma eval_line {d q : ℕ} (c : Box d→ℤ) {a b : ℤ} {r l : ZMod q} (h : (b:ZMod q)=r-l*a) :
    (onLine c r l).eval (a:ZMod q) = (pol c a b : ℤ) := by
  simp [onLine,pol,Polynomial.eval_finsetSum,h]

omit [DecidableEq V] [DecidableEq G] [DecidableEq K] in
lemma certified_prime {q : ℕ} [Fact q.Prime] {d : ℕ} (c : Box d→ℤ)
    (S A : Finset V) (hA : A ⊆ S) (l : V→ℕ) (cat : Finset ℕ) (r : ZMod q)
    (hinc : ∀ i∈S, l i∈cat → (v i : ZMod q)=r-(l i)*(u i))
    (hz : ∀ i∈A, pol c (u i) (v i)=0) {x : V} (hx : x∈S) (hl : l x∈cat)
    (hok : ¬Fails l (fun i=>(u i:ZMod q)) cat (2*d) A x) : (q:ℤ) ∣ pol c (u x) (v x) := by
  classical
  let C₀ := cells l (fun i=>(u i:ZMod q)) A (l x)
  let f := onLine c r (l x)
  have hev (t : ZMod q) (ht : t∈C₀) : f.eval t=0 := by
    obtain ⟨i,hi,hl',rfl⟩ := (mem_cells ..).mp ht
    have hinc' := hinc i (hA hi) (hl' ▸ hl)
    unfold f; rw [← hl', eval_line c hinc', hz i hi];simp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  rw [← eval_line c (hinc x hx hl)]
  change f.eval (u x:ZMod q)=0
  by_cases hmem : (u x:ZMod q)∈C₀
  · exact hev _ hmem
  · have hlt : 2*d < C₀.card := by by_contra! h; exact hok ⟨hl,hmem,h⟩
    have := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f C₀ hev ((degree_line ..).trans_lt hlt)
    simp [this]

omit [DecidableEq G] [DecidableEq K] in
theorem low_curve (S : Finset V) {k d : ℕ} (hk0 : 0<k) (hk : k≤S.card) (hsize : 2*k≤(d+1)^2)
    {B : ℤ} (hB : 1≤B) (hbox : ∀ x∈S, |u x|≤B ∧ |v x|≤B)
    (Q : Finset ℕ) (hQ : ∀ q∈Q, q.Prime) (l : ℕ→V→ℕ) (cat : ℕ→Finset ℕ) (r : (q:ℕ)→ZMod q)
    (hinc : ∀ q∈Q, ∀ i∈S, l q i∈cat q → (v i : ZMod q)=r q-(l q i)*(u i))
    (w : ℕ→ℝ) (hw : ∀ q∈Q, 0≤w q) :
    ∃ c : Box d→ℤ, c≠0 ∧ (∀ ij, |c ij|≤(d+1:ℤ)^2 * B^(2*d)) ∧
      (k+1:ℝ) * (∑ x∈S, ∑ q∈Q, if l q x∈cat q ∧ ¬ (q:ℤ)∣pol c (u x) (v x) then w q else 0) ≤
        ((S.card-k:ℕ):ℝ) * (∑ q∈Q, (cat q).card*(2*d+1:ℝ)*w q) := by
  classical
  let vals (q : ℕ) (i : V) : ZMod q := u i
  obtain ⟨A,hA,hA'⟩ := sample_bound S k (2*d) hk Q l vals cat w hw
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
  obtain ⟨c,hc,hzero,hsmall⟩ := interpolate u v A d hB (card_pos.mp (by omega)) (by omega) (fun x hx=>hbox x (hsub hx))
  refine ⟨c,hc,hsmall,?_⟩
  push_cast at hA'
  refine le_trans ?_ hA'
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show S=(S \ A)∪A by exact (sdiff_union_of_subset hsub).symm, sum_union sdiff_disjoint]
  have hfill : (∑ x∈A, ∑ q∈Q, if l q x∈cat q ∧ ¬ (q:ℤ)∣pol c (u x) (v x) then w q else 0)=0 := by
    apply sum_eq_zero; intro x hx; simp [hzero x hx]
  rw [hfill,add_zero,sdiff_union_of_subset hsub]
  apply sum_le_sum; intro x hx
  apply sum_le_sum; intro q hq
  have : Fact q.Prime := ⟨hQ q hq⟩
  have hxc := certified_prime u v c S A hsub (l q) (cat q) (r q) (hinc q hq) hzero (x:=x) (mem_sdiff.mp hx).1
  change (if _ then _ else _) ≤ if Fails (l q) (fun i=>(u i:ZMod q)) (cat q) (2*d) A x then w q else 0
  split_ifs <;> first | exact le_rfl | exact hw q hq | tauto

lemma log_dividing (Q : Finset ℕ) (hQ : ∀ q∈Q, q.Prime) {n : ℤ} (hn : n≠0) :
    (∑ q∈Q, if (q:ℤ)∣n then Real.log q else 0) ≤ Real.log n.natAbs := by
  rw [← sum_filter]
  let T := Q.filter (fun q : ℕ => (q:ℤ)∣n)
  change (∑ q∈T, Real.log q) ≤ _
  have hdiv : (∏ q∈T,q) ∣ n.natAbs := prod_primes_dvd _
    (fun q h=> (hQ q (mem_filter.mp h).1).prime)
    (fun q h=> by simpa using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp h).2)
  have hp (q : ℕ) (hq : q∈T) := (hQ q (mem_filter.mp hq).1).pos
  rw [← Real.log_prod (fun q hq => (Nat.cast_pos.mpr (hp q hq)).ne'),← Nat.cast_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr (prod_pos hp)) (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdiv))

omit [DecidableEq G] [DecidableEq K] in
/-- If the target points see more log-weight in lines than any nonzero evaluation
of the polynomial can absorb, all but the indicated mass must lie on the curve. -/
theorem curve_capture (S : Finset V) {k d : ℕ} (hk0 : 0<k) (hk : k≤S.card) (hsize : 2*k≤(d+1)^2)
    {B : ℤ} (hB : 1≤B) (hbox : ∀ x∈S, |u x|≤B ∧ |v x|≤B)
    (Q : Finset ℕ) (hQ : ∀ q∈Q, q.Prime) (l : ℕ→V→ℕ) (cat : ℕ→Finset ℕ) (r : (q:ℕ)→ZMod q)
    (hinc : ∀ q∈Q, ∀ i∈S, l q i∈cat q → (v i : ZMod q)=r q-(l q i)*(u i))
    (T : ℝ) (hit : ∀ x∈S, T ≤ ∑ q∈Q, if l q x∈cat q then Real.log q else 0) :
    ∃ c : Box d→ℤ, c≠0 ∧ (∀ ij, |c ij|≤(d+1:ℤ)^2 * B^(2*d)) ∧
      (k+1:ℝ) * (S.filter (fun x=>pol c (u x) (v x)≠0)).card * (T-Real.log (((d+1:ℝ)^2*(B:ℝ)^(2*d))^2)) ≤
        ((S.card-k:ℕ):ℝ) * (∑ q∈Q, (cat q).card*(2*d+1:ℝ)*Real.log q) := by
  classical
  have hw (q : ℕ) (hq : q∈Q) : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (hQ q hq).one_lt.le)
  obtain ⟨c,hc,hs,h⟩ := low_curve u v S hk0 hk hsize hB hbox Q hQ l cat r hinc (fun q=>Real.log q) hw
  refine ⟨c,hc,hs,le_trans ?_ h⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_le_sum; intro x hx
  split_ifs with hn
  · let f := pol c (u x) (v x)
    have hsz : |f| ≤ ((d+1:ℤ)^2*B^(2*d))^2 := by
      refine (pol_size hB c hs (hbox x hx).1 (hbox x hx).2).trans_eq ?_; ring
    have hlog : Real.log f.natAbs ≤ Real.log (((d+1:ℝ)^2*(B:ℝ)^(2*d))^2) := by
      apply Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hn))
      have hh : (f.natAbs:ℤ) ≤ ((d+1:ℤ)^2 * B^(2*d))^2 := by rw [Int.natCast_natAbs]; exact hsz
      have hh' := (Int.cast_le (R:=ℝ)).mpr hh
      push_cast at hh'
      change (f.natAbs:ℝ) ≤ _
      simpa using hh'
    have hsplit : (∑ q∈Q, if l q x∈cat q then Real.log q else 0) ≤
        (∑ q∈Q, if (q:ℤ)∣f then Real.log q else 0)+(∑ q∈Q,if l q x∈cat q ∧ ¬(q:ℤ)∣f then Real.log q else 0) := by
      rw [← sum_add_distrib]; apply sum_le_sum; intro q hq
      split_ifs <;> first | linarith [hw q hq] | tauto
    exact sub_le_iff_le_add.mpr ((hit x hx).trans (hsplit.trans (add_le_add_left ((log_dividing Q hQ hn).trans hlog) _)) |>.trans_eq (add_comm ..))
  · apply sum_nonneg; intro q hq; split_ifs <;> simp [hw q hq]

end Polynomial
#print axioms curve_capture
end Erdos970.Sample21
