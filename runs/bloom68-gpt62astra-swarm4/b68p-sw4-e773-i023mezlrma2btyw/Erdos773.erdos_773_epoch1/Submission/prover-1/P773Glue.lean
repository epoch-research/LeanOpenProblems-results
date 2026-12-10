import FormalConjecturesUtil

/-!
# Divisible-stride gluing

All horizontal coordinates are exact integers. Vertical errors are measured
modulo the integers; translates do not depend on the coefficients of a digit.

* `ideal_glue_ap` and `ideal_glue_strip` start with covered full digits.
* `dense_to_full` obtains such digits from dense affine traces.
* `dense_glue_original` transfers the strip to distinct horizontals of X.
* `gluing_of_doubling` supplies all iterate and fiber bounds from doubling.

The chain uses 128 carries (129 digits). Integer lifts propagate forward,
real errors propagate backward, and only at the end is the multiplier undone.
-/
namespace P773Glue
open Finset
open scoped Classical Pointwise

noncomputable section

def ZNear (x e : ℝ) := ∃ n : ℤ, |x-(n:ℝ)| ≤ e

/-- A positive integer stride is available if it is an exact difference. -/
def Diff (S : Finset ℕ) (d : ℕ) : Prop := ∃ x ∈ S, x+d ∈ S

/-- Pigeonhole after coloring, in multiplicative cardinal form. -/
theorem popular {α β : Type*} {A : Finset α} {U : Finset β} (hU : U.Nonempty)
    (f : α → β) (hf : ∀ a ∈ A, f a ∈ U) :
    ∃ u ∈ U, ∃ F ⊆ A, A.card ≤ U.card*F.card ∧ ∀ a ∈ F, f a = u := by
  obtain ⟨u,hu,hm⟩ := U.exists_max_image (fun c => (A.filter fun a => f a=c).card) hU
  have h := U.sum_le_card_nsmul _ _ hm
  rw [← card_eq_sum_card_fiberwise hf] at h
  exact ⟨u,hu,_,filter_subset ..,h,fun a ha => (mem_filter.mp ha).2⟩

/-- Short quotient blocks: in one cell two strides have the same residue mod R
and their quotients by R differ by at most 4K. -/
theorem block_pair {S : Finset ℕ} {T K R : ℕ} (hR : 0 < R) (hK : 0 < K)
    (hfit : R*(4*K) ≤ T) (hS : S ⊆ Icc 1 T) (hd : T ≤ K*S.card) :
    ∃ j, 0 < j ∧ j ≤ 4*K ∧ Diff S (R*j) := by
  let L := 4*K
  have hL : 0 < L := by dsimp [L]; omega
  let cell (x : ℕ) := (x%R,x/R/L)
  let U := range R ×ˢ range (T/R/L+1)
  have hm (x : ℕ) (hx : x∈S) : cell x ∈ U := mem_product.mpr
    ⟨mem_range.mpr (Nat.mod_lt x hR), mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (mem_Icc.mp (hS hx)).2)))⟩
  have hc : U.card*L ≤ 2*T := by
    have h := (Nat.mul_le_mul_left R (Nat.div_mul_le_self (T/R) L)).trans (Nat.mul_div_le T R)
    simp only [U,card_product,card_range]
    calc R*(T/R/L+1)*L = R*((T/R/L)*L)+R*L := by ring
         _ ≤ _ := by change R*L ≤ T at hfit; omega
  have hlt : U.card < S.card := by
    by_contra! h
    have a := (Nat.mul_le_mul_left K h).trans' hd
    change U.card*(4*K) ≤ 2*T at hc
    have hp := Nat.mul_pos hR hL
    change R*L ≤ T at hfit
    nlinarith only [a,hc,hp,hfit]
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hm
  have aux (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hlt : x<y) (he : cell x=cell y) :
      ∃ j, 0 < j ∧ j ≤ 4*K ∧ Diff S (R*j) := by
    obtain ⟨hr,hb⟩ : x%R=y%R ∧ x/R/L=y/R/L := by simpa [cell] using he
    have ex := Nat.mod_add_div x R
    have ey := Nat.mod_add_div y R
    have hq : x/R < y/R := by
      by_contra! hn
      have := Nat.mul_le_mul_left R hn
      omega
    have ex' := Nat.mod_add_div (x/R) L
    have ey' := Nat.mod_add_div (y/R) L
    rw [hb] at ex'
    have := Nat.mod_lt (y/R) hL
    refine ⟨y/R-x/R,by omega,?_,x,hx,?_⟩
    · change y/R-x/R ≤ L; omega
    · have eq : x+R*(y/R-x/R)=y := by rw [Nat.mul_sub]; omega
      rwa [eq]
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux x y hx hy h he
  · exact aux y x hy hx h he.symm

/-- Either grow by a factor A or reach the target scale T/(8K).
Once there, quotients of one allow padding the chain to a fixed length. -/
theorem grow {S : Finset ℕ} {T K A d : ℕ} (hK : 0<K) (hA : 0<A) (hd : 0<d)
    (hav : Diff S d) (hS : S ⊆ Icc 1 T) (hdens : T ≤ K*S.card) :
    ∃ b, 0<b ∧ b ≤ A*(4*K) ∧ Diff S (d*b) ∧
        (T ≤ 8*K*(d*b) ∨ A ≤ b) := by
  by_cases hdone : T ≤ 8*K*d
  · exact ⟨1,by decide,Nat.mul_pos hA (by omega),by simpa using hav,Or.inl (by simpa)⟩
  have hkp : 0 < d*(4*K) := Nat.mul_pos hd (by omega)
  have hfit : d*(4*K) ≤ T := by nlinarith only [hdone]
  let R := min A (T/(d*(4*K)))
  have hR : 0<R := lt_min hA (Nat.div_pos hfit hkp)
  have hrfit : (d*R)*(4*K) ≤ T := calc
    _ = R*(d*(4*K)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (min_le_right ..)).trans (Nat.div_mul_le_self ..)
  obtain ⟨j,hj,hjle,hmem⟩ := block_pair (Nat.mul_pos hd hR) hK hrfit hS hdens
  have hrj := Nat.le_mul_of_pos_right R hj
  refine ⟨R*j,Nat.mul_pos hR hj,Nat.mul_le_mul (min_le_left ..) hjle,
    by rwa [←Nat.mul_assoc],?_⟩
  by_cases h : A ≤ T/(d*(4*K))
  · exact Or.inr (by simpa [R,min_eq_left h] using hrj)
  · left
    have ht := Nat.lt_mul_div_succ T hkp
    change T < d*(4*K)*(T/(d*(4*K))+1) at ht
    have hr : R = T/(d*(4*K)) := min_eq_right (by omega)
    rw [←hr] at ht
    calc T ≤ d*(4*K)*(R+1) := ht.le
         _ ≤ d*(4*K)*(2*(R*j)) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring

/-- A divisible chain. No terminal-scale assumption is hidden in its fields. -/
structure Chain (S : Finset ℕ) (m q : ℕ) (d b : ℕ → ℕ) : Prop where
  pos : ∀ i ≤ m, 0<d i
  avail : ∀ i ≤ m, Diff S (d i)
  base : ∀ i < m, 0<b i ∧ b i ≤ q
  next : ∀ i < m, d (i+1)=d i*b i

theorem chain_aux {S : Finset ℕ} {T K A : ℕ} (hK : 0<K) (hA : 0<A)
    (hfit : 4*K ≤ T) (hS : S ⊆ Icc 1 T) (hdens : T ≤ K*S.card) (m : ℕ) :
    ∃ d b, Chain S m (A*(4*K)) d b ∧ d 0 ≤ 4*K ∧ (T ≤ 8*K*d m ∨ A^m ≤ d m) := by
  induction m with
  | zero =>
    obtain ⟨j,hj,hj',hj''⟩ := block_pair (by decide : 0<1) hK (by simpa using hfit : 1*(4*K)≤T) hS hdens
    exact ⟨fun _ => j,fun _ => 1,⟨fun _ _ => hj,fun _ _ => by simpa using hj'',
      by simp,by simp⟩,hj',Or.inr (by simpa using (show 1 ≤ j by omega))⟩
  | succ m ih =>
    obtain ⟨d,b,hc,h0,hm⟩ := ih
    obtain ⟨u,hu,hu',hmem,hsz⟩ := grow hK hA (hc.pos m le_rfl) (hc.avail m le_rfl) hS hdens
    let d' := Function.update d (m+1) (d m*u)
    let b' := Function.update b m u
    have hdi {i : ℕ} (hi : i ≤ m) : d' i = d i := Function.update_of_ne (by omega) ..
    have hbi {i : ℕ} (hi : i < m) : b' i = b i := Function.update_of_ne (by omega) ..
    have hdm : d' (m+1) = d m*u := Function.update_self ..
    have hbm : b' m = u := Function.update_self ..
    refine ⟨d',b',⟨?_,?_,?_,?_⟩,by rwa [hdi (Nat.zero_le _)],?_⟩
    · intro i hi; rcases Nat.lt_or_eq_of_le hi with h|rfl
      · rw [hdi (by omega)]; exact hc.pos _ (by omega)
      · rw [hdm]; exact Nat.mul_pos (hc.pos _ le_rfl) hu
    · intro i hi; rcases Nat.lt_or_eq_of_le hi with h|rfl
      · rw [hdi (by omega)]; exact hc.avail _ (by omega)
      · rwa [hdm]
    · intro i hi; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · rw [hbi h]; exact hc.base _ h
      · rw [hbm]; exact ⟨hu,hu'⟩
    · intro i hi; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · rw [hdi (by omega),hdi (by omega),hbi h,hc.next _ h]
      · rw [hdm,hdi le_rfl,hbm]
    · rw [hdm]; rcases hsz with h|h
      · exact Or.inl h
      · rcases hm with ht|ht
        · exact Or.inl (ht.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hu)))
        · exact Or.inr (by rw [pow_succ]; exact Nat.mul_le_mul ht h)

/-- Quantitative short-quotient chain for T ≤ Q^64. In particular all 128
carry progressions have length at least K^10. -/
theorem divisible_strides {S : Finset ℕ} {T K Q : ℕ} (hK : 2≤K) (hQ : K^32 ≤ Q)
    (hfit : 4*K ≤ T) (hT : T ≤ Q^64) (hS : S ⊆ Icc 1 T) (hd : T ≤ K*S.card) :
    ∃ d b, Chain S 128 (Q/K^10) d b ∧ d 0 ≤ 4*K ∧ T ≤ 8*K*d 128 := by
  let A := Q.sqrt+1
  have hA : 0<A := Nat.succ_pos _
  have hQle : Q ≤ A^2 := (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)).le
  have hk16 : K^16 ≤ Q.sqrt := Nat.le_sqrt'.mpr (by convert hQ using 1; ring)
  have h8 : 8 ≤ K^5 := (by decide : 8≤2^5).trans (Nat.pow_le_pow_left hK _)
  have ha : A ≤ 2*Q.sqrt := by
    have hp : 0<K^16 := pow_pos (by omega) _
    dsimp [A]; omega
  have hsmall : A*(4*K) ≤ Q/K^10 := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr
    calc A*(4*K)*K^10 ≤ (2*Q.sqrt)*(4*K)*K^10 := by gcongr
         _ = Q.sqrt*(8*K^11) := by ring
         _ ≤ Q.sqrt*(K^5*K^11) := by gcongr
         _ = Q.sqrt*K^16 := by ring
         _ ≤ Q.sqrt*Q.sqrt := Nat.mul_le_mul_left _ hk16
         _ ≤ Q := Nat.sqrt_le _
  obtain ⟨d,b,hc,h0,hm⟩ := chain_aux (by omega) hA hfit hS hd 128
  refine ⟨d,b,⟨hc.pos,hc.avail,fun i hi => ⟨(hc.base i hi).1,(hc.base i hi).2.trans hsmall⟩,hc.next⟩,h0,?_⟩
  rcases hm with h|h
  · exact h
  · have h' : Q^64 ≤ A^128 := (Nat.pow_le_pow_left hQle 64).trans_eq (by rw [←pow_mul])
    exact (hT.trans (h'.trans h)).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem ZNear.mono {x e f : ℝ} (h : ZNear x e) (hef : e≤f) : ZNear x f :=
  let ⟨n,hn⟩ := h; ⟨n,hn.trans hef⟩

theorem ZNear.neg {x e : ℝ} (h : ZNear x e) : ZNear (-x) e := by
  obtain ⟨n,hn⟩ := h; exact ⟨-n,by simpa only [Int.cast_neg,neg_sub_neg,abs_sub_comm] using hn⟩

theorem ZNear.sub {x y e f : ℝ} (h : ZNear x e) (h' : ZNear y f) : ZNear (x-y) (e+f) := by
  obtain ⟨a,ha⟩ := h; obtain ⟨b,hb⟩ := h'
  refine ⟨a-b,?_⟩; push_cast
  calc |x-y-(a-b)| = |(x-a)-(y-b)| := by ring_nf
       _ ≤ _ := (abs_sub ..).trans (add_le_add ha hb)

theorem ZNear.add {x y e f : ℝ} (h : ZNear x e) (h' : ZNear y f) : ZNear (x+y) (e+f) := by
  simpa only [sub_neg_eq_add] using h.sub h'.neg

theorem ZNear.natMul {x e : ℝ} (h : ZNear x e) (t : ℕ) : ZNear (t*x) (t*e) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨(t:ℤ)*n,?_⟩; push_cast
  rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg t)]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

theorem ZNear.sub_int {x e : ℝ} (h : ZNear x e) (n : ℤ) : ZNear (x-n) e := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a-n,by push_cast; simpa only [sub_sub_sub_cancel_right] using ha⟩

theorem ZNear.unwrap {x e : ℝ} (h : ZNear x e) (hw : |x|+e < 1) : |x| ≤ e := by
  obtain ⟨n,hn⟩ := h
  have hlt : |(n:ℝ)| < 1 := calc
    _ = |x-(x-n)| := by ring_nf
    _ ≤ _ := abs_sub ..
    _ < 1 := by linarith
  have hh : |n| < 1 := by exact_mod_cast hlt
  have he := abs_lt.mp hh
  have hn0 : n=0 := by omega
  simpa [hn0] using hn

/-- A collision on a sparsely sampled subprogression of an arc menu. -/
theorem arc_collision {B H a : ℕ} {α w : ℝ} {V : Finset ℝ} (hv : V.card ≤ B)
    (hfit : B*a ≤ H) (h : ∀ k ≤ H, ∃ c ∈ V, ZNear ((k:ℝ)*α-c) w) :
    ∃ t : ℕ, 0<t ∧ t≤B ∧ ZNear ((t:ℝ)*a*α) (2*w) := by
  let I := range (B+1)
  have hy (k : ℕ) (hk : k∈I) : ∃ c ∈ V, ZNear (((k*a:ℕ):ℝ)*α-c) w :=
    h _ ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hk))).trans hfit)
  let f (k : ℕ) := if hk : k∈I then (hy _ hk).choose else 0
  have hf (k : ℕ) (hk : k∈I) : f k ∈ V ∧ ZNear (((k*a:ℕ):ℝ)*α-f k) w := by
    simpa [f,hk] using (hy k hk).choose_spec
  obtain ⟨x,hx,y,hy',hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show V.card < I.card by simp [I]; omega) (fun k hk => (hf k hk).1)
  have aux (x y : ℕ) (hx : x∈I) (hy' : y∈I) (hlt : x<y) (he : f x=f y) :
      ∃ t : ℕ, 0<t ∧ t≤B ∧ ZNear ((t:ℝ)*a*α) (2*w) := by
    have hx' := (hf x hx).2; rw [he] at hx'
    have hz := (hf y hy').2.sub hx'
    have hb := mem_range.mp hy'
    refine ⟨y-x,by omega,by omega,?_⟩
    convert hz using 1 <;> push_cast [Nat.cast_sub hlt.le] <;> ring
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact aux x y hx hy' h' he
  · exact aux y x hy' hx h' he.symm

/-- A full progression in B short arcs: one denominator at most B and the
extra factor 1/H in its accuracy. The no-wrap hypothesis is explicit. -/
theorem progression_menu {B H : ℕ} {α w : ℝ} {V : Finset ℝ} (hB : 0<B)
    (hH : B^2≤H) (hw : 0≤w) (hwrap : 4*(H:ℝ)*w < 1) (hv : V.card ≤ B)
    (h : ∀ k ≤ H, ∃ c ∈ V, ZNear ((k:ℝ)*α-c) w) :
    ∃ t : ℕ, 0<t ∧ t≤B ∧ ZNear ((t:ℝ)*α) (4*(B:ℝ)^2*w/H) := by
  have hBH : B≤H := (Nat.le_mul_of_pos_right B hB).trans (by simpa [pow_two] using hH)
  obtain ⟨t,ht,htB,hnear⟩ := arc_collision hv (a:=1) (by simpa using hBH) h
  obtain ⟨n,hn⟩ := hnear
  let δ := (t:ℝ)*α-n
  have hδ : |δ| ≤ 2*w := by simpa [δ] using hn
  let u := H/(B*t)
  have hbt : B*t≤H := (Nat.mul_le_mul_left B htB).trans (by simpa [pow_two] using hH)
  have hu : 0<u := Nat.div_pos hbt (Nat.mul_pos hB ht)
  have hfit : B*(t*u) ≤ H := by rw [←Nat.mul_assoc]; exact Nat.mul_div_le ..
  obtain ⟨v,hvpos,hvle,hv'⟩ := arc_collision hv hfit h
  let j := v*u
  have hje : ZNear ((j:ℝ)*δ) (2*w) := by
    convert hv'.sub_int ((j:ℤ)*n) using 1; dsimp [δ,j]; push_cast; ring
  have hjH : j≤H := calc
    v*u ≤ B*u := Nat.mul_le_mul_right _ hvle
    _ ≤ B*(t*u) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ht)
    _ ≤ H := hfit
  have hj : u≤j := Nat.le_mul_of_pos_left _ hvpos
  have hδ' : (j:ℝ)*|δ| ≤ 2*w := by
    rw [← abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ)),← abs_mul]
    apply hje.unwrap
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
    have h1 : (1:ℝ)≤H := by exact_mod_cast hB.trans_le hBH
    have hh : (j:ℝ) ≤ H := by exact_mod_cast hjH
    have e : (j:ℝ)*|δ| ≤ (H:ℝ)*(2*w) := by gcongr
    nlinarith only [e,hwrap,mul_le_mul_of_nonneg_right h1 hw]
  have hq : H ≤ (2*B^2)*u := calc
    H ≤ B*t*(u+1) := (Nat.lt_mul_div_succ H (Nat.mul_pos hB ht)).le
    _ ≤ (B*B)*(2*u) := Nat.mul_le_mul (Nat.mul_le_mul_left _ htB) (by omega)
    _ = _ := by ring
  refine ⟨t,ht,htB,n,?_⟩; change |δ| ≤ _
  apply (le_div_iff₀ (by exact_mod_cast hB.trans_le hBH : 0<(H:ℝ))).mpr
  have he : (H:ℝ) ≤ 2*(B:ℝ)^2*j := by exact_mod_cast hq.trans (Nat.mul_le_mul_left _ hj)
  calc |δ| *H ≤ |δ| *(2*(B:ℝ)^2*j) := by gcongr
       _ = 2*(B:ℝ)^2*((j:ℝ)*|δ|) := by ring
       _ ≤ 2*(B:ℝ)^2*(2*w) := by gcongr
       _ = _ := by ring

/-- Clear a fixed number of small carry denominators simultaneously. -/
theorem clear_carries {m B : ℕ} {α : ℕ → ℝ} {b : ℕ → ℕ} {E : ℝ} (hE : 0≤E)
    (hc : ∀ i < m, ∃ t : ℕ, 0<t ∧ t≤B ∧ ZNear ((t:ℝ)*α i) (b i*E)) :
    ∃ D : ℕ, 0<D ∧ D≤B^m ∧ ∀ i < m, ZNear ((D:ℝ)*α i) ((b i:ℝ)*(B:ℝ)^m*E) := by
  let t (i : ℕ) := if hi : i < m then (hc i hi).choose else 1
  have ht (i : ℕ) (hi : i < m) : 0<t i ∧ t i≤B ∧ ZNear ((t i:ℝ)*α i) (b i*E) := by
    simpa [t,hi] using (hc i hi).choose_spec
  let D := ∏ i ∈ range m, t i
  have hD : 0<D := prod_pos (fun i hi => (ht i (mem_range.mp hi)).1)
  have hb : D≤B^m := (prod_le_prod' (fun i hi => (ht i (mem_range.mp hi)).2.1)).trans_eq (by simp)
  refine ⟨D,hD,hb,?_⟩; intro i hi
  obtain ⟨k,hk⟩ := dvd_prod_of_mem t (mem_range.mpr hi)
  change D=t i*k at hk
  have hk' : k≤B^m := ((Nat.le_mul_of_pos_left k (ht i hi).1).trans_eq hk.symm).trans hb
  have he := ((ht i hi).2.2.natMul k)
  rw [hk, Nat.cast_mul]; convert he.mono ?_ using 1
  · ring
  · calc (k:ℝ)*(b i*E) ≤ ((B^m:ℕ):ℝ)*(b i*E) := by gcongr
         _ = _ := by push_cast; ring

/-- Lift the cleared phases forward and divide the *real* errors backwards
from the last digit. Direct division of a congruence would be invalid. -/
theorem backward_slope {m D : ℕ} {θ : ℕ → ℝ} {b d : ℕ → ℕ} {E : ℝ}
    (hE : 0≤E) (hd : 0<d m) (hb : ∀ i < m, 0<b i)
    (hn : ∀ i < m, d (i+1)=d i*b i)
    (hc : ∀ i < m, ZNear ((D:ℝ)*(θ (i+1)-(b i:ℝ)*θ i)) ((b i:ℝ)*E)) :
    ∃ σ : ℝ, ∀ i ≤ m, ZNear ((D:ℝ)*θ i-σ*d i) (m*E) := by
  let v (i : ℕ) : ℤ := if hi : i < m then (hc i hi).choose else 0
  let z : ℕ → ℤ := Nat.rec 0 (fun i a => (b i:ℤ)*a+v i)
  let y (i : ℕ) : ℝ := (D:ℝ)*θ i-Int.cast (z i)
  have hy (i : ℕ) (hi : i < m) : |y (i+1)-(b i:ℝ)*y i| ≤ b i*E := by
    have hz : z (i+1)=(b i:ℤ)*z i+v i := rfl
    have hv := (hc i hi).choose_spec
    simp only [y,hz,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    calc _ = |(D:ℝ)*(θ (i+1)-(b i:ℝ)*θ i)-v i| := by ring_nf
         _ ≤ _ := by simpa [v,hi] using hv
  let σ := y m/d m
  have htop : y m-σ*d m=0 := by dsimp [σ]; field_simp [show (d m:ℝ)≠0 by exact_mod_cast hd.ne']; ring
  have down (i : ℕ) (hi : i ≤ m) : |y i-σ*d i| ≤ ((m-i:ℕ):ℝ)*E := by
    induction hi using Nat.decreasingInduction with
    | self => simp [htop]
    | of_succ i hi ih =>
      have hp : 0 < (b i:ℝ) := by exact_mod_cast hb i hi
      have h1 : 1 ≤ (b i:ℝ) := by exact_mod_cast hb i hi
      apply (mul_le_mul_iff_right₀ hp).mp
      have eq : (b i:ℝ)*(y i-σ*d i) = (y (i+1)-σ*d (i+1))-(y (i+1)-(b i:ℝ)*y i) := by
        rw [hn i hi]; push_cast; ring
      have hs : m-i=m-(i+1)+1 := by omega
      rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,eq]
      calc _ ≤ |y (i+1)-σ*d (i+1)|+|y (i+1)-(b i:ℝ)*y i| := abs_sub ..
           _ ≤ ((m-(i+1):ℕ):ℝ)*E + b i*E := add_le_add ih (hy i hi)
           _ ≤ (b i:ℝ)*(((m-(i+1):ℕ):ℝ)*E)+b i*E := by exact add_le_add (le_mul_of_one_le_left (by positivity) h1) le_rfl
           _ = _ := by rw [hs]; push_cast; ring
  refine ⟨σ,fun i hi => ⟨z i,?_⟩⟩
  calc |(D:ℝ)*θ i-σ*d i-Int.cast (z i)| = |y i-σ*d i| := by dsimp [y]; ring_nf
       _ ≤ _ := (down i hi).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m i) hE)

/-- Mixed radix completeness, including the endpoint and arbitrary multiples
of d₀ (no coprimality and no kernel-lattice packing). -/
theorem mixed_radix {d b : ℕ → ℕ} {m Q : ℕ} (hd : ∀ i ≤ m, 0<d i)
    (hb : ∀ i < m, b i≤Q) (hn : ∀ i < m, d (i+1)=d i*b i) {x : ℕ}
    (hx : x≤Q*d m) (hdiv : d 0 ∣ x) :
    ∃ a : ℕ → ℕ, (∀ i ≤ m, a i ≤ Q) ∧ ∑ i ∈ range (m+1), d i*a i = x := by
  have dvd (i : ℕ) (hi : i ≤ m) : d 0 ∣ d i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hn i (by omega)]; exact dvd_mul_of_dvd_left (ih (by omega)) _
  induction m generalizing x with
  | zero =>
    obtain ⟨a,rfl⟩ := hdiv
    exact ⟨fun _ => a,fun _ _ => (Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hx) (hd 0 le_rfl)),by simp⟩
  | succ m ih =>
    let k := x/d (m+1)
    let r := x%d (m+1)
    have hr : r ≤ Q*d m := (Nat.mod_lt x (hd _ le_rfl)).le.trans (by
      rw [hn m (by omega),Nat.mul_comm]; exact Nat.mul_le_mul_right _ (hb m (by omega)))
    obtain ⟨a,ha,hs⟩ := ih (fun i hi => hd i (by omega)) (fun i hi => hb i (by omega))
      (fun i hi => hn i (by omega)) hr ((Nat.dvd_mod_iff (dvd _ le_rfl)).mpr hdiv)
      (fun i hi => dvd i (by omega))
    let a' := Function.update a (m+1) k
    have ha' {i : ℕ} (hi : i ≤ m) : a' i = a i := Function.update_of_ne (by omega) ..
    have hak : a' (m+1) = k := Function.update_self ..
    refine ⟨a',?_,?_⟩
    · intro i hi; rcases Nat.lt_or_eq_of_le hi with h|rfl
      · rw [ha' (by omega)]; exact ha _ (by omega)
      · rw [hak]; exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
    · rw [sum_range_succ,hak,←Nat.mod_add_div x (d (m+1))]
      congr 1
      exact (sum_congr rfl (fun i hi => by rw [ha' (Nat.le_of_lt_succ (mem_range.mp hi))])).trans hs

abbrev Point := ℤ × ℝ

/-- `U` is a menu of translates, `Z` is the common true finite set. -/
def Covered (U Z : Finset Point) (x : ℤ) (y w : ℝ) : Prop :=
  ∃ u ∈ U, ∃ p ∈ Z, u.1+p.1=x ∧ ZNear (y-(u.2+p.2)) w

def Digit (s Q : ℕ) (θ : ℝ) (U Z : Finset Point) (w : ℝ) : Prop :=
  ∀ l : ℤ, |l| ≤ (Q:ℤ) → Covered U Z ((s:ℤ)*l) (θ*l) w

theorem Covered.sub {U V Z W : Finset Point} {x x' : ℤ} {y y' w w' : ℝ}
    (h : Covered U Z x y w) (h' : Covered V W x' y' w') :
    Covered (U-V) (Z-W) (x-x') (y-y') (w+w') := by
  obtain ⟨u,hu,p,hp,he,hn⟩ := h
  obtain ⟨v,hv,q,hq,hf,hm⟩ := h'
  refine ⟨u-v,sub_mem_sub hu hv,p-q,sub_mem_sub hp hq,?_,?_⟩
  · simp only [Prod.fst_sub,←he,←hf]; ring
  · convert hn.sub hm using 1; simp only [Prod.snd_sub]; ring

/-- Taking a difference of two available strides gives a full digit in a
small translate family of the common signed difference Z−Z. -/
theorem difference_digit {s d Q K : ℕ} {θ ψ w : ℝ} {U V Z : Finset Point}
    (hu : U.card ≤ K) (hv : V.card ≤ K) (h : Digit (s+d) Q θ U Z w) (h' : Digit s Q ψ V Z w) :
    (U-V).card ≤ K^2 ∧ Digit d Q (θ-ψ) (U-V) (Z-Z) (2*w) := by
  refine ⟨card_sub_le.trans ((Nat.mul_le_mul hu hv).trans_eq (pow_two K).symm),?_⟩
  intro l hl; convert (h l hl).sub (h' l hl) using 1 <;> push_cast <;> ring

def fiber (W : Finset Point) (x : ℤ) := W.filter (fun p => p.1=x)

/-- A fixed horizontal of a translated iterate gives a single small vertical
menu, even though the translate used may change from point to point. -/
theorem fiber_menu {U W : Finset Point} {K : ℕ} (hW : ∀ x, (fiber W x).card ≤ K) (x : ℤ) :
    ∃ V : Finset ℝ, V.card ≤ U.card*K ∧ ∀ y w, Covered U W x y w → ∃ c ∈ V, ZNear (y-c) w := by
  let row (u : Point) := (fiber W (x-u.1)).image (fun p => u.2+p.2)
  refine ⟨U.biUnion row,card_biUnion_le.trans (U.sum_le_card_nsmul _ K
    (fun u _ => card_image_le.trans (hW (x-u.1)))),?_⟩
  rintro y w ⟨u,hu,p,hp,he,hn⟩
  exact ⟨_,mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by omega⟩,rfl⟩⟩,hn⟩

/-- The (b,−1) carry uses two difference digits at exactly horizontal zero. -/
theorem carry_menu {s b Q J K : ℕ} {θ ψ e : ℝ} {U V W : Finset Point}
    (hu : U.card ≤ J) (hv : V.card ≤ J) (h : Digit (s*b) Q ψ U W e) (h' : Digit s Q θ V W e)
    (hb : 0<b) (hW : ∀ x, (fiber (W-W) x).card ≤ K) :
    ∃ A : Finset ℝ, A.card ≤ J^2*K ∧
      ∀ k ≤ Q/b, ∃ c ∈ A, ZNear ((k:ℝ)*(ψ-b*θ)-c) (2*e) := by
  obtain ⟨A,hA,ha⟩ := fiber_menu (U:=U-V) hW 0
  refine ⟨A,hA.trans (Nat.mul_le_mul_right _ (card_sub_le.trans
    ((Nat.mul_le_mul hu hv).trans_eq (pow_two J).symm))),?_⟩
  intro k hk
  have hkb := (Nat.le_div_iff_mul_le hb).mp hk
  have hkQ := (Nat.le_mul_of_pos_right k hb).trans hkb
  have hz := (h k (by simpa using (show (k:ℤ)≤Q by exact_mod_cast hkQ))).sub
    (h' (k*b) (by simpa using (show (k:ℤ)*b≤Q by exact_mod_cast hkb)))
  apply ha; convert hz using 1 <;> push_cast <;> ring

/-- Use every carry's entire progression, not merely its first coincidence. -/
theorem carry_accuracy {s b Q J K B : ℕ} {θ ψ e : ℝ} {U V W : Finset Point}
    (hu : U.card ≤ J) (hv : V.card ≤ J) (h : Digit (s*b) Q ψ U W e) (h' : Digit s Q θ V W e)
    (hb : 0<b) (hW : ∀ x, (fiber (W-W) x).card ≤ K) (hB : J^2*K ≤ B) (hBp : 0<B)
    (hq : B^2 ≤ Q/b) (he : 0≤e) (hwrap : 8*(Q:ℝ)*e < 1) :
    ∃ t : ℕ, 0<t ∧ t≤B ∧ ZNear ((t:ℝ)*(ψ-b*θ)) (b*(16*(B:ℝ)^2*e/Q)) := by
  obtain ⟨A,hA,ha⟩ := carry_menu hu hv h h' hb hW
  let H := Q/b
  have hH : 0 < H := (pow_pos hBp _).trans_le hq
  have hHle : (H:ℝ) ≤ Q := by exact_mod_cast Nat.div_le_self Q b
  have hw : 4*(H:ℝ)*(2*e)<1 := by nlinarith only [mul_le_mul_of_nonneg_right hHle he,hwrap]
  obtain ⟨t,ht,htB,ht'⟩ := progression_menu hBp hq (by positivity) hw (hA.trans hB) ha
  refine ⟨t,ht,htB,ht'.mono ?_⟩
  have hQp : 0 < (Q:ℝ) := lt_of_lt_of_le (by exact_mod_cast hH) hHle
  have hQ : (Q:ℝ) ≤ 2*(b:ℝ)*H := by
    exact_mod_cast (Nat.lt_mul_div_succ Q hb).le.trans (show b*(H+1) ≤ 2*b*H from calc
      _ ≤ b*(2*H) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast hH : 0<(H:ℝ)) hQp]
  calc 4*(B:ℝ)^2*(2*e)*Q ≤ 4*(B:ℝ)^2*(2*e)*(2*b*H) := by gcongr
       _ = _ := by ring

theorem Covered.add {U V Z W : Finset Point} {x x' : ℤ} {y y' w w' : ℝ}
    (h : Covered U Z x y w) (h' : Covered V W x' y' w') :
    Covered (U+V) (Z+W) (x+x') (y+y') (w+w') := by
  obtain ⟨u,hu,p,hp,he,hn⟩ := h
  obtain ⟨v,hv,q,hq,hf,hm⟩ := h'
  refine ⟨u+v,add_mem_add hu hv,p+q,add_mem_add hp hq,?_,?_⟩
  · simp only [Prod.fst_add,←he,←hf]; ring
  · convert hn.add hm using 1; simp only [Prod.snd_add]; ring

theorem Covered.mono {U W : Finset Point} {x : ℤ} {y e e' : ℝ} (h : Covered U W x y e)
    (he : e≤e') : Covered U W x y e' := by
  obtain ⟨u,hu,p,hp,heq,hn⟩ := h; exact ⟨u,hu,p,hp,heq,hn.mono he⟩

/-- Summing covers costs only the product of the menu sizes; the true set is
an ordinary fixed additive iterate, not a product of horizontally dilated sets. -/
theorem sum_covers {U : ℕ → Finset Point} {W : Finset Point} {x : ℕ → ℤ} {y : ℕ → ℝ}
    {e : ℝ} {J n : ℕ} (hc : ∀ i < n, Covered (U i) W (x i) (y i) e)
    (hu : ∀ i < n, (U i).card ≤ J) :
    (∑ i ∈ range n, U i).card ≤ J^n ∧ Covered (∑ i ∈ range n, U i) (n • W)
       (∑ i ∈ range n, x i) (∑ i ∈ range n, y i) (n*e) := by
  induction n with
  | zero => simp only [range_zero,sum_empty,zero_nsmul,Nat.cast_zero,zero_mul,pow_zero]
            exact ⟨by simp,0,mem_zero.mpr rfl,0,mem_zero.mpr rfl,by simp,0,by simp⟩
  | succ n ih =>
    obtain ⟨hz,hh⟩ := ih (fun i hi => hc i (by omega)) (fun i hi => hu i (by omega))
    rw [sum_range_succ,sum_range_succ,sum_range_succ,succ_nsmul,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ⟨card_add_le.trans (Nat.mul_le_mul hz (hu n (by omega))),hh.add (hc n (by omega))⟩

theorem sum_near {x : ℕ → ℝ} {n : ℕ} {e : ℝ} (h : ∀ i < n, ZNear (x i) e) :
    ZNear (∑ i ∈ range n, x i) (n*e) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

/-- Undo a positive multiplier by remembering a single residue, not by
assuming that representatives of a congruence can be divided. -/
theorem unscale {D : ℕ} {z e : ℝ} (hd : 0<D) (h : ZNear ((D:ℝ)*z) e) :
    ∃ r ∈ Ico (0:ℤ) (D:ℤ), ZNear (z-(r:ℝ)/D) e := by
  obtain ⟨n,hn⟩ := h
  have hp : 0<(D:ℤ) := by exact_mod_cast hd
  have hD : 0<(D:ℝ) := by exact_mod_cast hd
  have h1 : 1≤(D:ℝ) := by exact_mod_cast hd
  refine ⟨n%(D:ℤ),mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩,n/(D:ℤ),?_⟩
  have eq : ((n%(D:ℤ):ℤ):ℝ)+(D:ℝ)*((n/(D:ℤ):ℤ):ℝ)=n := by exact_mod_cast Int.emod_add_mul_ediv n (D:ℤ)
  apply (mul_le_mul_iff_right₀ hD).mp
  calc (D:ℝ)*|z-((n%(D:ℤ):ℤ):ℝ)/D-((n/(D:ℤ):ℤ):ℝ)| = |D*z-n| := by
        rw [←abs_of_pos hD,←abs_mul,abs_of_pos hD]; congr 1; field_simp; linarith only [eq]
       _ ≤ e := hn
       _ ≤ _ := le_mul_of_one_le_left ((abs_nonneg _).trans hn) h1

/-- The straightened ideal progression is covered **at every multiple** up to
`Q*d m` by translates of the genuine fixed iterate. The finite menu includes
the residue from undoing D. -/
theorem box_glue {d b : ℕ → ℕ} {θ : ℕ → ℝ} {U : ℕ → Finset Point} {W : Finset Point}
    {m Q J D : ℕ} {σ e F : ℝ} (hD : 0<D) (hF : 0≤F)
    (hd : ∀ i ≤ m, 0<d i) (hb : ∀ i < m, b i ≤ Q) (hn : ∀ i < m, d (i+1)=d i*b i)
    (hu : ∀ i ≤ m, (U i).card≤J) (hc : ∀ i ≤ m, Digit (d i) Q (θ i) (U i) W e)
    (hs : ∀ i ≤ m, ZNear ((D:ℝ)*θ i-σ*d i) F) :
    ∃ V : Finset Point, V.card ≤ J^(m+1)*D ∧ ∀ x ≤ Q*d m, d 0 ∣ x →
      Covered V ((m+1) • W) x ((σ/D)*x) (((m+1:ℕ):ℝ)*(Q*F+e)) := by
  let n := m+1
  let U' := ∑ i ∈ range n, U i
  let R := (Ico (0:ℤ) (D:ℤ)).image (fun r : ℤ => ((0:ℤ),(r:ℝ)/D))
  have hR : R.card≤D := card_image_le.trans (by simp)
  have hU : U'.card ≤ J^n := by
    have hh := sum_covers (n:=n) (fun i hi => hc i (by omega : i ≤ m) 0 (by simp))
      (fun i hi => hu i (by omega))
    exact hh.1
  refine ⟨U'+R,card_add_le.trans (Nat.mul_le_mul hU hR),?_⟩
  intro x hx hx'
  obtain ⟨a,ha,hsum⟩ := mixed_radix hd hb hn hx hx'
  let y := ∑ i ∈ range n, θ i*(a i:ℝ)
  have cover := (sum_covers (n:=n) (fun i hi => hc i (by omega : i ≤ m) (a i)
    (by simpa using (show (a i:ℤ)≤Q by exact_mod_cast ha i (by omega)))) (fun i hi => hu i (by omega))).2
  have heqx : ∑ i ∈ range n, (d i:ℤ)*a i=(x:ℤ) := by exact_mod_cast hsum
  have heqr : ∑ i ∈ range n, (d i:ℝ)*a i=(x:ℝ) := by exact_mod_cast hsum
  change Covered U' (n • W) _ y (n*e) at cover
  rw [heqx] at cover
  obtain ⟨u,hu',p,hp,heq,hnear⟩ := cover
  have hz := sum_near (n:=n) (e:=(Q:ℝ)*F) (x:=fun i => (a i:ℝ)*((D:ℝ)*θ i-σ*d i)) (fun i hi =>
    ((hs i (by omega)).natMul (a i)).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast ha i (by omega)) hF))
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : ZNear ((D:ℝ)*(σ/D*x-y)) (n*((Q:ℝ)*F)) := by
    convert hz.neg using 1
    rw [mul_sub,show (D:ℝ)*(σ/D*x)=σ*x by field_simp,←heqr]
    simp only [y,mul_sum,←sum_neg_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intro i _; ring
  obtain ⟨r,hr,hr'⟩ := unscale hD he
  refine ⟨u+((0:ℤ),(r:ℝ)/D),add_mem_add hu' (mem_image.mpr ⟨r,hr,rfl⟩),p,hp,by simpa using heq,?_⟩
  convert hr'.add hnear using 1
  · simp only [Prod.snd_add]; ring
  · change (n:ℝ)*(Q*F+e)=n*(Q*F)+n*e; ring

def horizontals (Z : Finset Point) := Z.image Prod.fst

def strip (Z : Finset Point) (σ lam w : ℝ) := Z.filter (fun p => ZNear (p.2-σ*(p.1:ℝ)-lam) w)

/-- A single translated parallel strip with many *distinct* horizontals in
W itself. The chosen translate used to cover the ideal graph is frozen. -/
theorem strip_of_ap {V W : Finset Point} {d P : ℕ} {σ w : ℝ} (hd : 0<d) (hP : 0<P)
    (h : ∀ i < P, Covered V W ((d:ℤ)*i) (σ*((d:ℝ)*i)) w) :
    ∃ lam : ℝ, P ≤ V.card*(horizontals (strip W σ lam w)).card := by
  choose! u hu p hp hpos hnear using h
  obtain ⟨c,hc,L,hL,hsize,hh⟩ := popular (A:=range P) (show V.Nonempty from ⟨_,hu 0 hP⟩) u
    (fun i hi => hu i (mem_range.mp hi))
  let lam := σ*(c.1:ℝ)-c.2
  have hC : L.card ≤ (horizontals (strip W σ lam w)).card := by
    apply card_le_card_of_injOn (fun i : ℕ => (d:ℤ)*i-c.1)
    · intro i hi; have hi' := mem_range.mp (hL hi)
      have hz := hnear i hi'; have hx := hpos i hi'
      rw [hh i hi] at hz hx
      have he : (c.1:ℝ)+(p i).1=(d:ℝ)*i := by exact_mod_cast hx
      refine mem_image.mpr ⟨p i,mem_filter.mpr ⟨hp i hi',?_⟩,by dsimp; omega⟩
      convert hz.neg using 1; dsimp [lam]; rw [←he]; ring
    · intro i hi j hj he; dsimp at he
      have hh : (d:ℤ)*i=(d:ℤ)*j := by omega
      exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℤ)≠0) hh)
  exact ⟨lam,(by simpa using hsize : P ≤ V.card*L.card).trans (Nat.mul_le_mul_left _ hC)⟩

private theorem pow_mono {K i j : ℕ} (hK : 0<K) (h : i≤j) : K^i≤K^j := Nat.pow_le_pow_right hK h

private theorem scale_facts {N Q K T : ℕ} (hk : 2≤K) (hq : K^32 ≤ Q)
    (hN : Q^2*K^32 ≤ N) (hcomp : N ≤ K*T*Q) : 4*K ≤ T ∧ 16*Q*K < N := by
  have hkp : 0<K := by omega
  have hQ32 : 32≤Q := ((by decide : 32≤2^32).trans (Nat.pow_le_pow_left hk 32)).trans hq
  have hQp : 0<Q := by omega
  have hkt : K*Q*(Q*K^31) ≤ K*Q*T := calc
    _ = Q^2*K^32 := by ring
    _ ≤ K*T*Q := hN.trans hcomp
    _ = _ := by ring
  have h1 : K≤K^31 := by simpa using pow_mono hkp (show 1≤31 by decide)
  refine ⟨(Nat.mul_le_mul (by omega : 4≤Q) h1).trans (Nat.le_of_mul_le_mul_left hkt (Nat.mul_pos hkp hQp)),?_⟩
  calc 16*Q*K = Q*(16*K) := by ring
       _ < Q*(Q*K) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) hkp) hQp
       _ ≤ Q*(Q*K^32) := by gcongr; exact h1.trans (pow_mono hkp (by decide))
       _ = Q^2*K^32 := by ring
       _ ≤ _ := hN

/-- The assumed full ideal digits. Crucially U_s is fixed before l is chosen. -/
def FullDigits (S : Finset ℕ) (Q J : ℕ) (θ : ℕ → ℝ) (Z : Finset Point) (w : ℝ) : Prop :=
  ∀ s ∈ S, ∃ U : Finset Point, U.card≤J ∧ Digit s Q (θ s) U Z w

/-- Covered-AP form of the gluing theorem. The only sparseness input is an
exact cardinal bound at each horizontal of the *four-term* signed set. The
conclusion covers the entire AP by translates independent of its index. -/
theorem ideal_glue_ap {Q N T K : ℕ} (hk : 2≤K) (hq : K^32≤Q) (hT : T≤Q^64)
    (hN : Q^2*K^32≤N) (hcomp : N≤K*T*Q) {S : Finset ℕ} (hS : S ⊆ Icc 1 T) (hdens : T≤K*S.card)
    {Z : Finset Point} {θ : ℕ → ℝ} (hfull : FullDigits S Q K θ Z ((K:ℝ)/N))
    (hfib : ∀ x, (fiber ((Z-Z)-(Z-Z)) x).card ≤ K) :
    ∃ d P : ℕ, ∃ σ : ℝ, ∃ V : Finset Point, 0<d ∧ d≤4*K ∧ 0<P ∧ N≤K^8*P ∧ V.card≤K^898 ∧
      ∀ i < P, Covered V (129 • (Z-Z)) ((d:ℤ)*i) (σ*((d:ℝ)*i)) ((K:ℝ)^680/N) := by
  obtain ⟨hfit,hwrap⟩ := scale_facts hk hq hN hcomp
  have hkp : 0<K := by omega
  have hQp : 0<Q := (pow_pos hkp 32).trans_le hq
  have hNp : 0<N := by omega
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQp
  have hNr : (0:ℝ)<N := by exact_mod_cast hNp
  obtain ⟨d,b,H,h0,htop⟩ := divisible_strides hk hq hfit hT hS hdens
  choose! a ha ha' using H.avail
  choose! u hu hdu using hfull
  let φ i := θ (a i+d i)-θ (a i)
  let V i := u (a i+d i)-u (a i)
  let e := 2*((K:ℝ)/N)
  have heg : 0≤e := by dsimp [e]; positivity
  have Hd (i : ℕ) (hi : i ≤ 128) : (V i).card≤K^2 ∧ Digit (d i) Q (φ i) (V i) (Z-Z) e :=
    difference_digit (hu _ (ha' i hi)) (hu _ (ha i hi)) (hdu _ (ha' i hi)) (hdu _ (ha i hi))
  let B := K^5
  let E := 16*(B:ℝ)^2*e/Q
  have hE : 0≤E := by dsimp [E]; positivity
  have hB : (K^2)^2*K ≤ B := by dsimp [B]; apply le_of_eq; ring
  have hw : 8*(Q:ℝ)*e<1 := by
    have hh : 16*(Q:ℝ)*K<N := by exact_mod_cast hwrap
    dsimp [e]; rw [←mul_assoc,mul_div_assoc',div_lt_one hNr]; linarith only [hh]
  have hcar (i : ℕ) (hi : i < 128) : ∃ t : ℕ, 0<t ∧ t≤B ∧
      ZNear ((t:ℝ)*(φ (i+1)-(b i:ℝ)*φ i)) (b i*E) := by
    have hbi := H.base i hi
    have hqi : B^2≤Q/(b i) := by
      apply (Nat.le_div_iff_mul_le hbi.1).mpr
      rw [Nat.mul_comm,show B^2=K^10 by dsimp [B]; ring]
      exact (Nat.le_div_iff_mul_le (pow_pos hkp _)).mp hbi.2
    have hnext := (Hd (i+1) (by omega)).2
    rw [H.next i hi] at hnext
    exact carry_accuracy (Hd (i+1) (by omega)).1 (Hd i hi.le).1 hnext (Hd i hi.le).2 hbi.1 hfib
      hB (pow_pos hkp _) hqi heg hw
  obtain ⟨D,hD,hDB,hc⟩ := clear_carries hE hcar
  let F := (128:ℝ)*((B:ℝ)^128*E)
  have hF : 0≤F := by dsimp [F]; positivity
  obtain ⟨σ,hσ⟩ := backward_slope (E:=(B:ℝ)^128*E) (by positivity) (H.pos _ le_rfl)
    (fun i hi => (H.base i hi).1) H.next (fun i hi => by simpa only [mul_assoc] using hc i hi)
  obtain ⟨A,hA,hap⟩ := box_glue hD hF H.pos (fun i hi => (H.base i hi).2.trans (Nat.div_le_self ..))
    H.next (fun i hi => (Hd i hi).1) (fun i hi => (Hd i hi).2) hσ
  let P := Q*d 128/d 0+1
  have hP : Q*d 128 ≤ d 0*P := (Nat.lt_mul_div_succ _ (H.pos 0 (by decide))).le
  have hsz : N≤K^8*P := calc
    N ≤ K*T*Q := hcomp
    _ ≤ K*(8*K*d 128)*Q := by gcongr
    _ = (8*K^2)*(Q*d 128) := by ring
    _ ≤ (8*K^2)*(d 0*P) := by gcongr
    _ ≤ (8*K^2)*(4*K*P) := by gcongr
    _ = 32*(K^3*P) := by ring
    _ ≤ K^5*(K^3*P) := Nat.mul_le_mul_right _ ((by decide : 32≤2^5).trans (Nat.pow_le_pow_left hk _))
    _ = _ := by ring
  have hcard : A.card ≤ K^898 := calc
    _ ≤ (K^2)^129*D := hA
    _ ≤ (K^2)^129*B^128 := by gcongr
    _ = _ := by dsimp [B]; ring
  have hwidth : (129:ℝ)*(Q*F+e) ≤ (K:ℝ)^680/N := by
    apply (le_div_iff₀ hNr).mpr
    have hkn : (K:ℝ) ≤ (K:ℝ)^651 := by exact_mod_cast (by simpa using pow_mono hkp (show 1≤651 by decide) : K≤K^651)
    have hcon : (129*4098:ℝ) ≤ (K:ℝ)^29 := by
      exact_mod_cast (by decide : 129*4098≤2^29).trans (Nat.pow_le_pow_left hk _)
    calc 129*(Q*F+e)*N = 129*(4096*(K:ℝ)^651+2*K) := by
           dsimp [F,E,e,B]; push_cast; field_simp; ring
         _ ≤ 129*4098*(K:ℝ)^651 := by linarith only [hkn]
         _ ≤ (K:ℝ)^29*(K:ℝ)^651 := by gcongr
         _ = _ := by ring
  refine ⟨d 0,P,σ/D,A,H.pos 0 (by decide),h0,Nat.succ_pos _,hsz,hcard,?_⟩
  intro i hi
  have hx : d 0*i≤Q*d 128 := by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (H.pos 0 (by decide))).mp (Nat.le_of_lt_succ hi)
  have hh := (hap (d 0*i) hx (dvd_mul_right ..)).mono hwidth
  simpa only [Nat.cast_mul] using hh

/-- Global strip with many distinct integer horizontals in a fixed signed
sum. All constants are uniform (a fortiori one may assume K^1024 ≤ Q and
Q² K^1024 ≤ N). The *upper* comparison TQ ≤ KN is not needed. -/
theorem ideal_glue_strip {Q N T K : ℕ} (hk : 2≤K) (hq : K^32≤Q) (hT : T≤Q^64)
    (hN : Q^2*K^32≤N) (hcomp : N≤K*T*Q) {S : Finset ℕ} (hS : S ⊆ Icc 1 T) (hdens : T≤K*S.card)
    {Z : Finset Point} {θ : ℕ → ℝ} (hfull : FullDigits S Q K θ Z ((K:ℝ)/N))
    (hfib : ∀ x, (fiber ((Z-Z)-(Z-Z)) x).card ≤ K) :
    ∃ σ lam : ℝ, N ≤ K^906*(horizontals (strip (129 • (Z-Z)) σ lam ((K:ℝ)^680/N))).card := by
  obtain ⟨d,P,σ,V,hd,_,hP,hsize,hV,h⟩ := ideal_glue_ap hk hq hT hN hcomp hS hdens hfull hfib
  obtain ⟨lam,hs⟩ := strip_of_ap hd hP h
  refine ⟨σ,lam,?_⟩
  calc N ≤ K^8*P := hsize
       _ ≤ K^8*(V.card*_) := Nat.mul_le_mul_left _ hs
       _ ≤ K^8*(K^898*_) := by gcongr
       _ = _ := by rw [←Nat.mul_assoc,←pow_add]

/-- The dense (possibly affinely shifted) true trace on a stride. -/
def DenseTraces (S : Finset ℕ) (Q K : ℕ) (θ : ℕ → ℝ) (G : Finset Point) (w : ℝ) : Prop :=
  ∀ s ∈ S, ∃ L ⊆ Icc (-(Q:ℤ)) Q, Q≤K*L.card ∧ ∃ lam : ℝ,
    ∀ l ∈ L, ∃ p ∈ G, p.1=(s:ℤ)*l ∧ ZNear (θ s*l+lam-p.2) w

/-- Ruzsa-cover the *index interval* by translates of L−L. The affine offset
cancels before summing, so no cost or compatibility assumption on it occurs. -/
theorem trace_to_digit {s Q K : ℕ} (hQ : 0<Q) {L : Finset ℤ} (hL : L ⊆ Icc (-(Q:ℤ)) Q)
    (hdens : Q≤K*L.card) {θ lam w : ℝ} {G : Finset Point}
    (h : ∀ l ∈ L, ∃ p ∈ G, p.1=(s:ℤ)*l ∧ ZNear (θ*l+lam-p.2) w) :
    ∃ U : Finset Point, U.card≤5*K ∧ Digit s Q θ U (G-G) (2*w) := by
  let I := Icc (-(Q:ℤ)) Q
  have hI : (I+L).card ≤ 4*Q+1 := calc
    _ ≤ (Icc (-2*(Q:ℤ)) (2*Q)).card := by
      apply card_le_card
      intro l hl
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hl
      have := mem_Icc.mp ha; have := mem_Icc.mp (hL hb); apply mem_Icc.mpr; omega
    _ = _ := by rw [Int.card_Icc]; omega
  have hLL : L.Nonempty := card_pos.mp (by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hdens; omega)
  have hR : ((I+L).card:ℝ) ≤ ((5*K:ℕ):ℝ)*L.card := by
    exact_mod_cast (hI.trans (show 4*Q+1 ≤ 5*Q by omega)).trans
      ((Nat.mul_le_mul_left 5 hdens).trans_eq (Nat.mul_assoc ..).symm)
  obtain ⟨F,_,hF,hcov⟩ := ruzsa_covering_add hLL hR
  let u (t : ℤ) : Point := ((s:ℤ)*t,θ*t)
  refine ⟨F.image u,card_image_le.trans (by exact_mod_cast hF),?_⟩
  intro l hl
  obtain ⟨t,ht,v,hv,htv⟩ := mem_add.mp (hcov (mem_Icc.mpr (abs_le.mp hl)))
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hv
  obtain ⟨p,hp,hpa,haz⟩ := h a ha
  obtain ⟨q,hq,hqb,hbz⟩ := h b hb
  refine ⟨u t,mem_image.mpr ⟨_,ht,rfl⟩,p-q,sub_mem_sub hp hq,?_,?_⟩
  · simp only [u,Prod.fst_sub,hpa,hqb,←htv]; ring
  · convert haz.sub hbz using 1
    · simp only [u,Prod.snd_sub,←htv,Int.cast_add,Int.cast_sub]; ring
    · ring

/-- Turn all dense traces into the full-digit hypothesis of `ideal_glue_ap`. -/
theorem dense_to_full {S : Finset ℕ} {Q N K : ℕ} (hk : 2≤K) (hQ : 0<Q)
    {G : Finset Point} {θ : ℕ → ℝ} (h : DenseTraces S Q K θ G ((K:ℝ)/N)) :
    FullDigits S Q (K^4) θ (G-G) (((K^4:ℕ):ℝ)/N) := by
  have hk5 : 5*K≤K^4 := calc
    5*K ≤ K^3*K := Nat.mul_le_mul_right _ ((by decide : 5≤2^3).trans (Nat.pow_le_pow_left hk _))
    _ = _ := by ring
  intro s hs
  obtain ⟨L,hL,hd,lam,htr⟩ := h s hs
  obtain ⟨U,hu,hdig⟩ := trace_to_digit hQ hL hd htr
  refine ⟨U,hu.trans hk5,fun l hl => (hdig l hl).mono ?_⟩
  rw [mul_div_assoc']; gcongr; exact_mod_cast (by omega : 2*K≤K^4)

/-- These are fixed ordinary signed iterates of the trace graph. -/
def traceDiff (G : Finset Point) := (G-G)-(G-G)
def traceSum (G : Finset Point) := 129 • traceDiff G

/-- Dense-trace form. Only the literal all-horizontal fiber card of the
specified eight-term iterate needs to be supplied here. -/
theorem dense_glue_strip {Q N T K : ℕ} (hk : 2≤K) (hq : K^128≤Q) (hT : T≤Q^64)
    (hN : Q^2*K^128≤N) (hcomp : N≤K*T*Q) {S : Finset ℕ} (hS : S ⊆ Icc 1 T) (hdens : T≤K*S.card)
    {G : Finset Point} {θ : ℕ → ℝ} (htr : DenseTraces S Q K θ G ((K:ℝ)/N))
    (hfib : ∀ x, (fiber (traceDiff G-traceDiff G) x).card ≤ K) :
    ∃ σ lam : ℝ, N ≤ K^3624*(horizontals (strip (traceSum G) σ lam ((K:ℝ)^2720/N))).card := by
  have hkp : 0<K := by omega
  have hK : K ≤ K^4 := by simpa using pow_mono hkp (show 1≤4 by decide)
  have hq' := dense_to_full hk ((pow_pos hkp 128).trans_le hq) htr
  obtain ⟨σ,lam,h⟩ := ideal_glue_strip (K:=K^4) (hk.trans hK) (by rwa [←pow_mul]) hT
    (by rwa [←pow_mul]) (hcomp.trans (by gcongr)) hS (hdens.trans (by gcongr)) hq' (fun x => (hfib x).trans hK)
  rw [←pow_mul,Nat.cast_pow,←pow_mul,show 4*906=3624 by rfl,show 4*680=2720 by rfl] at h
  exact ⟨σ,lam,h⟩

theorem strip_spec {G : Finset Point} {σ lam w : ℝ} {p : Point} (hp : p ∈ strip G σ lam w) :
    ZNear (p.2-σ*(p.1:ℝ)-lam) w := (mem_filter.mp hp).2

theorem strip_mono {G : Finset Point} {σ lam w w' : ℝ} (h : w≤w') : strip G σ lam w ⊆ strip G σ lam w' :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.mono h⟩

/-- Return a strip on Y to an ordinary strip on X. The bound counts distinct
horizontals even when X is multivalued. -/
theorem transfer_strip {X Y : Finset Point} {σ lam w : ℝ} {J : ℕ} (hY : Y.Nonempty)
    (h : ∀ p ∈ Y, ZNear (p.2-σ*(p.1:ℝ)-lam) w) (hXY : (X+Y).card ≤ J*Y.card) :
    ∃ c : ℝ, (horizontals X).card ≤ J*(horizontals (strip X σ c (2*w))).card := by
  obtain ⟨F,_,hF,hcov⟩ := ruzsa_covering_add hY (by exact_mod_cast hXY : ((X+Y).card:ℝ) ≤ (J:ℝ)*Y.card)
  have hp (x : ℤ) (hx : x∈horizontals X) : ∃ p ∈ X, p.1=x := mem_image.mp hx
  choose! p hp hpx using hp
  have found (x : ℤ) (hx : x∈horizontals X) : ∃ f ∈ F,
      ZNear ((p x).2-σ*(x:ℝ)-(f.2-σ*(f.1:ℝ))) (2*w) := by
    obtain ⟨f,hf,v,hv,he⟩ := mem_add.mp (hcov (hp x hx))
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hv
    refine ⟨f,hf,?_⟩
    rw [show (x:ℝ) = ((p x).1:ℝ) by rw [hpx x hx],←he]
    convert (h a ha).sub (h b hb) using 1
    · simp only [Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,Int.cast_add,Int.cast_sub]; ring
    · ring
  choose! f hf he using found
  rcases (horizontals X).eq_empty_or_nonempty with hz|hne
  · exact ⟨0,by simp [hz]⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨c,_,L,hL,hd,hcol⟩ := popular (show F.Nonempty from ⟨f x,hf x hx⟩) f hf
  refine ⟨c.2-σ*(c.1:ℝ),hd.trans (Nat.mul_le_mul (by exact_mod_cast hF) (card_le_card ?_))⟩
  intro x hx
  have hz := he x (hL hx); rw [hcol x hx] at hz
  exact mem_image.mpr ⟨p x,mem_filter.mpr ⟨hp x (hL hx),by rwa [hpx x (hL hx)]⟩,hpx x (hL hx)⟩

set_option maxRecDepth 8192 in
/-- An explicit end-to-end dense-trace-to-original-graph result. Besides the
exact carry fiber bound, only `|X + traceSum G| ≤ K*N` and horizontal density
of X are used; no translate coverage of X is postulated. -/
theorem dense_glue_original {Q N T K : ℕ} (hk : 2≤K) (hq : K^128≤Q) (hT : T≤Q^64)
    (hN : Q^2*K^128≤N) (hcomp : N≤K*T*Q) {S : Finset ℕ} (hS : S ⊆ Icc 1 T) (hdens : T≤K*S.card)
    {G X : Finset Point} {θ : ℕ → ℝ} (htr : DenseTraces S Q K θ G ((K:ℝ)/N))
    (hfib : ∀ x, (fiber (traceDiff G-traceDiff G) x).card ≤ K)
    (hx : N ≤ K*(horizontals X).card) (hg : (X+traceSum G).card ≤ K*N) :
    ∃ σ lam : ℝ, N ≤ K^3626*(horizontals (strip X σ lam ((K:ℝ)^2721/N))).card := by
  obtain ⟨σ,lam,hs⟩ := dense_glue_strip hk hq hT hN hcomp hS hdens htr hfib
  let w := (K:ℝ)^2720/N
  let Y := strip (traceSum G) σ lam w
  have hkp : 0<K := by omega
  have hQp := (pow_pos hkp 128).trans_le hq
  have hNp := (Nat.mul_pos (pow_pos hQp 2) (pow_pos hkp 128)).trans_le hN
  have hsz : N ≤ K^3624*Y.card := hs.trans (Nat.mul_le_mul_left _ card_image_le)
  have hY : Y.Nonempty := card_pos.mp (by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hsz; omega)
  have hsum : (X+Y).card ≤ K^3625*Y.card := calc
    _ ≤ (X+traceSum G).card := card_le_card (add_subset_add_left (filter_subset ..))
    _ ≤ K*N := hg
    _ ≤ K*(K^3624*_) := Nat.mul_le_mul_left K hsz
    _ = _ := by ring
  have inside (p : Point) (hp : p∈Y) : ZNear (p.2-σ*(p.1:ℝ)-lam) w :=
    strip_spec (G:=traceSum G) (σ:=σ) (lam:=lam) (w:=w) (p:=p) hp
  obtain ⟨c,hc⟩ := transfer_strip (X:=X) (J:=K^3625) hY inside hsum
  have he : 2*w ≤ (K:ℝ)^2721/N := by
    dsimp [w]; rw [mul_div_assoc',pow_succ]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (2:ℝ)≤K) (pow_nonneg (Nat.cast_nonneg K (α:=ℝ)) 2720)]
  have sub : (horizontals (strip X σ c (2*w))).card ≤ (horizontals (strip X σ c ((K:ℝ)^2721/N))).card :=
    card_le_card (image_subset_image (strip_mono he))
  refine ⟨σ,c,?_⟩
  calc N ≤ K*(horizontals X).card := hx
       _ ≤ K*(K^3625*_) := Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ sub))
       _ = _ := by ring

/-- Pack one translate of the entire fiber for each distinct horizontal of X.
The projection is only used to recover the index of the translate, so this
works for multigraphs, not just single-valued graphs. -/
theorem fiber_packing (W X : Finset Point) (t : ℤ) :
    (fiber W t).card*(horizontals X).card ≤ (X+W).card := by
  have sec (x : ℤ) (hx : x∈horizontals X) : ∃ p ∈ X, p.1=x := mem_image.mp hx
  choose! p hp hpx using sec
  rw [←card_product]
  apply card_le_card_of_injOn (fun z : Point × ℤ => p z.2 + z.1)
  · rintro ⟨a,x⟩ h
    obtain ⟨ha,hx⟩ := mem_product.mp h
    exact add_mem_add (hp x hx) (mem_filter.mp ha).1
  · rintro ⟨a,x⟩ ha ⟨b,y⟩ hb eq
    obtain ⟨ha,hx⟩ := mem_product.mp ha; obtain ⟨hb,hy⟩ := mem_product.mp hb
    change p x+a=p y+b at eq
    have same : (p x).1+a.1 = (p y).1+b.1 := congrArg Prod.fst eq
    rw [hpx x hx,hpx y hy,(mem_filter.mp ha).2,(mem_filter.mp hb).2] at same
    obtain rfl := add_right_cancel same
    exact Prod.ext (add_left_cancel eq) rfl

theorem fiber_bound {W X : Finset Point} {N K J : ℕ} (hN : 0<N) (hX : N≤K*(horizontals X).card)
    (hW : (X+W).card ≤ J*N) (t : ℤ) : (fiber W t).card ≤ J*K := by
  have hp : 0<(horizontals X).card := by
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hX; omega
  apply Nat.le_of_mul_le_mul_right _ hp
  calc (fiber W t).card*(horizontals X).card ≤ _ := fiber_packing ..
       _ ≤ J*N := hW
       _ ≤ J*(K*(horizontals X).card) := Nat.mul_le_mul_left _ hX
       _ = _ := (Nat.mul_assoc ..).symm

theorem DenseTraces.mono {S : Finset ℕ} {Q K K' : ℕ} {θ : ℕ → ℝ} {G : Finset Point} {w w' : ℝ}
    (h : DenseTraces S Q K θ G w) (hK : K≤K') (he : w≤w') : DenseTraces S Q K' θ G w' := by
  intro s hs
  obtain ⟨L,hL,hd,c,hp⟩ := h s hs
  refine ⟨L,hL,hd.trans (Nat.mul_le_mul_right _ hK),c,?_⟩
  intro l hl; obtain ⟨p,hp,hx,hy⟩ := hp l hl
  exact ⟨p,hp,hx,hy.mono he⟩

/-- An interface with *only cardinalities of two ordinary mixed iterates*,
no all-fibers input. In particular there is no bound assumed for the fiber
of an already straightened or idealized graph. -/
theorem sparse_glue_original {Q N T K : ℕ} (hk : 2≤K) (hq : K^256≤Q) (hT : T≤Q^64)
    (hN : Q^2*K^256≤N) (hcomp : N≤K*T*Q) {S : Finset ℕ} (hS : S ⊆ Icc 1 T) (hdens : T≤K*S.card)
    {G X : Finset Point} {θ : ℕ → ℝ} (htr : DenseTraces S Q K θ G ((K:ℝ)/N))
    (hx : N ≤ K*(horizontals X).card) (hc : (X+(traceDiff G-traceDiff G)).card ≤ K*N)
    (hg : (X+traceSum G).card ≤ K*N) :
    ∃ σ lam : ℝ, N ≤ K^7252*(horizontals (strip X σ lam ((K:ℝ)^5442/N))).card := by
  have hkp : 0<K := by omega
  have hK : K≤K^2 := by simpa using pow_mono hkp (show 1≤2 by decide)
  have hQp := (pow_pos hkp 256).trans_le hq
  have hNp := (Nat.mul_pos (pow_pos hQp 2) (pow_pos hkp 256)).trans_le hN
  have hf (x : ℤ) : (fiber (traceDiff G-traceDiff G) x).card ≤ K^2 := by
    simpa only [pow_two] using fiber_bound hNp hx hc x
  obtain ⟨σ,lam,h⟩ := dense_glue_original (K:=K^2) (hk.trans hK) (by rwa [←pow_mul]) hT
    (by rwa [←pow_mul]) (hcomp.trans (by gcongr)) hS (hdens.trans (by gcongr))
    (htr.mono hK (by gcongr)) hf (hx.trans (by gcongr)) (hg.trans (by gcongr))
  rw [←pow_mul,Nat.cast_pow,←pow_mul,show 2*3626=7252 by rfl,show 2*2721=5442 by rfl] at h
  exact ⟨σ,lam,h⟩

/-- Plünnecke–Ruzsa in natural-cardinal form for ordinary signed iterates. -/
theorem signed_card {X : Finset Point} {K : ℕ} (hX : X.Nonempty) (h : (X+X).card ≤ K*X.card)
    (m n : ℕ) : (m • X - n • X).card ≤ K^(m+n)*X.card := by
  have hc : (0:ℚ≥0)<X.card := by exact_mod_cast card_pos.mpr hX
  have hr : ((X+X).card:ℚ≥0)/X.card ≤ K := (div_le_iff₀ hc).mpr (by exact_mod_cast h)
  have hh := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX X m n
  exact_mod_cast hh.trans (show _ ≤ (K:ℚ≥0)^(m+n)*X.card by gcongr)

private theorem diff_symm (G : Finset Point) : -(G-G) = G-G := by
  rw [sub_eq_add_neg,neg_add_rev,neg_neg]

private theorem traceDiff_eq (G : Finset Point) : traceDiff G = 2 • (G-G) := by
  rw [traceDiff,sub_eq_add_neg _ (G-G),diff_symm,two_nsmul]

private theorem traceSum_eq (G : Finset Point) : traceSum G = 258 • (G-G) := by
  rw [traceSum,traceDiff_eq,smul_smul]; rfl

private theorem traceCarry_eq (G : Finset Point) : traceDiff G - traceDiff G = 4 • (G-G) := by
  rw [traceDiff_eq, sub_eq_add_neg,←neg_nsmul,diff_symm,←add_nsmul]

theorem mixed_iterate_card {G X U : Finset Point} {a b K N : ℕ} (hX : X.Nonempty)
    (hg : G ⊆ U+(a • X-b • X)) (hu : U.card≤K) (hdbl : (X+X).card ≤ K*X.card)
    (hs : X.card ≤ K*N) (n : ℕ) :
    (X+n • (G-G)).card ≤ K^(2*n*(a+b+1)+2)*N := by
  let P := U+(a • X-b • X)
  have eq : P-P = (U-U)+(a+b) • (X-X) := by
    simp only [P,sub_eq_add_neg,neg_add_rev,neg_neg,nsmul_add,add_nsmul,←neg_nsmul,add_comm,add_assoc,add_left_comm]
  let t := n*(a+b)
  have eq' : X+n • (P-P) = n • (U-U)+((t+1) • X-t • X) := by
    rw [eq,nsmul_add,smul_smul,succ_nsmul,sub_eq_add_neg X X,nsmul_add,neg_nsmul,sub_eq_add_neg (t • X+X)]
    change X+(_+(t • X + -(t • X))) = _
    simp only [add_comm,add_assoc,add_left_comm]
  have hmenu : (n • (U-U)).card ≤ K^(2*n) := card_nsmul_le.trans
    ((Nat.pow_le_pow_left (card_sub_le.trans (Nat.mul_le_mul hu hu)) n).trans_eq (by rw [←pow_two,←pow_mul]))
  calc (X+n • (G-G)).card ≤ (X+n • (P-P)).card :=
         card_le_card (add_subset_add_left (nsmul_subset_nsmul_left (sub_subset_sub hg hg)))
       _ ≤ (n • (U-U)).card*((t+1) • X-t • X).card := by rw [eq']; exact card_add_le
       _ ≤ K^(2*n)*(K^(t+1+t)*X.card) := Nat.mul_le_mul hmenu (signed_card hX hdbl _ _)
       _ ≤ K^(2*n)*(K^(t+1+t)*(K*N)) := by gcongr
       _ = K^(2*n+(t+1+t)+1)*N := by rw [pow_succ,pow_add]; ring
       _ = _ := by congr 2; dsimp [t]; ring

/-- Original-doubling form with **one exponent**, depending only on the
fixed signed iterate orders `a,b`. The true trace set may even be contained
in K translates of aX−bX. For a literal signed sum take U={0}. No hypothesis
on the cardinality, fibers or doubling of any other iterate is needed. -/
theorem gluing_of_doubling (a b : ℕ) : ∃ C : ℕ, ∀ {Q N T K : ℕ}, 2≤K → K^C≤Q →
    T≤Q^64 → Q^2*K^C≤N → N≤K*T*Q → ∀ {S : Finset ℕ}, S ⊆ Icc 1 T → T≤K*S.card →
    ∀ {G X U : Finset Point} {θ : ℕ → ℝ}, DenseTraces S Q K θ G ((K:ℝ)/N) →
    G ⊆ U+(a • X-b • X) → U.card≤K → N≤K*(horizontals X).card → X.card≤K*N →
    (X+X).card≤K*X.card → ∃ σ lam : ℝ, N≤K^C*(horizontals (strip X σ lam ((K:ℝ)^C/N))).card := by
  let p := 516*(a+b+1)+2
  let C := p*7252
  refine ⟨C,?_⟩
  intro Q N T K hk hq hT hN hcomp S hS hdens G X U θ htr hg hu hx hs hdbl
  let L := K^p
  have hkp : 0<K := by omega
  have hL : K≤L := by simpa [L] using pow_mono hkp (show 1≤p by dsimp [p]; omega)
  have hpow : L^256 ≤ K^C := by
    dsimp [L,C]; rw [←pow_mul]; exact pow_mono hkp (Nat.mul_le_mul_left _ (by decide))
  have hNp := (Nat.mul_pos (pow_pos ((pow_pos hkp C).trans_le hq) 2) (pow_pos hkp C)).trans_le hN
  have hX : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with h|h
    · simp [h,horizontals] at hx; omega
    · exact h
  have hv (n : ℕ) (hn : n≤258) : (X+n • (G-G)).card≤L*N := by
    refine (mixed_iterate_card hX hg hu hdbl hs n).trans (Nat.mul_le_mul_right _ (pow_mono hkp ?_))
    change 2*n*(a+b+1)+2 ≤ 516*(a+b+1)+2
    gcongr; omega
  obtain ⟨σ,lam,hh⟩ := sparse_glue_original (K:=L) (hk.trans hL) (hpow.trans hq) hT
    ((Nat.mul_le_mul_left _ hpow).trans hN) (hcomp.trans (by gcongr)) hS (hdens.trans (by gcongr))
    (htr.mono hL (by gcongr)) (hx.trans (by gcongr)) (by rw [traceCarry_eq]; exact hv 4 (by decide))
    (by rw [traceSum_eq]; exact hv 258 le_rfl)
  dsimp only [L] at hh; rw [←pow_mul,Nat.cast_pow,←pow_mul] at hh
  have he : (K:ℝ)^(p*5442)/N ≤ (K:ℝ)^C/N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast pow_mono hkp (Nat.mul_le_mul_left p (show 5442≤7252 by decide))
  refine ⟨σ,lam,hh.trans (Nat.mul_le_mul_left (K^C) (card_le_card (image_subset_image (strip_mono he))))⟩

#print axioms ideal_glue_ap
#print axioms ideal_glue_strip
#print axioms dense_glue_original
#print axioms sparse_glue_original
#print axioms gluing_of_doubling

end
end P773Glue
