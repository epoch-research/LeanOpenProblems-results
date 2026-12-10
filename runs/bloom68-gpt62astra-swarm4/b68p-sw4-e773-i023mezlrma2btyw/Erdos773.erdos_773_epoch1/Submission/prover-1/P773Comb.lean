import FormalConjecturesUtil

/-!
# Reciprocal-comb elimination

`reciprocal_comb_card` gives a uniform exponent for a single-phase subset of
a dense reciprocal comb. `reciprocal_comb_16384` exposes one exponent, using
an equivalent finite-cover formulation of the literal real curvature fibers.

The short parallelogram supplies a fixed horizontal and a repeated ordinate.
Interpolating its cleared degree-eight equations at *offsets* determines the
leading and fourth coefficients to sufficient precision for integer snapping.
A second, macroscopic parallelogram uses the third difference of `1/x²` to
recover the required `1/N` scale. No bounds on the integer aliases are needed.
-/
namespace P773Comb
open Finset
open scoped Classical

def ZNear (x e : ℝ) := ∃ n : ℤ, |x-(n:ℝ)| ≤ e

def FiberMenu (K : ℕ) (J : Finset ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ t : ℤ, ∃ S : Finset ℝ, S.card ≤ K ∧
    ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, ∀ d ∈ J,
      (a:ℤ)^2-b^2-c^2+d^2=t → z a-z b-z c+z d ∈ S

def rect {R : Type*} [Sub R] [Add R] (f : ℕ → R) (b u v : ℕ) : R :=
  f b - f (b+u) - f (b+v) + f (b+u+v)

structure Vert (J : Finset ℕ) (b u v : ℕ) : Prop where
  base : b ∈ J
  right : b+u ∈ J
  up : b+v ∈ J
  corner : b+u+v ∈ J

theorem best {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ a ∈ s, ∑ i ∈ s, f i ≤ s.card*f a := by
  obtain ⟨a, ha, h⟩ := s.exists_max_image f hs
  exact ⟨a, ha, s.sum_le_card_nsmul f _ h⟩

theorem color {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (ht : t.Nonempty) (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ b ∈ t, ∃ a ⊆ s, s.card ≤ t.card*a.card ∧ ∀ x ∈ a, f x = b := by
  obtain ⟨b,hb,h⟩ := best t ht (fun b => (s.filter fun x => f x=b).card)
  rw [← card_eq_sum_card_fiberwise hf] at h
  exact ⟨b,hb,_,filter_subset ..,h,fun x hx => (mem_filter.mp hx).2⟩

/-- Pick a popular positive shift, a multiple of `R` with small quotient.
Bad bases are the last element of their residue/block cell. -/
theorem pick_shift {M P R : ℕ} (hP : 2 ≤ P) (hR : 0 < R) (hfit : R*(8*P) ≤ M)
    (S : Finset ℕ) (hle : ∀ b ∈ S, b ≤ M) (hd : M ≤ P*S.card) :
    ∃ u : ℕ, ∃ T : Finset ℕ, R ≤ u ∧ u ≤ R*(8*P) ∧ M ≤ P^6*T.card ∧
      ∀ x ∈ T, x ∈ S ∧ x+u ∈ S := by
  let L := 8*P
  have hL : 0 < L := by dsimp [L]; omega
  let cell (x : ℕ) := (x%R,x/R/L)
  let boxes := range R ×ˢ range (M/R/L+1)
  let steps := Icc 1 L
  let good := S.filter (fun x => ∃ j ∈ steps, x+R*j ∈ S)
  let bad := S \ good
  have hbad : bad.card ≤ boxes.card := by
    apply card_le_card_of_injOn cell
    · intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hR), mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (hle _ (mem_sdiff.mp hx).1))))⟩
    · have sep {x y : ℕ} (hx : x ∈ bad) (hy : y ∈ bad) (hxy : x < y) (he : cell x=cell y) : False := by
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
        apply (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, y/R-x/R,
          mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩)
        have eq : x+R*(y/R-x/R)=y := by rw [Nat.mul_sub]; omega
        rw [eq]; exact (mem_sdiff.mp hy).1
      intro x hx y hy he
      rcases lt_trichotomy x y with h|h|h
      · exact (sep hx hy h he).elim
      · exact h
      · exact (sep hy hx h he.symm).elim
  have hcount : boxes.card*L ≤ 2*M := by
    change R*L ≤ M at hfit
    have hdiv := Nat.div_mul_le_self (M/R) L
    have hmain : R*((M/R/L)*L) ≤ M := (Nat.mul_le_mul_left R hdiv).trans (Nat.mul_div_le M R)
    simp only [boxes,card_product,card_range]
    calc R*(M/R/L+1)*L = R*((M/R/L)*L)+R*L := by ring
         _ ≤ _ := by omega
  have split := card_sdiff_add_card_eq_card (show good ⊆ S from filter_subset ..)
  have hmass : M ≤ 2*P*good.card := by
    have hh := (Nat.mul_le_mul_right L hbad).trans hcount
    change (S \ good).card + good.card = S.card at split
    change (S \ good).card*(8*P) ≤ 2*M at hh
    rw [← split, Nat.mul_add] at hd
    linarith only [hh, hd]
  have hnon : 0 < M := lt_of_lt_of_le (Nat.mul_pos hR hL) hfit
  have hst : steps.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hL⟩⟩
  obtain ⟨j,hj,hj'⟩ := best steps hst (fun j => (good.filter fun x => x+R*j ∈ S).card)
  let T := good.filter fun x => x+R*j ∈ S
  have hmany : good.card ≤ L*T.card := calc
    _ = good.card • (1:ℕ) := by simp
    _ ≤ ∑ x ∈ good, (steps.filter fun j => x+R*j ∈ S).card := by
      apply card_nsmul_le_sum; intro x hx
      obtain ⟨j,hj,h⟩ := (mem_filter.mp hx).2
      exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hj,h⟩⟩
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x j => x+R*j ∈ S)
    _ ≤ _ := by simpa [steps,T,bipartiteBelow] using hj'
  have hpow : 2*P*L ≤ P^6 := calc
    _ = 16*P^2 := by dsimp [L]; ring
    _ ≤ P^4*P^2 := Nat.mul_le_mul_right _ ((by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_left hP 4))
    _ = _ := by ring
  have hsz := hmass.trans (Nat.mul_le_mul_left (2*P) hmany)
  rw [← Nat.mul_assoc] at hsz
  exact ⟨R*j,T,Nat.le_mul_of_pos_right _ (mem_Icc.mp hj).1,Nat.mul_le_mul_left _ (mem_Icc.mp hj).2,
    hsz.trans (Nat.mul_le_mul_right _ hpow), fun x hx => ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩⟩

/-- At a short scale pick shifts bounded by `8P`; at a long scale pick shifts
at least `M/(16P)`. The density price is the same in either case. -/
theorem shift_scale {M P : ℕ} (hP : 2 ≤ P) (hm : 8*P ≤ M) (long : Bool)
    (S : Finset ℕ) (hle : ∀ b ∈ S, b ≤ M) (hd : M ≤ P*S.card) :
    ∃ u : ℕ, ∃ T : Finset ℕ, 0 < u ∧ (if long then M ≤ 16*P*u else u ≤ 8*P) ∧
      M ≤ P^6*T.card ∧ ∀ x ∈ T, x ∈ S ∧ x+u ∈ S := by
  cases long with
  | false =>
    obtain ⟨u,T,hu,hl,h⟩ := pick_shift hP (by decide : 0<1) (by simpa using hm : 1*(8*P) ≤ M) S hle hd
    exact ⟨u,T,hu,by simpa using hl,h⟩
  | true =>
    let R := M/(8*P)
    have hR : 0 < R := Nat.div_pos hm (by omega)
    obtain ⟨u,T,hu,_,h⟩ := pick_shift hP hR (Nat.div_mul_le_self ..) S hle hd
    have hb := Nat.lt_mul_div_succ M (show 0<8*P by omega)
    change M < 8*P*(R+1) at hb
    refine ⟨u,T,hR.trans_le hu,?_,h⟩
    change M ≤ 16*P*u
    calc M ≤ 8*P*(R+1) := hb.le
         _ ≤ 8*P*(2*u) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring

/-- Two shift selections and then one application of the horizontal menu. -/
theorem rectangles {M P K : ℕ} {J : Finset ℕ} {z : ℕ → ℝ} (menu : FiberMenu K J z)
    (hP : 2 ≤ P) (hKP : K ≤ P) (hm : 8*P^6 ≤ M) (long : Bool)
    (S : Finset ℕ) (hsub : S ⊆ J) (hle : ∀ b ∈ S, b ≤ M) (hd : M ≤ P*S.card) :
    ∃ u v : ℕ, ∃ B : Finset ℕ, ∃ H : ℝ, 0<u ∧ 0<v ∧
      (if long then M ≤ 16*P^6*u ∧ M ≤ 16*P^6*v else u ≤ 8*P^6 ∧ v ≤ 8*P^6) ∧
      M ≤ P^37*B.card ∧ ∀ b ∈ B, Vert S b u v ∧ rect z b u v = H := by
  have hpow : P ≤ P^6 := by simpa using Nat.pow_le_pow_right (by omega : 0<P) (show 1≤6 by decide)
  have hm' := (Nat.mul_le_mul_left 8 hpow).trans hm
  obtain ⟨u,T,hu,hsu,hdT,hT⟩ := shift_scale hP hm' long S hle hd
  obtain ⟨v,B,hv,hsv,hdB,hB⟩ := shift_scale (hP.trans hpow) hm long T (fun b hb => hle _ (hT _ hb).1) hdT
  have hvtx (b : ℕ) (hb : b ∈ B) : Vert S b u v := by
    obtain ⟨h,h'⟩ := hB _ hb
    exact ⟨(hT _ h).1,(hT _ h).2,(hT _ h').1,by simpa only [Nat.add_right_comm b v u] using (hT _ h').2⟩
  obtain ⟨A,hA,ha⟩ := menu (2*(u:ℤ)*v)
  have hmem (b : ℕ) (hb : b ∈ B) : rect z b u v ∈ A := by
    have V := hvtx _ hb
    apply ha _ (hsub V.base) _ (hsub V.right) _ (hsub V.up) _ (hsub V.corner)
    push_cast; ring
  have hM : 0 < M := by omega
  have hBpos : 0 < B.card := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hdB; omega
  obtain ⟨b,hb⟩ := card_pos.mp hBpos
  obtain ⟨H,_,B',hsub',hsz,hval⟩ := color ⟨_,hmem _ hb⟩ (fun b => rect z b u v) hmem
  refine ⟨u,v,B',H,hu,hv,?_,?_,fun b h => ⟨hvtx _ (hsub' h),hval _ h⟩⟩
  · cases long <;> simp only [Bool.false_eq_true,if_false,if_true] at hsu hsv ⊢
    · exact ⟨hsu.trans (Nat.mul_le_mul_left 8 hpow),hsv⟩
    · exact ⟨hsu.trans (by gcongr),hsv⟩
  · calc M ≤ (P^6)^6*B.card := hdB
         _ ≤ (P^6)^6*(P*B'.card) := Nat.mul_le_mul_left _ (hsz.trans (Nat.mul_le_mul_right _ (hA.trans hKP)))
         _ = _ := by ring

/-- Nine points in one short block; their offsets, not their absolute sizes,
are used in the interpolation matrix. -/
theorem nodes {M P : ℕ} (hp : 0 < P) (hm : 32*P ≤ M) (S : Finset ℕ)
    (hle : ∀ b ∈ S, b ≤ M) (hd : M ≤ P*S.card) :
    ∃ a : ℕ, ∃ x : Fin 9 → ℕ, Function.Injective x ∧ (∀ i, x i ≤ 32*P) ∧
      (∀ i, a+x i ∈ S) := by
  let L := 32*P
  let d := M/L
  have hL : 0<L := by dsimp [L]; omega
  have hh : 0<d := Nat.div_pos hm hL
  have hc : (d+1)*8 < S.card := by
    by_contra! hn
    have h := hd.trans (Nat.mul_le_mul_left P hn)
    have hlt : (d+1)*8 < 32*d := by omega
    have := h.trans_lt (Nat.mul_lt_mul_of_pos_left hlt hp)
    have he : P*(32*d)=d*L := by dsimp [L]; ring
    rw [he] at this
    exact (this.not_ge (Nat.div_mul_le_self ..))
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := S) (t := range (d+1))
    (f := fun x => x/L) (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hle x hx))))
    (by simpa using hc)
  let F := S.filter (fun x => x/L=b)
  let f := F.orderEmbOfCardLe (show 9 ≤ F.card from hb)
  have hf (i : Fin 9) : f i ∈ F := F.orderEmbOfCardLe_mem _ i
  have hb' (i : Fin 9) : f i / L = b := (mem_filter.mp (hf i)).2
  let x (i : Fin 9) := f i % L
  have eq (i : Fin 9) : b*L+x i=f i := by
    simpa [x,hb' i,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div (f i) L
  exact ⟨b*L,x, fun i j hij => f.injective (by rw [←eq i,←eq j,hij]),
    fun i => (Nat.mod_lt _ hL).le,fun i => eq i ▸ (mem_filter.mp (hf i)).1⟩

open Matrix
open scoped Matrix

theorem ZNear.mono {x e e' : ℝ} (h : ZNear x e) (he : e ≤ e') : ZNear x e' :=
  let ⟨n,hn⟩ := h; ⟨n,hn.trans he⟩

theorem ZNear.neg {x e : ℝ} (h : ZNear x e) : ZNear (-x) e := by
  obtain ⟨n,hn⟩ := h
  exact ⟨-n,by simpa only [Int.cast_neg,neg_sub_neg,abs_sub_comm] using hn⟩

theorem ZNear.sub {x y e f : ℝ} (h : ZNear x e) (h' : ZNear y f) : ZNear (x-y) (e+f) := by
  obtain ⟨m,hm⟩ := h; obtain ⟨n,hn⟩ := h'
  refine ⟨m-n,?_⟩; push_cast
  calc |x-y-(m-n)| = |(x-m)-(y-n)| := by ring_nf
       _ ≤ _ := (abs_sub ..).trans (add_le_add hm hn)

theorem ZNear.add {x y e f : ℝ} (h : ZNear x e) (h' : ZNear y f) : ZNear (x+y) (e+f) := by
  simpa only [sub_neg_eq_add] using h.sub h'.neg

def den {R : Type*} [CommRing R] (x u v : R) := x^2*(x+u)^2*(x+v)^2*(x+u+v)^2

def ali {R : Type*} [CommRing R] (x u v j k l m : R) :=
  j*(x+u)^2*(x+v)^2*(x+u+v)^2 - k*x^2*(x+v)^2*(x+u+v)^2 -
  l*x^2*(x+u)^2*(x+u+v)^2 + m*x^2*(x+u)^2*(x+v)^2

def num {R : Type*} [CommRing R] (x u v : R) := ali x u v 1 1 1 1

theorem num_eq {R : Type*} [CommRing R] (x u v : R) : num x u v =
    u*v*(6*x^4+12*(u+v)*x^3+(8*u^2+18*u*v+8*v^2)*x^2+
    (2*u^3+8*u^2*v+8*u*v^2+2*v^3)*x+u*v*(u+v)^2) := by unfold num ali; ring

/-- The single-curvature equations after clearing all four squares. -/
theorem clear_error {M b u v : ℕ} {z : ℕ → ℝ} {j : ℕ → ℤ} {lam W : ℝ}
    (hm : b+u+v ≤ M) (he : ∀ k ∈ ({b,b+u,b+v,b+u+v} : Finset ℕ),
      |(k:ℝ)^2*z k-lam-j k| ≤ W) :
    |rect z b u v * den (b:ℝ) u v - lam*num (b:ℝ) u v -
      ((ali (b:ℤ) u v (j b) (j (b+u)) (j (b+v)) (j (b+u+v)):ℤ):ℝ)| ≤ 4*(M:ℝ)^6*W := by
  let e (k : ℕ) := (k:ℝ)^2*z k-lam-j k
  have eq : rect z b u v * den (b:ℝ) u v - lam*num (b:ℝ) u v -
      ((ali (b:ℤ) u v (j b) (j (b+u)) (j (b+v)) (j (b+u+v)):ℤ):ℝ) =
      ali (b:ℝ) u v (e b) (e (b+u)) (e (b+v)) (e (b+u+v)) := by
    dsimp [rect,den,num,ali,e]; push_cast; ring
  rw [eq]
  have bv : (b:ℝ)+u+v ≤ M := by exact_mod_cast hm
  have bu : (b:ℝ)+u ≤ M := by linarith [Nat.cast_nonneg v (α:=ℝ)]
  have bw : (b:ℝ)+v ≤ M := by linarith [Nat.cast_nonneg u (α:=ℝ)]
  have bb : (b:ℝ) ≤ M := by linarith [Nat.cast_nonneg u (α:=ℝ)]
  have bound {k : ℕ} {x y t : ℝ} (hk : |e k| ≤ W) (hx : x ≤ M) (hy : y ≤ M) (ht : t ≤ M)
      (h₁ : 0≤x) (h₂ : 0≤y) (h₃ : 0≤t) : |e k*x^2*y^2*t^2| ≤ (M:ℝ)^6*W := by
    have hW := (abs_nonneg _).trans hk
    simp only [abs_mul,abs_pow,abs_of_nonneg h₁,abs_of_nonneg h₂,abs_of_nonneg h₃]
    calc _ ≤ W*(M:ℝ)^2*(M:ℝ)^2*(M:ℝ)^2 := by gcongr
         _ = _ := by ring
  have h₀ := bound (he b (by simp)) bu bw bv (by positivity) (by positivity) (by positivity)
  have h₁ := bound (he (b+u) (by simp)) bb bw bv (by positivity) (by positivity) (by positivity)
  have h₂ := bound (he (b+v) (by simp)) bb bu bv (by positivity) (by positivity) (by positivity)
  have h₃ := bound (he (b+u+v) (by simp)) bb bu bw (by positivity) (by positivity) (by positivity)
  unfold ali
  grw [abs_add_le, abs_sub, abs_sub, h₀,h₁,h₂,h₃]; ring_nf; rfl

/-- An integer Vandermonde with *offsets* has uniformly small determinant and
adjugate. This crude permutation bound suffices in fixed dimension. -/
theorem det9_le {B : ℤ} (A : Matrix (Fin 9) (Fin 9) ℤ) (ha : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ 362880 * B^9 := by
  rw [det_apply']; apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _ : Equiv.Perm (Fin 9), B^9 := by
          apply sum_le_sum; intro σ _
          simp only [Int.cast_id,abs_mul,Equiv.Perm.sign_abs,one_mul,abs_prod]
          simpa using prod_le_prod (s := (univ : Finset (Fin 9))) (fun i _ => abs_nonneg (A (σ i) i))
            (fun i _ => ha (σ i) i)
       _ = _ := by simp [Fintype.card_perm,Nat.factorial]

/-- Near-integral evaluations control every coefficient with one positive multiplier. -/
theorem interpolate {L : ℕ} (hL : 362880 ≤ L) (x : Fin 9 → ℕ) (hx : Function.Injective x)
    (hb : ∀ i, x i ≤ L) (c : Fin 9 → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ i, ZNear (∑ j : Fin 9, (x i:ℝ)^(j:ℕ)*c j) E) :
    ∃ q : ℕ, 0 < q ∧ q ≤ L^73 ∧ ∀ j, ZNear ((q:ℝ)*c j) ((L:ℝ)^74*E) := by
  let A := vandermonde (fun i => (x i:ℤ))
  let f := Int.castRingHom ℝ
  have hn : A.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (fun _ _ e => hx (by exact_mod_cast e))
  have hz (i j : Fin 9) : |A i j| ≤ (L:ℤ)^8 := by
    simp only [A,vandermonde_apply,abs_pow,Int.abs_natCast]
    exact_mod_cast (Nat.pow_le_pow_left (hb i) j.val).trans
      (Nat.pow_le_pow_right (by omega : 0<L) (by omega : j.val≤8))
  have hh : (362880 : ℤ)*((L:ℤ)^8)^9 ≤ (L:ℤ)^73 := by
    calc (362880 : ℤ)*((L:ℤ)^8)^9 ≤ (L:ℤ)*((L:ℤ)^8)^9 := by
            gcongr; exact_mod_cast hL
         _ = _ := by ring
  have had (i j : Fin 9) : |A.adjugate i j| ≤ (L:ℤ)^73 := by
    rw [adjugate_apply]; apply (det9_le _ _).trans hh
    intro k l
    by_cases hkj : k=j
    · subst k; simp only [updateRow_self,Pi.single_apply]; split <;> simp only [abs_one,abs_zero]
      · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
      · positivity
    · simpa [updateRow_ne hkj] using hz k l
  choose m hm using h
  let mm : Fin 9 → ℝ := fun i => m i
  have he (i : Fin 9) : |(f.mapMatrix A *ᵥ c - mm) i| ≤ E := by
    simpa [A,Matrix.mulVec,dotProduct,f,mm] using hm i
  have hz' (j : Fin 9) : ZNear ((A.det:ℝ)*c j) ((L:ℝ)^74*E) := by
    refine ⟨(A.adjugate *ᵥ m) j,?_⟩
    have hv : (f.mapMatrix A.adjugate *ᵥ (f.mapMatrix A *ᵥ c - mm)) j =
        (A.det:ℝ)*c j-((A.adjugate *ᵥ m) j:ℝ) := by
      rw [mulVec_sub,Pi.sub_apply,mulVec_mulVec,←map_mul,adjugate_mul]
      simp [Matrix.mulVec,dotProduct,f,mm,Matrix.intCast_apply,ite_mul]
    rw [←hv]; change |∑ i, (A.adjugate j i:ℝ) * ((f.mapMatrix A *ᵥ c-mm) i)| ≤ _
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _ : Fin 9, (L:ℝ)^73*E := by
            apply sum_le_sum; intro i _; rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast had j i) (he i) (abs_nonneg _) (by positivity)
         _ = 9*((L:ℝ)^73*E) := by simp
         _ ≤ (L:ℝ)*((L:ℝ)^73*E) := by gcongr; exact_mod_cast (by omega : 9 ≤ L)
         _ = _ := by ring
  have hdet := (det9_le A hz).trans hh
  refine ⟨A.det.natAbs,Int.natAbs_pos.mpr hn,?_,?_⟩
  · exact_mod_cast (show (A.det.natAbs:ℤ) ≤ (L:ℤ)^73 by simpa only [←Int.abs_eq_natAbs] using hdet)
  · intro j
    rcases le_or_gt 0 A.det with hp|hp
    · rw [Nat.cast_natAbs,abs_of_nonneg hp]; exact hz' j
    · have hh' := (hz' j).neg
      have eq : (A.det.natAbs:ℝ) = -(A.det:ℝ) := by rw [Nat.cast_natAbs,abs_of_neg hp,Int.cast_neg]
      rw [eq,neg_mul]; exact hh'

/-- Coefficients of `((X+a)(X+b)(X+c)(X+d))²`, in ascending order. -/
def dvec {R : Type*} [CommRing R] (a b c d : R) : Fin 9 → R :=
  let s := a+b+c+d
  let t := a*b+a*c+a*d+b*c+b*d+c*d
  let w := a*b*c+a*b*d+a*c*d+b*c*d
  let p := a*b*c*d
  ![p^2,2*p*w,w^2+2*t*p,2*p*s+2*t*w,t^2+2*w*s+2*p,2*w+2*s*t,s^2+2*t,2*s,1]

def avec {R : Type*} [CommRing R] (a u v : R) : Fin 9 → R :=
  let s := 12*(u+v)
  let t := 8*u^2+18*u*v+8*v^2
  let w := 2*u^3+8*u^2*v+8*u*v^2+2*v^3
  ![num a u v,u*v*(24*a^3+3*s*a^2+2*t*a+w),u*v*(36*a^2+3*s*a+t),u*v*(24*a+s),6*u*v,0,0,0,0]

theorem eval_dvec {R : Type*} [CommRing R] (a u v x : R) :
    (∑ j : Fin 9, x^(j:ℕ)*dvec a (a+u) (a+v) (a+u+v) j)=den (a+x) u v := by
  simp [Fin.sum_univ_succ,dvec,den]; ring

theorem eval_avec {R : Type*} [CommRing R] (a u v x : R) :
    (∑ j : Fin 9, x^(j:ℕ)*avec a u v j)=num (a+x) u v := by
  simp [Fin.sum_univ_succ,avec,num_eq]; ring

theorem dvec4_le {M a b c d : ℕ} (ha : a≤M) (hb : b≤M) (hc : c≤M) (hd : d≤M) :
    dvec (a:ℤ) b c d 4 ≤ 70*(M:ℤ)^4 := by
  have ha' : (a:ℤ) ≤ M := by exact_mod_cast ha
  have hb' : (b:ℤ) ≤ M := by exact_mod_cast hb
  have hc' : (c:ℤ) ≤ M := by exact_mod_cast hc
  have hd' : (d:ℤ) ≤ M := by exact_mod_cast hd
  calc dvec (a:ℤ) b c d 4 ≤ dvec (M:ℤ) M M M 4 := by dsimp [dvec]; gcongr
       _ = _ := by dsimp [dvec]; ring

/-- Interpolate the cleared equations. The fourth coefficient of the shifted
`den` costs only `70 M^4`; that of `num` is still `6uv`. -/
theorem rational_fit {L M a u v : ℕ} (hL : 362880 ≤ L) (hu : 0<u) (hv : 0<v)
    (hbase : a+u+v ≤ M) {H lam E : ℝ} (hE : 0 ≤ E) (x : Fin 9 → ℕ)
    (hx : Function.Injective x) (hb : ∀ i, x i ≤ L)
    (h : ∀ i, ZNear (H*den (a+x i:ℝ) u v-lam*num (a+x i:ℝ) u v) E) :
    ∃ p : ℕ, ∃ m r : ℤ, 0<p ∧ p ≤ 6*u*v*L^73 ∧
      |(p:ℝ)*H-m| ≤ 6*u*v*((L:ℝ)^74*E) ∧
      |(p:ℝ)*lam-r| ≤ (70*(M:ℝ)^4+1)*((L:ℝ)^74*E) := by
  let c (j : Fin 9) := H*dvec (a:ℝ) (a+u) (a+v) (a+u+v) j-lam*avec (a:ℝ) u v j
  have he (i : Fin 9) : ZNear (∑ j : Fin 9, (x i:ℝ)^(j:ℕ)*c j) E := by
    have hi := h i
    rw [←eval_dvec,←eval_avec,mul_sum,mul_sum,←sum_sub_distrib] at hi
    convert hi using 1; apply sum_congr rfl; intro j _; dsimp [c]; ring
  obtain ⟨q,hq,hq',hc⟩ := interpolate hL x hx hb c hE he
  let D := dvec (a:ℤ) (a+u) (a+v) (a+u+v) 4
  have h₈ : ZNear ((q:ℝ)*H) ((L:ℝ)^74*E) := by simpa [c,dvec,avec] using hc 8
  have h₄ : ZNear ((q:ℝ)*(H*(D:ℝ)-lam*(6*u*v))) ((L:ℝ)^74*E) := by
    simpa [c,D,dvec,avec] using hc 4
  obtain ⟨m,hm⟩ := h₈; obtain ⟨n,hn⟩ := h₄
  have hD : 0 ≤ D := by dsimp [D,dvec]; positivity
  have hD' : (D:ℝ) ≤ 70*(M:ℝ)^4 := by
    exact_mod_cast (show D ≤ 70*(M:ℤ)^4 by
      simpa [D] using dvec4_le (by omega : a≤M) (by omega : a+u≤M) (by omega : a+v≤M) hbase)
  refine ⟨6*u*v*q,6*(u:ℤ)*v*m,D*m-n,by positivity,Nat.mul_le_mul_left _ hq',?_,?_⟩
  · push_cast; rw [show 6*(u:ℝ)*v*q*H-6*u*v*m = (6*u*v)*(q*H-m) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*(u:ℝ)*v)]
    gcongr
  · push_cast
    rw [show 6*(u:ℝ)*v*q*lam-((D:ℝ)*m-n) = (D:ℝ)*(q*H-m) - (q*(H*D-lam*(6*u*v))-n) by ring]
    grw [abs_sub,abs_mul,abs_of_nonneg (by exact_mod_cast hD : 0≤(D:ℝ)),hm,hn,hD']; ring_nf; rfl

/-- Two integral annihilators remove the base from the denominator. The
multiplier depends only on the two short shifts, including when they coincide. -/
theorem annihilate (b u v p m r j₀ j₁ j₂ j₃ : ℤ)
    (he : m*den b u v-r*num b u v-p*ali b u v j₀ j₁ j₂ j₃=0) :
    ∃ n : ℤ, (u*v*(u+v))^4*(r+p*j₀)=b^2*n := by
  let W := (b+u)^2*(b+v)^2*(b+u+v)^2
  let n := m*W+(r+p*j₁)*(b+v)^2*(b+u+v)^2+(r+p*j₂)*(b+u)^2*(b+u+v)^2-(r+p*j₃)*(b+u)^2*(b+v)^2
  have hn : W*(r+p*j₀)=b^2*n := by
    dsimp [W,n] at *; dsimp [den,num,ali] at he; linear_combination -he
  let A := u*v*(u+v)
  let B := b^2+2*(u+v)*b+u^2+3*u*v+v^2
  let t := 2*A*B+b*B^2
  have hW : W=A^2+b*t := by dsimp [W,t,A,B]; ring
  have hf : (u*v*(u+v))^4=(A^2-b*t)*W+t^2*b^2 := by rw [hW]; dsimp only [A]; ring
  refine ⟨(A^2-b*t)*n+t^2*(r+p*j₀),?_⟩
  rw [hf]; linear_combination (A^2-b*t)*hn

theorem den_le {x u v M : ℝ} (hx : 0≤x) (hu : 0≤u) (hv : 0≤v) (h : x+u+v≤M) :
    |den x u v| ≤ M^8 := by
  rw [abs_of_nonneg (by dsimp [den]; positivity : 0≤den x u v)]
  calc _ ≤ M^2*M^2*M^2*M^2 := by dsimp [den]; gcongr <;> linarith
       _ = _ := by ring

theorem num_le {x u v L M : ℝ} (hx : 0≤x) (hu : 0≤u) (hv : 0≤v)
    (hu' : u≤L) (hv' : v≤L) (h : x+u+v≤M) : |num x u v| ≤ 128*L^2*M^4 := by
  have hxM : x≤M := by linarith
  have huM : u≤M := by linarith
  have hvM : v≤M := by linarith
  have hM : 0≤M := hx.trans hxM
  have hLM : 0≤L := hu.trans hu'
  rw [num_eq,abs_of_nonneg (by positivity)]
  calc _ ≤ L*L*(6*M^4+12*(M+M)*M^3+(8*M^2+18*M*M+8*M^2)*M^2+
         (2*M^3+8*M^2*M+8*M*M^2+2*M^3)*M+M*M*(M+M)^2) := by gcongr
       _ ≤ _ := by ring_nf; gcongr; norm_num

/-- Bookkeeping for fixed polynomial losses in `L`. -/
def wt (L M U : ℝ) (a b : ℕ) := L^a*M^b*U

theorem wt_mono {L M U : ℝ} (hL : 1≤L) (hM : 1≤M) (hU : 0≤U) {a b c d : ℕ}
    (hac : a≤c) (hbd : b≤d) : wt L M U a b ≤ wt L M U c d := by
  dsimp [wt]; gcongr

theorem wt_price {L M U t : ℝ} (hL : 1≤L) (hM : 1≤M) (hU : 0≤U) {a b c d : ℕ}
    (h : t≤L) (hac : a+1≤c) (hbd : b≤d) : t*wt L M U a b ≤ wt L M U c d := by
  calc _ ≤ L*wt L M U a b := by dsimp [wt]; gcongr
       _ = wt L M U (a+1) b := by dsimp [wt]; ring
       _ ≤ _ := wt_mono hL hM hU hac hbd

/-- The complete short-rectangle snapping step. The residual is *small as a
real number*, not just modulo 1. `U` will be `K/N`. -/
theorem short_snap {M L a u v : ℕ} (hL : 362880 ≤ L) (hM : 1 ≤ M)
    (hu : 0<u) (hv : 0<v) (huL : u ≤ L) (hvL : v ≤ L)
    (S B : Finset ℕ) (hle : S ⊆ Icc 1 M) (hlarge : ∀ k ∈ S, M ≤ L*k)
    (x : Fin 9 → ℕ) (hx : Function.Injective x) (hxL : ∀ i, x i ≤ L) (hn : ∀ i, a+x i ∈ B)
    (z : ℕ → ℝ) (j : ℕ → ℤ) (lam H U : ℝ) (hU : 0 ≤ U)
    (hsmall : wt L M U 100 16 ≤ 1/100) (he : ∀ k ∈ S, |(k:ℝ)^2*z k-lam-j k| ≤ (M:ℝ)^2*U)
    (hB : ∀ b ∈ B, Vert S b u v ∧ rect z b u v=H) :
    ∃ d : ℕ, ∃ δ : ℝ, 0<d ∧ d ≤ L^89 ∧ |δ| ≤ 1/100 ∧
      ∀ k ∈ B, ZNear ((d:ℝ)*z k-δ/(k:ℝ)^2) ((L:ℝ)^91*U) := by
  have hLr : (362880:ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1:ℝ)≤L := by linarith
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hL0 : 0 < (L:ℝ) := by linarith
  have hM0 : 0 < (M:ℝ) := by linarith
  have hUV : (u:ℝ) ≤ L := by exact_mod_cast huL
  have hVV : (v:ℝ) ≤ L := by exact_mod_cast hvL
  let row (b : ℕ) := ali (b:ℤ) u v (j b) (j (b+u)) (j (b+v)) (j (b+u+v))
  let E := 4*(M:ℝ)^8*U
  have hE : 0≤E := by dsimp [E]; positivity
  have hVE : 0 ≤ (L:ℝ)^74*E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hE
  have hr (b : ℕ) (hb : b ∈ B) : |H*den (b:ℝ) u v-lam*num (b:ℝ) u v-row b| ≤ E := by
    obtain ⟨V,hh⟩ := hB b hb
    have eq := clear_error (j := j) (z := z) (lam := lam) (mem_Icc.mp (hle V.corner)).2
      (fun k hk => he k (by simp only [mem_insert,mem_singleton] at hk; rcases hk with rfl|rfl|rfl|rfl <;> first | exact V.base | exact V.right | exact V.up | exact V.corner))
    rw [hh] at eq
    calc _ ≤ 4*(M:ℝ)^6*((M:ℝ)^2*U) := by simpa [row,ali] using eq
         _ = E := by dsimp [E]; ring
  have hm₀ := (mem_Icc.mp (hle (hB _ (hn 0)).1.corner)).2
  obtain ⟨p,m,r,hp,hp',hm,hl⟩ := rational_fit hL hu hv (by omega : a+u+v≤M) hE x hx hxL
    (fun i => ⟨row _, by simpa only [Nat.cast_add] using hr _ (hn i)⟩)
  have hpL : p ≤ L^76 := calc
    _ ≤ 6*u*v*L^73 := hp'
    _ ≤ L*L*L*L^73 := by gcongr; omega
    _ = _ := by ring
  have hpR : (p:ℝ) ≤ (L:ℝ)^76 := by exact_mod_cast hpL
  have hm' : |(p:ℝ)*H-m| ≤ wt L M U 77 8  := calc
    _ ≤ 6*(u:ℝ)*v*((L:ℝ)^74*E) := hm
    _ ≤ 6*(L:ℝ)*L*((L:ℝ)^74*E) := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hUV (by norm_num)) hVV (by positivity) (by positivity)) hVE
    _ = 24*wt L M U 76 8 := by dsimp [E,wt]; ring
    _ ≤ _ := wt_price hL1 hM1 hU (by linarith) (by decide) le_rfl
  have hl' : |(p:ℝ)*lam-r| ≤ wt L M U 75 12 := calc
    _ ≤ (70*(M:ℝ)^4+1)*((L:ℝ)^74*E) := hl
    _ ≤ (71*(M:ℝ)^4)*((L:ℝ)^74*E) := by
      apply mul_le_mul_of_nonneg_right _ hVE
      linarith only [one_le_pow₀ hM1 (n:=4)]
    _ = 284*wt L M U 74 12 := by dsimp [E,wt]; ring
    _ ≤ _ := wt_price hL1 hM1 hU (by linarith) (by decide) le_rfl
  have snapped (b : ℕ) (hb : b ∈ B) :
      m*den (b:ℤ) u v-r*num (b:ℤ) u v-(p:ℤ)*row b=0 := by
    let D := den (b:ℝ) u v
    let A := num (b:ℝ) u v
    have hbM : (b:ℝ)+u+v ≤ M := by exact_mod_cast (mem_Icc.mp (hle (hB b hb).1.corner)).2
    have hD : |D| ≤ (M:ℝ)^8 := den_le (by positivity) (by positivity) (by positivity) hbM
    have hA : |A| ≤ 128*(L:ℝ)^2*(M:ℝ)^4 := num_le (by positivity) (by positivity) (by positivity) hUV hVV hbM
    have s₁ : |((p:ℝ)*H-m)*D| ≤ wt L M U 78 16 := calc
      _ ≤ wt L M U 77 8*(M:ℝ)^8 := by rw [abs_mul]; exact mul_le_mul hm' hD (abs_nonneg _) ((abs_nonneg _).trans hm')
      _ = wt L M U 77 16 := by dsimp [wt]; ring
      _ ≤ _ := wt_mono hL1 hM1 hU (by decide) le_rfl
    have s₂ : |((p:ℝ)*lam-r)*A| ≤ wt L M U 78 16 := calc
      _ ≤ wt L M U 75 12*(128*(L:ℝ)^2*M^4) := by rw [abs_mul]; exact mul_le_mul hl' hA (abs_nonneg _) ((abs_nonneg _).trans hl')
      _ = 128*wt L M U 77 16 := by dsimp [wt]; ring
      _ ≤ _ := wt_price hL1 hM1 hU (by linarith) (by decide) le_rfl
    have s₃ : |(p:ℝ)*(H*D-lam*A-row b)| ≤ wt L M U 78 16 := calc
      _ ≤ (L:ℝ)^76*E := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg p)]; exact mul_le_mul hpR (hr b hb) (abs_nonneg _) (by positivity)
      _ = 4*wt L M U 76 8 := by dsimp [wt,E]; ring
      _ ≤ _ := wt_price hL1 hM1 hU (by linarith) (by decide) (by decide)
    have er : |(m:ℝ)*D-r*A-p*row b| ≤ 3*wt L M U 78 16 := by
      rw [show (m:ℝ)*D-r*A-p*row b=(p*(H*D-lam*A-row b)-(p*H-m)*D)+((p:ℝ)*lam-r)*A by ring]
      grw [abs_add_le,abs_sub,s₃,s₁,s₂]; ring_nf; rfl
    have hs := (wt_mono hL1 hM1 hU (by decide : 78≤100) (le_refl 16)).trans hsmall
    have hel : |(m:ℝ)*D-r*A-p*row b| < 1 := by linarith
    apply Int.abs_lt_one_iff.mp
    dsimp [D,A,den,num,ali] at hel ⊢; exact_mod_cast hel
  let F := (u*v*(u+v))^4
  have hF : 0 < F := by dsimp [F]; positivity
  have hFL : F ≤ L^13 := calc
    _ ≤ (L*L*(L+L))^4 := by dsimp [F]; gcongr
    _ = 16*L^12 := by ring
    _ ≤ L*L^12 := by gcongr; omega
    _ = _ := by ring
  have hFR : (F:ℝ) ≤ (L:ℝ)^13 := by exact_mod_cast hFL
  let d := F*p
  let δ := (F:ℝ)*((p:ℝ)*lam-r)
  have hdL : d ≤ L^89 := calc
    F*p ≤ L^13*L^76 := Nat.mul_le_mul hFL hpL
    _ = _ := by ring
  refine ⟨d,δ,Nat.mul_pos hF hp,hdL,?_,?_⟩
  · calc |δ| ≤ (L:ℝ)^13*wt L M U 75 12 := by dsimp only [δ]; rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg F)]; exact mul_le_mul hFR hl' (abs_nonneg _) (by positivity)
         _ = wt L M U 88 12 := by dsimp [wt]; ring
         _ ≤ _ := (wt_mono hL1 hM1 hU (by decide) (by decide)).trans hsmall
  · intro k hk
    obtain ⟨n,hn'⟩ := annihilate _ _ _ _ _ _ _ _ _ _ (snapped k hk)
    have hn : (F:ℝ)*((r:ℝ)+p*j k)=(k:ℝ)^2*n := by dsimp [F]; push_cast; exact_mod_cast hn'
    have hkS := (hB k hk).1.base
    have hkpos := (mem_Icc.mp (hle hkS)).1
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast hkpos
    have hmK : (M:ℝ) ≤ L*k := by exact_mod_cast hlarge k hkS
    have hdR : (d:ℝ) ≤ (L:ℝ)^89 := by exact_mod_cast hdL
    refine ⟨n,?_⟩
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hk0)).mp
    have eq : (k:ℝ)^2*((d:ℝ)*z k-δ/(k:ℝ)^2-n)=(d:ℝ)*((k:ℝ)^2*z k-lam-j k) := by
      dsimp [δ,d]; push_cast; field_simp; linear_combination hn
    rw [show (k:ℝ)^2*|((d:ℝ)*z k-δ/(k:ℝ)^2-n)| = |(k:ℝ)^2*((d:ℝ)*z k-δ/(k:ℝ)^2-n)| by rw [abs_mul,abs_of_nonneg (sq_nonneg (k:ℝ))], eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
    calc _ ≤ (L:ℝ)^89*((L*k)^2*U) := by exact mul_le_mul hdR ((he k hkS).trans (by gcongr)) (abs_nonneg _) (by positivity)
         _ = _ := by ring

/-- A backwards difference with positive step, iterated in the given list order. -/
noncomputable def diff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | h::l, f, x => diff l f x - diff l f (x+h)

theorem diff_deriv {f g : ℝ → ℝ} (hg : ∀ x, 0<x → HasDerivAt f (g x) x)
    (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t) {x : ℝ} (hx : 0<x) :
    HasDerivAt (diff l f) (diff l g x) x := by
  induction l generalizing x with
  | nil => exact hg x hx
  | cons h l ih =>
    have hh := hl h (by simp)
    have hi {y : ℝ} (hy : 0<y) := ih (fun t ht => hl t (by simp [ht])) hy
    exact (hi hx).sub ((hi (by linarith : 0<x+h)).comp_add_const x h)

theorem mvt_diff {f g : ℝ → ℝ} (hg : ∀ x, 0<x → HasDerivAt f (g x) x)
    (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t) {x h : ℝ} (hx : 0<x) (hh : 0<h) :
    ∃ a ∈ Set.Ioo x (x+h), diff (h::l) f x = -h*diff l g a := by
  have der (t : ℝ) (ht : 0<t) := diff_deriv hg l hl ht
  obtain ⟨a,ha,eq⟩ := exists_hasDerivAt_eq_slope (diff l f) (diff l g) (by linarith : x<x+h)
    (fun t ht => (der t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => der t (hx.trans ht.1))
  rw [add_sub_cancel_left] at eq
  have he := (eq_div_iff (ne_of_gt hh)).mp eq
  exact ⟨a,ha,by dsimp [diff]; linarith⟩

/-- The macroscopic third difference is positive and is at least `uvw/M^5`.
Three ordinary one-dimensional mean value theorems suffice. -/
theorem reciprocal_variation {x u v w M : ℝ} (hx : 0<x) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hm : x+w+v+u ≤ M) :
    u*v*w ≤ diff [w,v,u] (fun t => 1/t^2) x * M^5 := by
  let f (t : ℝ) := 1/t^2
  let g (t : ℝ) := -2/t^3
  let h (t : ℝ) := 6/t^4
  let k (t : ℝ) := -24/t^5
  have d₁ (t : ℝ) (ht : 0<t) : HasDerivAt f (g t) t := by
    dsimp [f,g]; convert! (hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id t).pow 2) (by dsimp; positivity) using 1; simp; field_simp
  have d₂ (t : ℝ) (ht : 0<t) : HasDerivAt g (h t) t := by
    dsimp [g,h]; convert! (hasDerivAt_const t (-2:ℝ)).div ((hasDerivAt_id t).pow 3) (by dsimp; positivity) using 1; simp; field_simp; ring
  have d₃ (t : ℝ) (ht : 0<t) : HasDerivAt h (k t) t := by
    dsimp [h,k]; convert! (hasDerivAt_const t (6:ℝ)).div ((hasDerivAt_id t).pow 4) (by dsimp; positivity) using 1; simp; field_simp; ring
  obtain ⟨a,ha,ea⟩ := mvt_diff d₁ [v,u] (by simp [hu.le,hv.le]) hx hw
  obtain ⟨b,hb,eb⟩ := mvt_diff d₂ [u] (by simp [hu.le]) (hx.trans ha.1) hv
  obtain ⟨c,hc,ec⟩ := mvt_diff d₃ [] (by simp) ((hx.trans ha.1).trans hb.1) hu
  have hcp := (((hx.trans ha.1).trans hb.1).trans hc.1)
  have hcM : c ≤ M := by linarith [hc.2,hb.2,ha.2]
  have eq : diff [w,v,u] f x = 24*u*v*w/c^5 := by rw [ea,eb,ec]; dsimp [diff,k]; ring
  change u*v*w ≤ diff [w,v,u] f x * M^5
  rw [eq]; calc u*v*w ≤ 24*u*v*w/c^5*c^5 := by field_simp; linarith [mul_pos (mul_pos hu hv) hw]
                _ ≤ _ := by gcongr

noncomputable def invSq (k : ℕ) : ℝ := 1/(k:ℝ)^2

theorem ZNear.noWrap {x e : ℝ} (h : ZNear x e) (hx : |x| ≤ 1/2) : |x| ≤ e := by
  by_cases he : 1/2 ≤ e
  · exact hx.trans he
  obtain ⟨n,hn⟩ := h
  have hab : |(n:ℝ)| < 1 := calc
    _ = |x-(x-n)| := by ring_nf
    _ ≤ |x|+|x-n| := abs_sub ..
    _ < _ := by linarith
  have hn₀ := Int.abs_lt_one_iff.mp (show |n|<1 by exact_mod_cast hab)
  simpa [hn₀] using hn

theorem rect_bound {z : ℕ → ℝ} {S : Finset ℕ} {b u v : ℕ} (V : Vert S b u v)
    {E : ℝ} (hz : ∀ k ∈ S, |z k| ≤ E) : |rect z b u v| ≤ 4*E := by
  dsimp [rect]; grw [abs_add_le,abs_sub,abs_sub,hz _ V.base,hz _ V.right,hz _ V.up,hz _ V.corner]; ring_nf; rfl

theorem rect_near {z : ℕ → ℝ} {S : Finset ℕ} {b u v : ℕ} (V : Vert S b u v)
    {D δ E : ℝ} (hz : ∀ k ∈ S, ZNear (D*z k-δ/(k:ℝ)^2) E) :
    ZNear (D*rect z b u v-δ*rect invSq b u v) (4*E) := by
  have h := (((hz _ V.base).sub (hz _ V.right)).sub (hz _ V.up)).add (hz _ V.corner)
  convert h using 1 <;> (try dsimp [rect,invSq]) <;> ring

/-- Two distant bases with identical macroscopic curvature refine a small
real reciprocal term to the native precision. -/
theorem macro_refine {M L K d : ℕ} (hL : 4096 ≤ L) (hK : K ≤ L) (hm : 8*L^37 ≤ M)
    (J S : Finset ℕ) (hsub : S ⊆ J) (hle : S ⊆ Icc 1 M) (hd : M ≤ L*S.card)
    (hlarge : ∀ k ∈ S, M ≤ L*k) (z : ℕ → ℝ) (menu : FiberMenu K J z)
    {δ E : ℝ} (hδ : |δ| ≤ 1/100) (hE : 0≤E) (hz : ∀ k ∈ S, ZNear ((d:ℝ)*z k-δ/(k:ℝ)^2) E) :
    ∀ k ∈ S, ZNear ((d:ℝ)*z k) ((L:ℝ)^53*E) := by
  have hL0 : 0<L := by omega
  have hL37 : L ≤ L^37 := by simpa using Nat.pow_le_pow_right hL0 (show 1≤37 by decide)
  have hh := (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hL0 (show 6≤37 by decide))).trans hm
  obtain ⟨u,v,B,H,hu,hv,hscale,hB,h⟩ := rectangles menu (by omega : 2≤L) hK hh true S hsub
    (fun b hb => (mem_Icc.mp (hle hb)).2) hd
  obtain ⟨huL,hvL⟩ : M ≤ 16*L^6*u ∧ M ≤ 16*L^6*v := hscale
  obtain ⟨w,T,hw,hwL,hT,ht⟩ := shift_scale (by omega : 2≤L^37) hm true B
    (fun b hb => (mem_Icc.mp (hle (h b hb).1.base)).2) hB
  change M ≤ 16*L^37*w at hwL
  have hM : 0 < M := by omega
  have hTpos : 0 < T.card := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hT; omega
  obtain ⟨b,hb⟩ := card_pos.mp hTpos
  obtain ⟨hb₀,hb₁⟩ := ht _ hb
  obtain ⟨V₀,h₀⟩ := h _ hb₀
  obtain ⟨V₁,h₁⟩ := h _ hb₁
  let Δ := rect invSq b u v-rect invSq (b+w) u v
  have znear : ZNear (δ*Δ) (8*E) := by
    have hi := (rect_near V₁ hz).sub (rect_near V₀ hz)
    rw [h₀,h₁] at hi
    convert hi using 1 <;> (try dsimp [Δ]) <;> ring
  have hΔ : |Δ| ≤ 8 := by
    have hbnd (k : ℕ) (hk : k ∈ S) : |invSq k| ≤ 1 := by
      have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (mem_Icc.mp (hle hk)).1
      dsimp [invSq]; rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ hk') |>.trans_eq (by norm_num)
    dsimp [Δ]; grw [abs_sub,rect_bound V₀ hbnd,rect_bound V₁ hbnd]; norm_num
  have close : |δ*Δ| ≤ 8*E := znear.noWrap (by rw [abs_mul]; grw [hδ,hΔ]; norm_num)
  have hbpos : 0 < (b:ℝ) := by exact_mod_cast (mem_Icc.mp (hle V₀.base)).1
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hvar : (u:ℝ)*v*w ≤ Δ*(M:ℝ)^5 := by
    have hs : (b:ℝ)+w+v+u ≤ M := by
      exact_mod_cast (show b+w+v+u≤M by have := (mem_Icc.mp (hle V₁.corner)).2; omega)
    have eq : Δ=diff [(w:ℝ),v,u] (fun t => 1/t^2) b := by
      simp only [diff,Δ,rect,invSq,Nat.cast_add]; ring
    rw [eq]; exact reciprocal_variation hbpos hu' hv' hw' hs
  have hp₁ : M^3 ≤ L^50*(u*v*w) := calc
    M^3 = M*M*M := by ring
    _ ≤ (16*L^6*u)*(16*L^6*v)*(16*L^37*w) := Nat.mul_le_mul (Nat.mul_le_mul huL hvL) hwL
    _ = 4096*L^49*(u*v*w) := by ring
    _ ≤ L*L^49*(u*v*w) := by gcongr
    _ = _ := by ring
  have hp₂ : (1:ℝ) ≤ (L:ℝ)^50*Δ*M^2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hM0 3)).mp
    calc 1*(M:ℝ)^3 ≤ (L:ℝ)^50*(u*v*w) := by rw [one_mul]; exact_mod_cast hp₁
         _ ≤ (L:ℝ)^50*(Δ*M^5) := mul_le_mul_of_nonneg_left hvar (by positivity)
         _ = _ := by ring
  have hδ' : |δ| ≤ 8*(L:ℝ)^50*E*M^2 := calc
    _ = |δ| *1 := (mul_one _).symm
    _ ≤ |δ| *((L:ℝ)^50*Δ*M^2) := mul_le_mul_of_nonneg_left hp₂ (abs_nonneg _)
    _ ≤ (L:ℝ)^50*(|δ| *|Δ|)*M^2 := by calc
      _ = (L:ℝ)^50*(|δ| *Δ)*M^2 := by ring
      _ ≤ _ := by gcongr; exact le_abs_self _
    _ ≤ (L:ℝ)^50*(8*E)*M^2 := by rw [←abs_mul]; gcongr
    _ = _ := by ring
  intro k hk
  obtain ⟨n,hn⟩ := hz _ hk
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp (hle hk)).1
  have hmk : (M:ℝ) ≤ L*k := by exact_mod_cast hlarge k hk
  have hrec : |δ/(k:ℝ)^2| ≤ 8*(L:ℝ)^52*E := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))]; apply (div_le_iff₀ (sq_pos_of_pos hkpos)).mpr
    calc |δ| ≤ 8*(L:ℝ)^50*E*M^2 := hδ'
         _ ≤ 8*(L:ℝ)^50*E*(L*k)^2 := by gcongr
         _ = _ := by ring
  refine ⟨n,?_⟩
  rw [show (d:ℝ)*z k-n=((d:ℝ)*z k-δ/(k:ℝ)^2-n)+δ/(k:ℝ)^2 by ring]
  grw [abs_add_le,hn,hrec]
  have hLr : (4096:ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1:ℝ) ≤ L := by linarith
  calc E+8*(L:ℝ)^52*E ≤ 9*(L:ℝ)^52*E := by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hL1 (n:=52)) hE]
       _ ≤ (L:ℝ)*L^52*E := by gcongr; linarith
       _ = _ := by ring

/-- Clear the final small multiplier by freezing one integer residue. -/
theorem undo_multiplier {d : ℕ} (hd : 0<d) {S : Finset ℕ} (z : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hz : ∀ k ∈ S, ZNear ((d:ℝ)*z k) E) :
    ∃ T ⊆ S, ∃ θ : ℝ, S.card ≤ d*T.card ∧ ∀ k ∈ T, ZNear (z k-θ) E := by
  let n (k : ℕ) : ℤ := if h : k ∈ S then (hz k h).choose else 0
  have hn (k : ℕ) (hk : k ∈ S) : |(d:ℝ)*z k-n k| ≤ E := by simpa [n,hk] using (hz k hk).choose_spec
  have hdZ : 0 < (d:ℤ) := by exact_mod_cast hd
  let C := Ico (0:ℤ) (d:ℤ)
  have hc : C.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,hdZ⟩⟩
  obtain ⟨a,_,T,ht,hsize,hval⟩ := color hc (fun k => n k % (d:ℤ)) (s := S) (fun k _ =>
    mem_Ico.mpr ⟨Int.emod_nonneg _ hdZ.ne',Int.emod_lt_of_pos _ hdZ⟩)
  refine ⟨T,ht,(a:ℝ)/d,by simpa [C] using hsize,?_⟩
  intro k hk
  refine ⟨n k / (d:ℤ),?_⟩
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have eq := Int.emod_add_mul_ediv (n k) (d:ℤ)
  rw [hval k hk] at eq
  have er : (a:ℝ)+d*((n k/(d:ℤ):ℤ):ℝ)=n k := by exact_mod_cast eq
  apply (mul_le_mul_iff_right₀ hdR).mp
  calc (d:ℝ)*|z k-a/d-((n k/(d:ℤ):ℤ):ℝ)| = |d*z k-n k| := by
        rw [←abs_of_pos hdR,←abs_mul,abs_of_pos hdR]; congr 1; field_simp; linarith only [er]
       _ ≤ E := hn k (ht hk)
       _ ≤ _ := le_mul_of_one_le_left hE h1

/-- The literal finite set of real ordinates on one integer horizontal. -/
noncomputable def curvatureFiber (J : Finset ℕ) (z : ℕ → ℝ) (t : ℤ) : Finset ℝ :=
  ((J ×ˢ (J ×ˢ (J ×ˢ J))).filter fun q =>
    (q.1:ℤ)^2-q.2.1^2-q.2.2.1^2+q.2.2.2^2=t).image
      (fun q => z q.1-z q.2.1-z q.2.2.1+z q.2.2.2)

theorem fiberMenu_iff (K : ℕ) (J : Finset ℕ) (z : ℕ → ℝ) :
    FiberMenu K J z ↔ ∀ t : ℤ, (curvatureFiber J z t).card ≤ K := by
  constructor
  · intro h t
    obtain ⟨S,hS,h⟩ := h t
    refine (card_le_card ?_).trans hS
    rintro y hy
    obtain ⟨⟨a,b,c,d⟩,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    simp only [mem_product] at hm
    exact h a hm.1 b hm.2.1 c hm.2.2.1 d hm.2.2.2 he
  · intro h t
    refine ⟨_,h t,?_⟩
    intro a ha b hb c hc d hd he
    exact mem_image.mpr ⟨(a,b,c,d),mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,mem_product.mpr ⟨hc,hd⟩⟩⟩,he⟩,rfl⟩

/-- Explicit uniform exponent. Both density and tolerance are measured with
the *same* exponent as in the hypotheses. There is no extra condition on `λ`
or the aliases, and the phase is a single real number. -/
theorem reciprocal_comb_16384 {M N K : ℕ} (hK : 2 ≤ K) (hM : K^16384 ≤ M)
    (hN : K^16384*M^16 ≤ N) (J : Finset ℕ) (hJ : J ⊆ Icc 1 M) (hd : M ≤ K*J.card)
    (hlarge : ∀ k ∈ J, M ≤ K*k) (z : ℕ → ℝ) (lam : ℝ)
    (hcomb : ∀ k ∈ J, ZNear ((k:ℝ)^2*z k-lam) ((K:ℝ)*M^2/N)) (menu : FiberMenu K J z) :
    ∃ T ⊆ J, ∃ θ : ℝ, M ≤ K^16384*T.card ∧ ∀ k ∈ T, ZNear (z k-θ) ((K:ℝ)^16384/N) := by
  let L := K^64
  have hK0 : 0<K := by omega
  have hL : 362880 ≤ L := (by decide : 362880≤2^64).trans (Nat.pow_le_pow_left hK 64)
  have hL0 : 0 < L := by omega
  have hpow : L^256 = K^16384 := by simp only [L,←pow_mul]
  have hKL : K ≤ L := by simpa [L] using Nat.pow_le_pow_right hK0 (show 1≤64 by decide)
  have hLM : L ≤ M := calc
    _ ≤ L^256 := by simpa using Nat.pow_le_pow_right hL0 (show 1≤256 by decide)
    _ ≤ _ := hpow.le.trans hM
  have hM0 : 0<M := by omega
  have hN0 : 0<N := lt_of_lt_of_le (Nat.mul_pos (pow_pos hK0 _) (pow_pos hM0 _)) hN
  have budget {c a b : ℕ} (hc : c ≤ 2^b) (ha : b+a≤64) : c*K^a ≤ L := calc
    _ ≤ K^b*K^a := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hK b))
    _ = K^(b+a) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hK0 ha
  have h8 := budget (by decide : 8≤2^3) (by decide : 3+6≤64)
  have h32 := budget (by decide : 32≤2^5) (by decide : 5+37≤64)
  obtain ⟨u,v,B,H,hu,hv,hs,hdB,hB⟩ := rectangles menu hK le_rfl (h8.trans hLM) false J
    (Subset.rfl) (fun k hk => (mem_Icc.mp (hJ hk)).2) hd
  obtain ⟨huL,hvL⟩ : u≤8*K^6 ∧ v≤8*K^6 := hs
  have sub : B ⊆ J := fun k hk => (hB k hk).1.base
  obtain ⟨a,x,hx,hxL,hn⟩ := nodes (pow_pos hK0 _) (h32.trans hLM) B
    (fun k hk => (mem_Icc.mp (hJ (sub hk))).2) hdB
  let U : ℝ := (K:ℝ)/N
  have hU : 0≤U := by dsimp [U]; positivity
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN0
  have hscale : wt L M U 100 16 ≤ 1/100 := by
    have price : 100*L^100*K ≤ L^256 := calc
      _ ≤ L*L^100*L := by gcongr; omega
      _ = L^102 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hL0 (by decide)
    have hn' := (Nat.mul_le_mul_right (M^16) price).trans ((Nat.mul_le_mul_right _ hpow.le).trans hN)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    calc wt L M U 100 16*100 = (100*(L:ℝ)^100*K*M^16)/N := by dsimp [U,wt]; ring
         _ ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast hn')
  let j (k : ℕ) : ℤ := if hk : k ∈ J then (hcomb k hk).choose else 0
  have hj (k : ℕ) (hk : k ∈ J) : |(k:ℝ)^2*z k-lam-j k| ≤ (M:ℝ)^2*U := by
    dsimp [j]; rw [dif_pos hk]
    convert (hcomb k hk).choose_spec using 1; dsimp [U]; ring
  have hlrg (k : ℕ) (hk : k ∈ J) := (hlarge k hk).trans (Nat.mul_le_mul_right k hKL)
  obtain ⟨d,δ,hdp,hdL,hδ,hfit⟩ := short_snap hL hM0 hu hv (huL.trans h8) (hvL.trans h8)
    J B hJ hlrg x hx (fun i => (hxL i).trans h32) hn z j lam H U hU hscale hj hB
  have hBden := hdB.trans (Nat.mul_le_mul_right B.card (Nat.pow_le_pow_right hK0 (show 37≤64 by decide)))
  change M ≤ L*B.card at hBden
  have hm' : 8*L^37 ≤ M := calc
    _ ≤ L*L^37 := by gcongr; omega
    _ = L^38 := by ring
    _ ≤ L^256 := Nat.pow_le_pow_right hL0 (by decide)
    _ ≤ _ := hpow.le.trans hM
  have hE : 0 ≤ (L:ℝ)^91*U := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hU
  have hprec := macro_refine (by omega : 4096≤L) hKL hm' J B sub (sub.trans hJ) hBden
    (fun k hk => hlrg k (sub hk)) z menu hδ hE hfit
  obtain ⟨T,hTB,θ,hsize,hphase⟩ := undo_multiplier hdp z (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 53) hE) hprec
  refine ⟨T,hTB.trans sub,θ,?_,fun k hk => (hphase k hk).mono ?_⟩
  · calc M ≤ L*B.card := hBden
         _ ≤ L*(L^89*T.card) := Nat.mul_le_mul_left _ (hsize.trans (Nat.mul_le_mul_right _ hdL))
         _ = L^90*T.card := by ring
         _ ≤ K^16384*T.card := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hL0 (by decide : 90 ≤ 256)).trans_eq hpow)
  · have ht : L^144*K ≤ K^16384 := calc
      _ ≤ L^144*L := Nat.mul_le_mul_left _ hKL
      _ = L^145 := by ring
      _ ≤ L^256 := Nat.pow_le_pow_right hL0 (by decide)
      _ = _ := hpow
    calc (L:ℝ)^53*(L^91*U) = ((L:ℝ)^144*K)/N := by dsimp [U]; ring
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast ht) hNr.le

/-- Uniform reciprocal-comb elimination (finite covering menu formulation). -/
theorem reciprocal_comb : ∃ C : ℕ, ∀ {M N K : ℕ}, 2 ≤ K → K^C ≤ M → K^C*M^16 ≤ N →
    ∀ (J : Finset ℕ), J ⊆ Icc 1 M → M ≤ K*J.card → (∀ k ∈ J, M ≤ K*k) →
    ∀ (z : ℕ → ℝ) (lam : ℝ),
      (∀ k ∈ J, ZNear ((k:ℝ)^2*z k-lam) ((K:ℝ)*M^2/N)) → FiberMenu K J z →
        ∃ T ⊆ J, ∃ θ : ℝ, M ≤ K^C*T.card ∧ ∀ k ∈ T, ZNear (z k-θ) ((K:ℝ)^C/N) :=
  ⟨16384, fun hK hM => reciprocal_comb_16384 hK hM⟩

/-- Same quantified theorem with the literal cardinality of each curvature fiber. -/
theorem reciprocal_comb_card : ∃ C : ℕ, ∀ {M N K : ℕ}, 2 ≤ K → K^C ≤ M → K^C*M^16 ≤ N →
    ∀ (J : Finset ℕ), J ⊆ Icc 1 M → M ≤ K*J.card → (∀ k ∈ J, M ≤ K*k) →
    ∀ (z : ℕ → ℝ) (lam : ℝ),
      (∀ k ∈ J, ZNear ((k:ℝ)^2*z k-lam) ((K:ℝ)*M^2/N)) →
      (∀ t : ℤ, (curvatureFiber J z t).card ≤ K) →
        ∃ T ⊆ J, ∃ θ : ℝ, M ≤ K^C*T.card ∧ ∀ k ∈ T, ZNear (z k-θ) ((K:ℝ)^C/N) := by
  obtain ⟨C,hC⟩ := reciprocal_comb
  exact ⟨C,fun hK hM hN J hJ hd hl z lam hz hf => hC hK hM hN J hJ hd hl z lam hz ((fiberMenu_iff _ _ _).mpr hf)⟩

#print axioms reciprocal_comb
#print axioms reciprocal_comb_card

end P773Comb
