import Submission.JetEnergy

/-! # Orientation-free, calibrated form of the weighted contact estimate -/

open Polynomial Finset
open scoped Polynomial.Bivariate WithZero
namespace Erdos104.JetInterpolation

/-- The finite contact size cutoff grows no faster than quadratically in `X`,
with constant depending only on density and the layer-packet bounds. -/
theorem contactThreshold_growth (q K D X : ℕ) : contactThreshold q K D X ≤ contactThreshold q K D 1 * (X+1)^2 := by
  let t := X+1
  have pos : 0<t := by dsimp [t]; omega
  have one (c) : c ≤ c*t := Nat.le_mul_of_pos_right c pos
  have two (c) : c*t ≤ c*t^2 := Nat.mul_le_mul_left _ (by rw [sq]; exact one t)
  have zero (c) : c ≤ c*t^2 := (one c).trans (two c)
  have plus {u v a b : ℕ} (hu:u ≤ a*t) (hv:v ≤ b*t) : u+v ≤ (a+b)*t := (Nat.add_le_add hu hv).trans_eq (by ring)
  have plus2 {u v a b : ℕ} (hu:u ≤ a*t^2) (hv:v ≤ b*t^2) : u+v ≤ (a+b)*t^2 := (Nat.add_le_add hu hv).trans_eq (by ring)
  have mul1 (c : ℕ) {v b : ℕ} (h:v ≤ b*t) : c*v ≤ (c*b)*t := (Nat.mul_le_mul_left c h).trans_eq (by ring)
  have mul2 (c : ℕ) {v b : ℕ} (h:v ≤ b*t^2) : c*v ≤ (c*b)*t^2 := (Nat.mul_le_mul_left c h).trans_eq (by ring)
  have xx : X ≤ 1*t := by simp [t]
  have low (k n : ℕ) : lowThreshold X k n ≤ lowThreshold 1 k n*t := plus (one _) (mul1 _ (plus (mul1 _ xx) (one _)))
  have hcut (b k q U) : highThreshold (highA b X) b k q U ≤ highThreshold (highA b 1) b k q U*t^2 := by
    have ha : highA b X ≤ highA b 1*t := plus (mul1 _ xx) (one _)
    have hz := plus (plus ha (one b)) (one 1)
    have hs : (highA b X+b+1)^2 ≤ (highA b 1+b+1)^2*t^2 := (Nat.pow_le_pow_left hz 2).trans_eq (by ring)
    unfold highThreshold
    exact plus2 (plus2 ((Nat.mul_le_mul_right _ (ha.trans (two _))).trans_eq (by ring)) (mul2 _ (ha.trans (two _)))) (mul2 _ hs)
  unfold contactThreshold
  exact plus2 (plus2 (plus2 (plus2 ((low ..).trans (two _)) (mul2 _ (xx.trans (two _)))) (zero _)) (mul2 _ (hcut ..))) (zero _)

variable {F k V I J : Type*} [Field F] [Field k] [Algebra k F]
variable {S : PoleResidues k F V} {A : PlaceSystem S} {O : ResidueRings S} {x y : I → F} {K P : ℕ}
namespace Events
variable (C : Events (J := J) A x y K P)

private def dl (j : J×Bool) := if j.2 then C.r j.1 else C.l j.1
private def dr (j : J×Bool) := if j.2 then C.l j.1 else C.r j.1

open scoped Classical in
/-- Add both orientations, without changing any of the heights, layer counts,
place orders or ramification excesses. -/
def twice : Events (J := J×Bool) A x y (2*K) (2*P) where
  marks := C.marks ×ˢ univ
  l := C.dl
  r := C.dr
  place := fun j => C.place j.1
  level := fun j => C.level j.1
  multiplicity := fun j => C.multiplicity j.1
  ram := C.ram
  lam := C.lam
  depth := fun j hj => C.depth j.1 (mem_product.mp hj).1
  reg_x := by rintro ⟨j,h⟩ hj i hi; apply C.reg_x j (mem_product.mp hj).1; cases h <;> simpa [dl,dr,or_comm] using hi
  reg_y := by rintro ⟨j,h⟩ hj i hi; apply C.reg_y j (mem_product.mp hj).1; cases h <;> simpa [dl,dr,or_comm] using hi
  diff_x := by
    rintro ⟨j,h⟩ hj; have hx := C.diff_x j (mem_product.mp hj).1
    cases h <;> simp only [dl,dr,Bool.false_eq_true,↓reduceIte] <;> first | exact hx | simpa only [← neg_sub (x (C.l j)) (x (C.r j)),(A.val _).map_neg] using hx
  diff_y := by
    rintro ⟨j,h⟩ hj; have hy := C.diff_y j (mem_product.mp hj).1
    cases h <;> simp only [dl,dr,Bool.false_eq_true,↓reduceIte] <;> first | exact hy | simpa only [← neg_sub (y (C.l j)) (y (C.r j)),(A.val _).map_neg] using hy
  lam_val := fun j hj => C.lam_val j.1 (mem_product.mp hj).1
  cap := by
    intro i v h
    let T := C.marks.filter fun j => (C.l j=i ∨ C.r j=i) ∧ (C.place j,C.level j)=(v,h)
    refine (card_le_card (t := T ×ˢ (univ:Finset Bool)) ?_).trans ?_
    · rintro ⟨j,b⟩ hj; obtain ⟨hj,hi,hj'⟩ := mem_filter.mp hj
      apply mem_product.mpr; refine ⟨mem_filter.mpr ⟨(mem_product.mp hj).1,?_,hj'⟩,mem_univ _⟩
      cases b <;> simpa [dl,dr,or_comm] using hi
    · rw [card_product,card_univ,Fintype.card_bool,mul_comm]; exact Nat.mul_le_mul_left _ (C.cap i v h)
  pair := by
    intro i i'
    let L := C.marks.filter fun j => C.l j=i ∧ C.r j=i'
    let R := C.marks.filter fun j => C.l j=i' ∧ C.r j=i
    let F := L ×ˢ ({false} : Finset Bool); let T := R ×ˢ ({true} : Finset Bool)
    refine (card_le_card (t := F∪T) ?_).trans ((card_union_le ..).trans ?_)
    · rintro ⟨j,b⟩ hj; obtain ⟨hj,hi,hi'⟩:=mem_filter.mp hj; cases b
      · exact mem_union_left _ <| mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hj).1, hi, hi'⟩,mem_singleton_self _⟩
      · exact mem_union_right _ <| mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hj).1,hi',hi⟩,mem_singleton_self _⟩
    · simpa only [F,T,card_product,card_singleton,mul_one,two_mul] using Nat.add_le_add (C.pair i i') (C.pair i' i)

open scoped Classical in
def twiceReversal : Reversal C.twice where
  flip := fun j => (j.1,!j.2)
  injective := by rintro ⟨j,b⟩ ⟨k,b'⟩ he; simpa using he
  maps := fun j hj => mem_product.mpr ⟨(mem_product.mp hj).1,mem_univ _⟩
  left := by rintro ⟨j,b⟩ _; cases b <;> rfl
  right := by rintro ⟨j,b⟩ _; cases b <;> rfl
  place := fun _ _ => rfl
  level := fun _ _ => rfl

open scoped Classical in
/-- Purely local analytic oracle requested of the residue/ordinary-sheet modules.
Crucially the `i` in the witness can be **either** endpoint of the original
(non-reversed) true record. -/
def LocalPackets (D a b : ℕ) := ∀ Q : F[X][Y], Irreducible Q → 0 < (Bivariate.swap Q).natDegree → (Bivariate.swap Q).natDegree ≤ a →
    0 < Q.natDegree → Q.natDegree ≤ b → ∀ p : V×ℕ, ∀ Z : Finset I,
    (∀ i ∈ Z, ∃ j ∈ C.marks, C.key j=p ∧ (C.l j=i ∨ C.r j=i) ∧ Simple Q (x i) (y i) ∧ dxEval Q (x i) (y i) ≠ 0 ∧
      A.val p.1 (slope Q (C.lam p.1) (x i) (y i) - C.lam p.1*rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) < 1) →
    (∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ¬ Agrees A x p i j) → Z.card ≤ D*(a+b+1)^2

open scoped Classical in
/-- Complete global-to-local bound, for the original oriented/undirected finite
list of genuine events and the size cutoff now explicitly quadratic in `X+1`. -/
theorem sparse_count_of_local [Infinite V] [CharZero F] [Fintype I] (Oa : Compatible A O)
    {H q X D : ℕ} (hH : 0<H) (hK : 0<K) (hq : 0<q) (hinj : Function.Injective x)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ X*H)
    {E₀ Δ : V →₀ ℕ} (hE : mass V E₀ ≤ X*H) (hd : 0 < mass V Δ)
    (bank : ∀ l : ℕ, mass V Δ*(l+1) ≤ Module.finrank k (S.bounded (E₀+l•Δ)))
    (hRam : mass V C.ram ≤ X*H) (hPair : P ≤ K*H) (hL : (C.marks.image C.key).card ≤ K*Fintype.card I*H)
    (hn : contactThreshold q (2*K) (4*(2*K)^3*D) 1*(X+1)^2 ≤ Fintype.card I) :
    let b := highB (2*K) (8*(3*q))
    LocalPackets C D (highA b X) b → q*C.marks.card ≤ (Fintype.card I)^2*H := by
  classical
  intro b oracle
  have hp : 2*P ≤ (2*K)*H := (Nat.mul_le_mul_left 2 hPair).trans_eq (by ring)
  have hl : (C.twice.marks.image C.twice.key).card ≤ 2*K*Fintype.card I*H := calc
    _ ≤ (C.marks.image C.key).card := card_le_card <| by intro p hi; obtain ⟨j,hj,rfl⟩:=mem_image.mp hi; exact mem_image_of_mem C.key (mem_product.mp hj).1
    _ ≤ _ := hL.trans <| by rw [mul_assoc 2 K, mul_assoc 2]; omega
  have hh := C.twice.sparse_count_of_separated (X := X) (q := q) C.twiceReversal Oa hH (by positivity) hq hinj hx hy hE hd bank hRam hp hl
    ((contactThreshold_growth ..).trans hn) ?_
  · change q*(C.marks ×ˢ (univ:Finset Bool)).card ≤ _ at hh; simp only [card_product,card_univ,Fintype.card_bool] at hh
    exact (Nat.mul_le_mul_left _ (by omega : C.marks.card ≤ C.marks.card*2)).trans hh
  · intro Q hQ₁ hQ₂ hQ₃ hQ₄ hQ₅ p Z hZ hsep; apply oracle Q hQ₁ hQ₂ hQ₃ hQ₄ hQ₅ p Z _ hsep
    intro i hi; obtain ⟨⟨j,bj⟩,hm,hp,he,hS,hN,hW⟩ := hZ i hi
    have hm' := (mem_product.mp hm).1
    change C.key j=p at hp; subst p
    cases bj
    · change C.l j=i at he; subst i; exact ⟨j,hm',rfl,Or.inl rfl,hS,hN,hW⟩
    · change C.r j=i at he; subst i; refine ⟨j,hm',rfl,Or.inr rfl,hS,hN,?_⟩
      change A.val (C.place j) (slope Q (C.lam (C.place j)) (x (C.r j)) (y (C.r j))-C.lam (C.place j)*rawSec (x (C.r j)) (y (C.r j)) (x (C.l j)) (y (C.l j))) < 1 at hW
      rwa [rawSec_symm] at hW

end Events
end Erdos104.JetInterpolation
