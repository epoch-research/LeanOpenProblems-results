import Submission.JetEvents

/-! # Finite budget for genuine weighted jet contacts on a whole diagram -/

open Finset Polynomial
open scoped WithZero Polynomial.Bivariate

namespace Erdos104.JetInterpolation

variable {F k V I J : Type*} [Field F] [Field k] [Algebra k F]
variable {S : PoleResidues k F V} {A : PlaceSystem S} {O : ResidueRings S}
variable {x y : I → F} {K P X q H P₀ : ℕ}

/-- Size threshold, at fixed density, endpoint bound and packet constant. -/
def contactThreshold (q K P₀ X : ℕ) :=
  let t := 3*q
  let b := highB K (8*t)
  let a := highA b X
  lowThreshold X (K*b) t + t*K*(2*b)*X + 4*t + 2*t*K*highThreshold a b K (8*t) (P₀*(2*t*K)^3) + 1

namespace Events
variable (C : Events (J := J) A x y K P)

/-- Reversing an oriented record without changing its place or depth. -/
structure Reversal where
  flip : J → J
  injective : Function.Injective flip
  maps : ∀ j ∈ C.marks, flip j ∈ C.marks
  left : ∀ j ∈ C.marks, C.l (flip j)=C.r j
  right : ∀ j ∈ C.marks, C.r (flip j)=C.l j
  place : ∀ j ∈ C.marks, C.place (flip j)=C.place j
  level : ∀ j ∈ C.marks, C.level (flip j)=C.level j

open scoped Classical in
theorem Reversal.balanced {C : Events (J := J) A x y K P} (R : Reversal C) (b : ℕ) :
    Balanced (C.high b).marks (C.high b).l (C.high b).r := by
  classical
  refine balanced_of_flip _ _ _ R.flip R.injective ?_ (fun j hj => R.left _ (mem_filter.mp hj).1) (fun j hj => R.right _ (mem_filter.mp hj).1)
  intro j hj; obtain ⟨hj,hb⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨R.maps j hj,by simpa only [isHigh,R.place j hj,R.level j hj] using hb⟩

open scoped Classical in
/-- From one local ordinary packet estimate to the desired upper bound on the
weighted mass of a reversible contact diagram. All heights are ordinary pole
degrees for `S`. In particular *no* uniform global dimension bound, degree
bound on a site presentation, or assumption on the genus of a local splitting
field of the implicit equation is required. -/
theorem sparse_count [Infinite V] [CharZero F] [Fintype I] (R : Reversal C) (Oa : Compatible A O)
    (hH : 0<H) (hK : 0<K) (hq : 0<q) (hinj : Function.Injective x)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ X*H)
    {E₀ Δ : V →₀ ℕ} (hE : mass V E₀ ≤ X*H) (hd : 0 < mass V Δ)
    (bank : ∀ l : ℕ, mass V Δ*(l+1) ≤ Module.finrank k (S.bounded (E₀+l•Δ)))
    (hRam : mass V C.ram ≤ X*H) (hPair : P ≤ K*H) (hn : contactThreshold q K P₀ X ≤ Fintype.card I) :
    let n := Fintype.card I
    let b := highB K (8*(3*q))
    let a := highA b X
    (∀ Q : F[X][Y], Irreducible Q → 0 < (Bivariate.swap Q).natDegree → (Bivariate.swap Q).natDegree ≤ a →
        0 < Q.natDegree → Q.natDegree ≤ b → ∀ T ⊆ (C.high b).marks, (∀ j ∈ T, (C.high b).Witness (C.euler b) Q j) →
          T.card^2 ≤ P₀*(a+b+1)^2*n^3*H^2) →
      q*C.marks.card ≤ n^2*H := by
  classical
  intro n b a packet
  let t := 3*q
  have ht : 0<t := by dsimp [t]; positivity
  have hb : 0<b := by dsimp [b,highB]; positivity
  change lowThreshold X (K*b) t + t*K*(2*b)*X + 4*t + 2*t*K*highThreshold a b K (8*t) (P₀*(2*t*K)^3) +1 ≤ n at hn
  have hi : t*(C.high b).marks.card ≤ n^2*H := by
    by_contra! hh
    have hc := (C.high b).dense_size (X := X) (q := t) hH hK ht (C.euler b) (R.balanced b) hx hy hinj hd bank hE le_rfl hPair hh.le packet
    change n ≤ 4*t+2*t*K*highThreshold a b K (8*t) (P₀*(2*t*K)^3) at hc; omega
  let U := C.marks.filter fun j => ¬ C.isHigh b j ∧ C.ram (C.place j)=0
  let V₀ := C.marks.filter fun j => ¬ C.isHigh b j ∧ C.ram (C.place j) ≠ 0
  have hu : t*U.card ≤ n^2*H := by
    refine low_count hinj hH (Nat.mul_pos hK hb) ht hx hy hE hd bank U C.l C.r C.place
      (fun j hj => C.unramified Oa j (mem_filter.mp hj).1 (mem_filter.mp hj).2.2) (C.low_cap b) ?_ (by omega)
    intro i j
    refine (card_le_card ?_).trans ((C.pair i j).trans (hPair.trans <| Nat.mul_le_mul_right H <| Nat.le_mul_of_pos_right K hb))
    intro z hz; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
  have hv : t*V₀.card ≤ n^2*H := calc
    _ ≤ t*(K*((2*b)*mass V C.ram)*n) := Nat.mul_le_mul_left _ (C.ramified_low b)
    _ ≤ t*(K*((2*b)*(X*H))*n) := by gcongr
    _ = (t*K*(2*b)*X)*(n*H) := by ring
    _ ≤ n*(n*H) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  let L := C.marks.filter fun j => ¬ C.isHigh b j
  let P₁ j := C.ram (C.place j)=0
  have hcom := card_filter_add_card_filter_not (s := C.marks) (C.isHigh b)
  change (C.high b).marks.card+L.card=C.marks.card at hcom
  have hpart := card_filter_add_card_filter_not (s := L) P₁
  have hu' : L.filter P₁=U := by simp [L,U,P₁,filter_filter]
  have hv' : (L.filter fun j => ¬ P₁ j)=V₀ := by simp [L,V₀,P₁,filter_filter]
  rw [hu',hv'] at hpart
  have hh := congrArg (q*·) hcom; have hp := congrArg (q*·) hpart; simp only [mul_add] at hh hp
  dsimp [t] at hi hu hv; rw [mul_assoc 3] at hi hu hv; omega

end Events
end Erdos104.JetInterpolation
