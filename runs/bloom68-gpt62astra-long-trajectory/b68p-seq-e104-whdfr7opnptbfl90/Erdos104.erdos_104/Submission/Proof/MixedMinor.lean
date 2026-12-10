import Submission.Proof.MixedMinorMotion
import Submission.Proof.NonstationaryDerivation

/-! # Fixed mixed minor: derivations and algebraic recovery

Distances of *all* pins, including two rows or two columns, are algebraic
over the field of the actual rectangle quotients. There is no positivity
hypothesis; the two isotropic coordinates are independent field coordinates.
-/
namespace MixedMinor
noncomputable section
variable {K I : Type*} [Field K]

def gamma (t : K) := t - t⁻¹

def rectangle (T : I → Fin 4 → K) (r : I) (c : Fin 4) (i : I) (j : Fin 4) :=
  T i j * T r c / (T i c * T r j)

structure Good (P : I → Pt K) (A : Fin 4 → Pt K) (T : I → Fin 4 → K) : Prop where
  nonzero : ∀ i j, T i j ≠ 0
  trace : ∀ i j, distSq (P i) (A j) = 2 - T i j - (T i j)⁻¹
  noniso : ∀ i j, i ≠ j → distSq (A i) (A j) ≠ 0
  rank : RowRank P
  three : ThreeDirections P A (fun i j ↦ gamma (T i j))

theorem turn_square {t : K} (h : t ≠ 0) : gamma t ^ 2 =
    (2-t-t⁻¹)*((2-t-t⁻¹)-4) := by unfold gamma; field_simp; ring

variable {k : Type*} [Field k] [Algebra k K]
def velocity (D : Derivation k K K) (P : Pt K) : Pt K := (D P.1,D P.2)

def logD (D : Derivation k K K) (x : K) := D x / x

private theorem logD_mul (D : Derivation k K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    logD D (x*y) = logD D x + logD D y := by
  simp only [logD,D.leibniz,smul_eq_mul]; field_simp; ring

private theorem logD_div (D : Derivation k K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    logD D (x/y) = logD D x - logD D y := by
  simp only [logD,D.leibniz_div,smul_eq_mul]; field_simp

theorem additive_offsets (D : Derivation k K K) (T : I → Fin 4 → K) (r : I) (c : Fin 4)
    (hn : ∀ i j, T i j ≠ 0) (hr : ∀ i j, D (rectangle T r c i j) = 0) :
    ∃ (a : I → K) (b : Fin 4 → K), ∀ i j, logD D (T i j) = a i + b j := by
  refine ⟨fun i ↦ logD D (T i c),fun j ↦ logD D (T r j)-logD D (T r c),fun i j ↦ ?_⟩
  have h : logD D (rectangle T r c i j) = 0 := by simp only [logD,hr,zero_div]
  rw [rectangle,logD_div D (mul_ne_zero (hn i j) (hn r c)) (mul_ne_zero (hn i c) (hn r j)),
    logD_mul D (hn i j) (hn r c),logD_mul D (hn i c) (hn r j)] at h
  linear_combination h

theorem derivation_motion [CharZero K] {P : I → Pt K} {A : Fin 4 → Pt K} {T : I → Fin 4 → K}
    (H : Good P A T) (r : I) (c : Fin 4) (D : Derivation k K K)
    (hr : ∀ i j, D (rectangle T r c i j) = 0) :
    ∃ B s, (∀ j, velocity D (A j) = killing B s (A j)) ∧ ∀ i, velocity D (P i) = killing B s (P i) := by
  obtain ⟨a,b,hab⟩ := additive_offsets D T r c H.nonzero hr
  apply common_motion P A _ _ b _ a H.rank H.noniso H.three
  · intro i j
    simp only [rad,map_mul,map_sub,map_ofNat,atPt_dx,atPt_dy]
    change _ = distSq (P i) (A j) * (distSq (P i) (A j) - 4)
    rw [H.trace]; exact turn_square (H.nonzero i j)
  · intro i j
    have h := congrArg D (H.trace i j)
    simp only [distSq,D.leibniz,map_sub,smul_eq_mul,D.leibniz_inv,show D (2:K) = 0 from D.map_natCast 2] at h
    simp only [flux,map_add,map_mul,atPt_dx,atPt_dy,atPt_C,velocity,← hab,logD,gamma]
    have hn := H.nonzero i j
    field_simp [hn] at h ⊢; linear_combination -h

abbrev pin (P : I → Pt K) (A : Fin 4 → Pt K) := Sum.elim P A

theorem derivation_distance [CharZero K] {P : I → Pt K} {A : Fin 4 → Pt K} {T : I → Fin 4 → K}
    (H : Good P A T) (r : I) (c : Fin 4) (D : Derivation k K K) (hr : ∀ i j, D (rectangle T r c i j) = 0)
    (e f : I ⊕ Fin 4) : D (distSq (pin P A e) (pin P A f)) = 0 := by
  obtain ⟨B,s,hA,hP⟩ := derivation_motion H r c D hr
  have h (e) : velocity D (pin P A e) = killing B s (pin P A e) := by cases e <;> first | apply hA | apply hP
  simp only [distSq,D.leibniz,map_sub,smul_eq_mul]
  rw [show D (pin P A e).1 = _ from congrArg Prod.fst (h e),show D (pin P A f).1 = _ from congrArg Prod.fst (h f),
    show D (pin P A e).2 = _ from congrArg Prod.snd (h e),show D (pin P A f).2 = _ from congrArg Prod.snd (h f)]
  dsimp only [killing]; ring

/-- Any subfield containing the rectangles captures the distances up to algebraicity. -/
theorem algebraic_distance [CharZero K] {P : I → Pt K} {A : Fin 4 → Pt K} {T : I → Fin 4 → K}
    (H : Good P A T) (r : I) (c : Fin 4) (hr : ∀ i j, rectangle T r c i j ∈ Set.range (algebraMap k K))
    (e f : I ⊕ Fin 4) : IsAlgebraic k (distSq (pin P A e) (pin P A f)) := by
  by_contra ht
  obtain ⟨D,hD⟩ := Audit104.Nonstationary.exists_derivation_one ht
  have h := derivation_distance H r c D (fun i j ↦ by obtain ⟨t,ht⟩ := hr i j; rw [← ht,D.map_algebraMap]) e f
  exact zero_ne_one (h.symm.trans hD)

end
end MixedMinor
