import Submission.E773.Ensemble
import Submission.E773.PrimeGeometry
/-! Integer geometry and cardinality of every ensemble of split-prime representatives. -/

namespace E773.PrimeBand
open Finset Erdos773.PrimeBand

noncomputable section
variable {l : ℕ} (B : PrimeBand l)

private def pn (x : B.reps) : ℕ := (D x.1).toNat

private lemma d_nonneg (x : Ang) : 0 ≤ D x := add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem pn_cast (x : B.reps) : (pn B x : ℤ) = D x.1 :=
  Int.toNat_of_nonneg (d_nonneg _)

private theorem pn_prime (x : B.reps) : Nat.Prime (pn B x) := B.prime _ x.property

private theorem pn_inj : Function.Injective (pn B) := by
  intro x y h
  apply Subtype.ext <| B.norm_inj _ x.property _ y.property ?_
  rw [← pn_cast B x,← pn_cast B y,h]

private def liftPt (u : ℕ × ℕ) : Ang := (u.1,u.2)

private theorem lift_inj : Function.Injective liftPt := by
  intro x y h
  exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst h)) (Int.ofNat_inj.mp (congrArg Prod.snd h))

private def root (x : B.reps) : OrderedRoot (pn B x) :=
  let ha := B.octant _ x.property
  let hx : 0 ≤ x.1.1 := (ha.1.trans ha.2).le
  let hy : 0 ≤ x.1.2 := ha.1.le
  { x := x.1.1.toNat, y := x.1.2.toNat
    y_pos := by omega
    y_lt_x := by omega
    norm_eq := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [pn_cast, Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,D] }

private theorem lift_root (x : B.reps) : liftPt ((root B x).x,(root B x).y) = x.1 := by
  obtain ⟨h,h'⟩ := B.octant _ x.property
  exact Prod.ext (Int.toNat_of_nonneg (h.trans h').le) (Int.toNat_of_nonneg h.le)

private theorem lifted_direction {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q) :
    liftPt (direction a b) = spin (liftPt (a.x,a.y)) (liftPt (b.x,b.y)) := by
  dsimp [liftPt,direction,rotRe,spin]
  rw [rotImAbs_eq_natAbs,Int.natCast_natAbs,abs_sub_comm]

private theorem spec_direction (x y : B.reps) :
    liftPt (direction (root B x) (root B y)) = spin x.1 y.1 := by
  rw [lifted_direction,lift_root,lift_root]

/-- Properties of a physical unsigned prime-pair orientation. -/
structure FrameSpec (l : ℕ) (a : Ang) : Prop where
  pos : 0 < a.2
  lt : a.2 < a.1
  ub : a.1 ≤ (short l : ℤ)
  lb_norm : (height l : ℤ) ≤ 16*D a
  ub_norm : D a ≤ (height l : ℤ)
  pos_U : 0 < U a
  pos_V : 0 < V a
  lt_UD : U a < D a
  lt_VD : V a < D a
  primitive : IsCoprime a.1 a.2
  coprime_DU : IsCoprime (D a) (U a)
  coprime_DV : IsCoprime (D a) (V a)
  coprime_UV : IsCoprime (U a) (V a)

lemma frame_spec {a : Ang} (ha : a ∈ B.angles) : FrameSpec l a := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ha
  obtain ⟨hm,hneq⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  let i : B.reps := ⟨x,hx⟩
  let j : B.reps := ⟨y,hy⟩
  let w := direction (root B i) (root B j)
  have hspec : DirectionSpec (pn B i) (pn B j) w := direction_spec _ _ (pn_prime ..) (pn_prime ..)
    ((pn_inj B).ne fun h => hneq (congrArg Subtype.val h))
  change FrameSpec l (spin i.1 j.1)
  rw [← spec_direction B i j]
  change FrameSpec l (liftPt w)
  have hD : D (liftPt w) = (minorD w.1 w.2 : ℕ) := by simp [liftPt,D,minorD]
  have hU : U (liftPt w) = (minorU w.1 w.2 : ℕ) := by
    simp [liftPt,U,minorU, Nat.cast_sub (Nat.pow_le_pow_left hspec.snd_lt_fst.le 2)]
  have hV : V (liftPt w) = (minorV w.1 w.2 : ℕ) := by simp [liftPt,V,minorV]
  have hH : (height l : ℤ) = (short l : ℤ)^2 := by simp only [height,short,Nat.cast_pow,← pow_mul]
  have hnorm : D (liftPt w) = D x * D y := by rw [hD,hspec.norm_eq,Nat.cast_mul,pn_cast,pn_cast]
  obtain ⟨hlx,hux⟩ := B.band _ hx
  obtain ⟨hly,huy⟩ := B.band _ hy
  have hL : (height l : ℤ) ≤ 16 * D (liftPt w) := by
    rw [hnorm,hH,sq]
    calc
      _ ≤ 4*D x*(4*D y) := mul_le_mul hlx hly (by positivity) (by have := d_nonneg x; omega)
      _ = _ := by ring
  have hH' : D (liftPt w) ≤ (height l : ℤ) := by
    rw [hnorm,hH,sq]
    exact mul_le_mul hux huy (d_nonneg _) (by positivity)
  have hu : 0 < minorU w.1 w.2 := minorU_pos hspec.snd_lt_fst
  have hv : 0 < minorV w.1 w.2 := minorV_pos (hspec.snd_pos.trans hspec.snd_lt_fst) hspec.snd_pos
  refine ⟨(by change (0 : ℤ) < (w.2:ℤ); exact_mod_cast hspec.snd_pos), (by change (w.2:ℤ) < (w.1:ℤ); exact_mod_cast hspec.snd_lt_fst), ?_, hL, hH', ?_, ?_, ?_, ?_, hspec.coprime.isCoprime, ?_, ?_, ?_⟩
  · rw [hH,D] at hH'
    have hh : (0:ℤ) ≤ short l := by positivity
    nlinarith [sq_nonneg (liftPt w).2]
  · rw [hU]; exact_mod_cast hu
  · rw [hV]; exact_mod_cast hv
  · rw [hU,hD]; exact_mod_cast (minorU_lt_minorD (d:=w.1) hspec.snd_pos)
  · rw [hV,hD]; exact_mod_cast (minorV_lt_minorD hspec.snd_lt_fst)
  · rw [hD,hU]; exact hspec.coprime_DU.isCoprime
  · rw [hD,hV]; exact hspec.coprime_DV.isCoprime
  · rw [hU,hV]; exact hspec.coprime_UV.isCoprime

/-- Exact cardinality of the ensemble; the unordered norm-prime pair is recovered from D. -/
lemma card_angles : B.angles.card = B.reps.card.choose 2 := by
  classical
  let s : Finset (B.reps × B.reps) := (univ : Finset B.reps).offDiag
  have h : B.angles = (s.image (pairDirection (root B))).image liftPt := by
    rw [Finset.image_image]
    ext v
    constructor
    · intro hv
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hv
      obtain ⟨hm,hne⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      refine mem_image.mpr ⟨(⟨x,hx⟩,⟨y,hy⟩), mem_offDiag.mpr ⟨mem_univ _,mem_univ _,?_⟩, spec_direction B _ _⟩
      exact fun h => hne (congrArg Subtype.val h)
    · intro hv
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hv
      change liftPt (direction (root B x) (root B y)) ∈ B.angles
      rw [spec_direction]
      exact mem_image.mpr ⟨(x.1,y.1), mem_filter.mpr ⟨mem_product.mpr ⟨x.property,y.property⟩, fun h => (mem_offDiag.mp hxy).2.2 (Subtype.ext h)⟩,rfl⟩
  rw [h, card_image_of_injective _ lift_inj, offDiag_image_card (root B) (pn_prime B) (pn_inj B),card_univ,Fintype.card_coe]

/-- Density bound for the unsigned ensemble. Sufficiently large for a budget `K` means here
only `K < short l` in addition to `B.enough K`. -/
lemma height_le_card_angles {K : ℕ} (henough : B.enough K) (hK : K < short l) :
    height l ≤ 4*K^2*B.angles.card := by
  let j := B.reps.card
  have hm : short l ≤ K*j := henough
  have hj : 2 ≤ j := by
    by_contra! H
    have := Nat.mul_le_mul_left K (show j ≤ 1 by omega)
    omega
  have hs : j^2 ≤ 4*(j.choose 2) := by
    rw [Nat.choose_two_right]
    have h := Nat.div_two_mul_two_of_even j.even_mul_pred_self
    have h₁ : j ≤ 2*(j-1) := by omega
    nlinarith [Nat.mul_le_mul_left j h₁]
  calc
    height l = (short l)^2 := by rw [short,height,←pow_mul]
    _ ≤ (K*j)^2 := Nat.pow_le_pow_left hm 2
    _ ≤ 4*K^2*B.angles.card := by rw [card_angles,mul_pow]; nlinarith [Nat.mul_le_mul_left (K^2) hs]

end
end E773.PrimeBand
