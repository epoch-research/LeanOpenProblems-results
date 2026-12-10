import Submission.SMT21.SharedMatch104

/-! # A small family of moving generalized circles from many matching neighbors -/
open TauCeti Finset
open scoped BigOperators WithZero
namespace Erdos104.Wronskian

/-- Split coordinates: affine lines and shifted rectangular hyperbolas are Möbius graphs. -/
inductive ChartSupport (F : Type*)
  | line (m c : F)
  | circle (o u ρ : F)
  deriving DecidableEq

namespace ChartSupport
variable {F : Type*} [Field F]

def fn : ChartSupport F → F → F → F
  | .line m c, x, y => y - (m*x+c)
  | .circle o u ρ, x, y => (x-o)*(y-u)-ρ

def Proper : ChartSupport F → Prop
  | .line m _ => m≠0
  | .circle _ _ ρ => ρ≠0

/-- Solving three equations in the coefficients, using affine interpolation on a collinear triple. -/
theorem exists_through_three (a b : Fin 3 → F) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ W : ChartSupport F, W.Proper ∧ ∀ i, W.fn (a i) (b i) = 0 := by
  classical
  let A := a 0 - a 1
  let B := b 0 - b 1
  let C := a 0 - a 2
  let D := b 0 - b 2
  let E := a 0*b 0 - a 1*b 1
  let G := a 0*b 0 - a 2*b 2
  let Δ := A*D-C*B
  have hA : A≠0 := sub_ne_zero.mpr (ha.ne (by decide))
  have hB : B≠0 := sub_ne_zero.mpr (hb.ne (by decide))
  by_cases h : Δ=0
  · let m := B/A
    refine ⟨.line m (b 0-m*a 0), div_ne_zero hB hA, ?_⟩
    intro i
    dsimp only [fn,m]; field_simp [hA]; dsimp only [A,B]
    dsimp only [Δ,A,B,C,D] at h
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with rfl|rfl|rfl
    · ring
    · ring
    · linear_combination -h
  · let u := (E*D-G*B)/Δ
    let o := (A*G-C*E)/Δ
    have e1 : A*u+B*o=E := by dsimp only [u,o]; field_simp [h]; dsimp only [Δ]; ring
    have e2 : C*u+D*o=G := by dsimp only [u,o]; field_simp [h]; dsimp only [Δ]; ring
    let ρ := (a 0-o)*(b 0-u)
    have he (i : Fin 3) : (a i-o)*(b i-u)=ρ := by
      dsimp only [ρ]; dsimp only [A,B,C,D,E,G] at e1 e2
      have hi : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hi with rfl|rfl|rfl
      · rfl
      · linear_combination e1
      · linear_combination e2
    have hn : ρ ≠ 0 := by
      intro hz
      have hl (i) : a i = o ∨ b i = u := by
        simpa only [hz,mul_eq_zero,sub_eq_zero] using he i
      have h01 := ha.ne (show (0:Fin 3)≠1 by decide)
      have h12 := ha.ne (show (1:Fin 3)≠2 by decide)
      have h02 := ha.ne (show (0:Fin 3)≠2 by decide)
      have g01 := hb.ne (show (0:Fin 3)≠1 by decide)
      have g12 := hb.ne (show (1:Fin 3)≠2 by decide)
      have g02 := hb.ne (show (0:Fin 3)≠2 by decide)
      rcases hl 0 with _|_ <;> rcases hl 1 with _|_ <;> rcases hl 2 with _|_ <;> grind
    exact ⟨.circle o u ρ,hn, fun i => sub_eq_zero.mpr (he i)⟩

variable {K : Type*} [Field K] [Algebra K F]
variable (H : IsFunctionField K F)

def coeff : ChartSupport F → Fin 3 → F
  | .line m c => ![m,c,0]
  | .circle o u ρ => ![o,u,ρ]

noncomputable def coeffCost : ChartSupport F → ℤ
  | .line m c => height0 H m + height0 H c
  | .circle o u ρ => height0 H o + height0 H u + height0 H ρ

theorem height_fn (W : ChartSupport F) (x y : F) :
    height0 H (W.fn x y) ≤ height0 H x + height0 H y + W.coeffCost H := by
  cases W with
  | line m c =>
    dsimp only [fn, coeffCost]
    linarith [height0_sub_le H y (m*x+c), height0_add_le H (m*x) c, height0_mul_le H m x]
  | circle o u ρ =>
    dsimp only [fn, coeffCost]
    linarith [height0_sub_le H ((x-o)*(y-u)) ρ, height0_mul_le H (x-o) (y-u),
      height0_sub_le H x o, height0_sub_le H y u]

private theorem val_mul_lt_of_lt_le (v : Valuation F ℤᵐ⁰) {a b : F} (ha : v a<1) (hb : v b≤1) :
    v (a*b)<1 := by
  rw [v.map_mul]
  exact (mul_le_mul' le_rfl hb).trans_lt (by simpa using ha)

/-- Integral coefficient polynomials of bidegree `(1,1)` preserve congruence. -/
theorem congruent (W : ChartSupport F) (v : Valuation F ℤᵐ⁰) {x y a b : F}
    (hcoeff : ∀ j, v (W.coeff j) ≤ 1) (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hx : v (x-a)<1) (hy : v (y-b)<1) : v (W.fn x y - W.fn a b)<1 := by
  cases W with
  | line m c =>
    have hm := hcoeff 0
    change v m ≤ 1 at hm
    have e : (y-(m*x+c))-(b-(m*a+c)) = (y-b)-(x-a)*m := by ring
    simpa only [fn,e] using v.map_sub_lt hy (val_mul_lt_of_lt_le v hx hm)
  | circle o u ρ =>
    have ho : v o ≤ 1 := hcoeff 0
    have hu : v u ≤ 1 := hcoeff 1
    have hyy : v y≤1 := by simpa only [sub_add_cancel] using v.map_add_le hy.le hb
    have e : ((x-o)*(y-u)-ρ)-((a-o)*(b-u)-ρ) = (x-a)*(y-u)+(y-b)*(a-o) := by ring
    simpa only [fn,e] using v.map_add_lt (val_mul_lt_of_lt_le v hx (v.map_sub_le hyy hu))
      (val_mul_lt_of_lt_le v hy (v.map_sub_le ha ho))

end ChartSupport

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (H : IsFunctionField K F)

/-- For a fixed finite index set each triple of distinct pins determines a support. -/
noncomputable def throughPins {q : ℕ} (a b : Fin q → F) (ha : Function.Injective a)
    (hb : Function.Injective b) (p : Fin 3 ↪ Fin q) : ChartSupport F :=
  (ChartSupport.exists_through_three (a ∘ p) (b ∘ p) (ha.comp p.injective) (hb.comp p.injective)).choose

theorem throughPins_spec {q : ℕ} (a b : Fin q → F) (ha : Function.Injective a)
    (hb : Function.Injective b) (p : Fin 3 ↪ Fin q) :
    (throughPins a b ha hb p).Proper ∧ ∀ i, (throughPins a b ha hb p).fn (a (p i)) (b (p i)) = 0 :=
  (ChartSupport.exists_through_three (a ∘ p) (b ∘ p) (ha.comp p.injective) (hb.comp p.injective)).choose_spec

private theorem zero_free_bound [IsAlgClosed K] {w : F} (hw : w ≠ 0) (Z : Finset (Place K F))
    (hZ : ∀ P ∈ Z, P.valuation w < 1) : (Z.card : ℤ) ≤ height0 H w := by
  classical
  have hdiv : onPlaces Z (fun _ => 1) ≤ zeros0 H w := by
    intro P; rw [onPlaces_apply, zeros0_apply]
    split_ifs with h
    · have hh := (P.valuation_lt_one_iff_ord_pos hw).1 (hZ P h); omega
    · exact le_max_right ..
  simpa only [degree_onPlaces H, zeros0_degree, sum_const, nsmul_eq_mul,mul_one] using
    Divisor.degree_le_of_le hdiv

open Classical in
/-- Every high square-lens neighbor lies on one of finitely many proper generalized circles,
and many of the fixed pins also lie on that same support (arbitrarily many, fixed first). -/
theorem many_pins_support [CharZero K] [CharZero F] [IsAlgClosed K] {M q : ℕ} (hM : 3 ≤ M)
    (hq : sharedMatchThreshold M ≤ q) (a b : Fin q → F) (ha : Function.Injective a)
    (hb : Function.Injective b) :
    ∃ C : ℤ, ∀ x y : F, C < height0 H x → height0 H x = height0 H y →
      (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) →
      ∃ p : Fin 3 ↪ Fin q, let W := throughPins a b ha hb p
        W.fn x y = 0 ∧ M ≤ (univ.filter fun i => W.fn (a i) (b i) = 0).card := by
  classical
  let Q := Fin 3 ↪ Fin q
  let A := throughPins a b ha hb
  let S0 := allOrderSupport H (fun ij : Q×Fin 3 => (A ij.1).coeff ij.2) ∪
    allOrderSupport H (fun ij : Q×Fin q => (A ij.1).fn (a ij.2) (b ij.2))
  let S := pinExclusions H a b S0
  obtain ⟨C0,hC0,h⟩ := many_commonHits_of_threshold H M hq a b ha S
  let L := ∑ p : Q, max 0 ((A p).coeffCost H)
  refine ⟨max C0 (4*L),?_⟩
  intro x y hxy heqh hsq
  obtain ⟨I, hI, hi⟩ := h x y (lt_of_le_of_lt (le_max_left ..) hxy) heqh hsq
  let embI : Fin 3 ↪ I := (Fin.castLEEmb (by simpa using hM.trans hI : 3 ≤ Fintype.card I)).trans
    (Fintype.equivFin I).symm.toEmbedding
  let p := embI.trans (Function.Embedding.subtype _)
  let W := A p
  let U (i : Fin q) := commonHits H x y (a i) (b i) S
  have hit (i : Fin q) (P : Place K F) (hu : P∈U i) :
      P.valuation (W.fn x y-W.fn (a i) (b i)) < 1 := by
    obtain ⟨hP,hx,hy⟩ := (mem_commonHits H ..).1 hu
    obtain ⟨hc,hai,hbi,_⟩ := outside_pinExclusions H hP
    have hcoef (j) : P.ord (W.coeff j)=0 := ord_eq_zero_outside H
      (show P∉allOrderSupport H (fun ij : Q×Fin 3 => (A ij.1).coeff ij.2) from
        fun h => hc (mem_union_left _ h)) (p,j)
    apply W.congruent _ (fun j => P.mem_integers_iff.1 (P.mem_integers_iff_ord_nonneg.2 (hcoef j).ge))
      (P.mem_integers_iff.1 (hai i)) (P.mem_integers_iff.1 (hbi i)) _ hy
    have hn : x-a i ≠ 0 := by intro h; simp [h] at hx
    exact (P.valuation_lt_one_iff_ord_pos hn).2 (by omega)
  have slide (i : Fin q) {P : Place K F} (hp : P∈U i) (hz : W.fn x y=0) : W.fn (a i) (b i)=0 := by
    have hv := hit i P hp
    rw [hz, zero_sub, P.valuation.map_neg] at hv
    by_contra hn
    have hs := (outside_pinExclusions H ((mem_commonHits H ..).1 hp).1).1
    have hout := ord_eq_zero_outside H (show P∉allOrderSupport H
      (fun ij : Q×Fin q => (A ij.1).fn (a ij.2) (b ij.2)) from fun h => hs (mem_union_right _ h)) (p,i)
    exact (P.valuation_lt_one_iff_ord_pos hn).1 hv |>.ne' hout
  have hdj := commonHits_pairwise_disjoint H a b ha x y (S := S) subset_union_right
  have hw : W.fn x y = 0 := by
    by_contra hn
    let T : Finset (Place K F) := univ.biUnion fun j : Fin 3 => U (p j)
    have hbound := zero_free_bound H hn T (fun P hP => by
      obtain ⟨j,_,hj⟩ := mem_biUnion.1 hP
      have he : W.fn (a (p j)) (b (p j)) = 0 := (throughPins_spec a b ha hb p).2 j
      simpa only [he, sub_zero] using hit (p j) P hj)
    have ht : #T = ∑ j : Fin 3, (U (p j)).card := card_biUnion (fun i _ j _ hij => hdj (p.injective.ne hij))
    have hbig := sum_le_sum (s := univ) (fun j _ => hi (p j) (embI j).property)
    have hsize : 9*height0 H x ≤ 4*(T.card : ℤ) := by
      change ∑ _j : Fin 3, 3*height0 H x ≤ ∑ j : Fin 3, 4*((U (p j)).card : ℤ) at hbig
      rw [ht,Nat.cast_sum]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum] at hbig
      linarith
    have hc : W.coeffCost H ≤ L := (le_max_right 0 _).trans
      (single_le_sum (f := fun p : Q => max 0 ((A p).coeffCost H)) (fun j _ => le_max_left ..) (mem_univ p))
    have hl : 4*L < height0 H x := (le_max_right ..).trans_lt hxy
    have hupp := W.height_fn H x y
    linarith
  refine ⟨p,hw,hI.trans (card_le_card ?_)⟩
  intro i hIi
  have hpos := hi i hIi
  have hxy' := lt_of_le_of_lt hC0 ((le_max_left ..).trans_lt hxy)
  have hcard : 0 < (U i).card := by exact_mod_cast (show (0:ℤ) < (U i).card from by dsimp only [U]; omega)
  obtain ⟨P,hP⟩ := card_pos.mp hcard
  exact mem_filter.mpr ⟨mem_univ _,slide i hP hw⟩

end Erdos104.Wronskian
