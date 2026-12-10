import Mathlib

/-! Adaptive complementary cuts covering any finite three-dimensional point
 cloud. All degree bounds refer to actual polynomials, so that a standard
 decomposition of a proper complete intersection supplies the curve components. -/

namespace Erdos1083.CurveCover3

open Finset MvPolynomial

variable {K σ : Type*} [Field K]

/-- A rectangular monomial box larger than the number of point constraints
 yields a nonzero annihilating polynomial in that box. -/
theorem box_vanisher [Fintype σ] (P : Finset (σ → K)) (b : σ → ℕ)
    (h : P.card < ∏ i, (b i + 1)) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ (∀ i, p.degreeOf i ≤ b i) ∧
      ∀ x ∈ P, eval x p = 0 := by
  classical
  let I := (i : σ) → Fin (b i + 1)
  let m : I → σ →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  have hminj : Function.Injective m := by
    intro x y he
    funext i
    apply Fin.ext
    exact congrFun (congrArg (fun z : σ →₀ ℕ => Finsupp.equivFunOnFinite z) he) i
  let val : I → P → K := fun e x => eval x.val (monomial (m e) 1)
  have hd : ¬ LinearIndependent K val := by
    intro hi
    have hi' := hi.fintype_card_le_finrank
    simp [I, Fintype.card_pi] at hi'
    omega
  rcases Fintype.not_linearIndependent_iff.mp hd with ⟨c, hc, i, hi⟩
  let p : MvPolynomial σ K := ∑ e, monomial (m e) (c e)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro h0
    have hcc : coeff (m i) p = c i := by
      dsimp [p]
      rw [coeff_sum, Fintype.sum_eq_single i]
      · simp [coeff_monomial]
      · intro j hj
        rw [coeff_monomial, if_neg (hminj.ne hj)]
    rw [h0, coeff_zero] at hcc
    exact hi hcc.symm
  · intro j
    apply (degreeOf_sum_le ..).trans
    apply Finset.sup_le; intro e he
    by_cases hce : c e = 0
    · simp [hce]
    · rw [degreeOf_monomial_eq _ _ hce]
      change ((e j).val : ℕ) ≤ b j
      exact Nat.le_of_lt_succ (e j).isLt
  · intro x hx
    have hxv := congrFun hc (⟨x,hx⟩ : P)
    simpa [p, val, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hxv

/-- Bounding total degree by the sum of degrees in the separate coordinates. -/
theorem totalDegree_le_sum [Fintype σ] (p : MvPolynomial σ K) :
    p.totalDegree ≤ ∑ i, p.degreeOf i := by
  apply Finset.sup_le; intro m hm
  rw [Finsupp.sum_fintype m _ (by simp)]
  exact sum_le_sum fun i _ => monomial_le_degreeOf i hm

/-- Extract irreducible factors whose zero loci cover `V(p)`, without
 multiplicities and with the sum of degrees bounded by `deg p`. -/
theorem irreducible_cover (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ F : Finset (MvPolynomial σ K),
      (∀ f ∈ F, Irreducible f) ∧ (∑ f ∈ F, f.totalDegree) ≤ p.totalDegree ∧
      ∀ x, eval x p = 0 → ∃ f ∈ F, eval x f = 0 := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hp rfl)
  | unit p hu =>
    refine ⟨∅, by simp, by simp, ?_⟩
    intro x hx
    exact False.elim ((hu.map (eval x)).ne_zero hx)
  | mul p f hp₀ hf ih =>
    rcases ih hp₀ with ⟨F,hF,hd,hZ⟩
    refine ⟨insert f F, ?_, ?_, ?_⟩
    · intro g hg; rcases mem_insert.mp hg with rfl | hg
      · exact hf
      · exact hF g hg
    · rw [totalDegree_mul_of_isDomain hf.ne_zero hp₀]
      by_cases hfin : f ∈ F
      · rw [insert_eq_of_mem hfin]; omega
      · rw [sum_insert hfin]; omega
    · intro x hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hx | hx
      · exact ⟨f, mem_insert_self .., hx⟩
      · rcases hZ x hx with ⟨g,hg,hgx⟩
        exact ⟨g, mem_insert_of_mem hg, hgx⟩

private theorem positive_degree_of_irreducible {p : MvPolynomial σ K} (hi : Irreducible p) :
    0 < p.totalDegree := by
  by_contra! hh
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hh)
  have hc : coeff 0 p ≠ 0 := by
    intro h; rw [h, map_zero] at he; exact hi.ne_zero he
  exact hi.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map (C (σ := σ)))

/-- A complementary cut adapted to a population `P` assigned to one surface.
 Compared to a fixed uniform degree bound, the weighted degree cost charges
 large populations only once, rather than once per irreducible surface. -/
theorem complementary_cut (r : ℕ) (hr : 0 < r) (P : Finset (Fin 3 → K))
    (f : MvPolynomial (Fin 3) K) (hf : Irreducible f) (hd : f.totalDegree ≤ 3*r) :
    ∃ g : MvPolynomial (Fin 3) K, g ≠ 0 ∧ ¬ f ∣ g ∧ (∀ x ∈ P, eval x g = 0) ∧
      r * (f.totalDegree * g.totalDegree) ≤ 15 * r^2 * f.totalDegree + 9 * P.card := by
  classical
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (univ : Finset (Fin 3))
    (fun i => f.degreeOf i) univ_nonempty
  let w := f.degreeOf i
  have h3 : f.totalDegree ≤ 3 * w := (totalDegree_le_sum f).trans (by
    simpa [w] using univ.sum_le_card_nsmul (fun j => f.degreeOf j) w hmax)
  have hw0 : 0 < w := by have := positive_degree_of_irreducible hf; omega
  have hw : w ≤ 3*r := (degreeOf_le_totalDegree f i).trans hd
  let q := P.card / (r*w)
  have hq₀ : 0 ≤ (q : ℤ) := by positivity
  let b : Fin 3 → ℕ := fun j => if j = i then w-1 else r+q
  have hprod : (∏ j, (b j + 1)) = w*(r+q+1)^2 := by
    have hw' : w-1+1 = w := by omega
    rw [Fin.prod_univ_three]; dsimp only [b]
    fin_cases i <;> simp +decide [hw', pow_two] <;> ring
  have hcard : P.card < ∏ j, (b j + 1) := calc
    _ < (r*w)*(q+1) := Nat.lt_mul_div_succ _ (by positivity)
    _ = w * (r * (q+1)) := by ring
    _ ≤ w*(r+q+1)^2 := by rw [pow_two]; gcongr <;> omega
    _ = _ := hprod.symm
  obtain ⟨g,hg,hdeg,hvan⟩ := box_vanisher P b hcard
  have hn : ¬f ∣ g := by
    rintro ⟨u,rfl⟩
    have hu : u ≠ 0 := by intro h; simp [h] at hg
    have hv := hdeg i
    rw [degreeOf_mul_eq hf.ne_zero hu] at hv
    simp only [b, if_true] at hv
    change w + _ ≤ w-1 at hv
    omega
  have hgt : g.totalDegree ≤ 15*r + 3*q := calc
    g.totalDegree ≤ ∑ j, g.degreeOf j := totalDegree_le_sum g
    _ ≤ ∑ j, b j := sum_le_sum fun j _ => hdeg j
    _ ≤ 3*(w+r+q) := by
      apply le_trans (univ.sum_le_card_nsmul b (w+r+q) ?_) (by simp)
      intro j _; dsimp [b]; split_ifs <;> omega
    _ ≤ _ := by omega
  have hquot : r*w*q ≤ P.card := by simpa [q, mul_comm] using Nat.div_mul_le_self P.card (r*w)
  refine ⟨g,hg,hn,hvan, ?_⟩
  calc
    _ ≤ r * (f.totalDegree * (15*r+3*q)) := by gcongr
    _ = 15 * r^2 * f.totalDegree + 3 * (r * f.totalDegree * q) := by ring
    _ ≤ 15 * r^2 * f.totalDegree + 3 * (r * (3*w) * q) := by gcongr
    _ = 15 * r^2 * f.totalDegree + 9 * (r*w*q) := by ring
    _ ≤ _ := by gcongr

/-- In affine three-space, any at most `r^3` points admit an assigned cover by
 proper complete-intersection curves with total product-degree budget `54*r²`.
 Each carrier is specified by one irreducible polynomial and a second
 polynomial not divisible by it. Valid over every field. -/
theorem exists_proper_cuts (P : Finset (Fin 3 → K)) (r : ℕ) (hr : 0 < r)
    (hP : P.card ≤ r^3) :
    ∃ (F : Finset (MvPolynomial (Fin 3) K))
      (g : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K)
      (bag : MvPolynomial (Fin 3) K → Finset (Fin 3 → K)),
      (∀ f ∈ F, Irreducible f ∧ g f ≠ 0 ∧ ¬ f ∣ g f) ∧
      (∀ f ∈ F, ∀ x ∈ bag f, eval x f = 0 ∧ eval x (g f) = 0) ∧
      (∀ x, x ∈ P ↔ ∃ f ∈ F, x ∈ bag f) ∧
      (∑ f ∈ F, (bag f).card) = P.card ∧
      (∑ f ∈ F, f.totalDegree * (g f).totalDegree) ≤ 54*r^2 := by
  classical
  have hbox : P.card < ∏ _ : Fin 3, (r + 1) := by
    simp only [prod_const, card_univ, Fintype.card_fin]
    nlinarith
  obtain ⟨p,hp,hdeg,hvan⟩ := box_vanisher P (fun _ => r) hbox
  have hd₀ : p.totalDegree ≤ 3 * r := (totalDegree_le_sum p).trans (by
    simpa using univ.sum_le_card_nsmul (fun i => p.degreeOf i) r (fun i _ => hdeg i))
  obtain ⟨F,hF,hdegF,hzeros⟩ := irreducible_cover p hp
  let choose : (Fin 3 → K) → MvPolynomial (Fin 3) K := fun x =>
    if hx : x ∈ P then Classical.choose (hzeros x (hvan x hx)) else 0
  have hchoose x (hx : x ∈ P) : choose x ∈ F ∧ eval x (choose x) = 0 := by
    simpa [choose, hx] using Classical.choose_spec (hzeros x (hvan x hx))
  let bag := fun f => P.filter fun x => choose x = f
  have hsum : (∑ f ∈ F, (bag f).card) = P.card := by
    simpa [bag] using sum_fiberwise_of_maps_to (fun x hx => (hchoose x hx).1) (fun _ => (1 : ℕ))
  have hdf (f) (hf' : f ∈ F) : f.totalDegree ≤ 3 * r :=
    (single_le_sum (f := fun p : MvPolynomial (Fin 3) K => p.totalDegree) (by simp) hf').trans
      (hdegF.trans hd₀)
  let g : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K := fun f =>
    if hf : f ∈ F then Classical.choose (complementary_cut r hr (bag f) f (hF f hf) (hdf f hf))
    else 0
  have hg f (hf : f ∈ F) : g f ≠ 0 ∧ ¬f ∣ g f ∧ (∀ x ∈ bag f, eval x (g f) = 0) ∧
      r * (f.totalDegree * (g f).totalDegree) ≤ 15*r^2 * f.totalDegree + 9*(bag f).card := by
    simpa [g, hf] using Classical.choose_spec (complementary_cut r hr (bag f) f (hF f hf) (hdf f hf))
  refine ⟨F,g,bag,fun f hf => ⟨hF f hf, (hg f hf).1, (hg f hf).2.1⟩, ?_, ?_, hsum, ?_⟩
  · intro f hf x hx
    have hxP := (mem_filter.mp hx).1
    have hef : choose x = f := (mem_filter.mp hx).2
    exact ⟨hef ▸ (hchoose x hxP).2, (hg f hf).2.2.1 x hx⟩
  · intro x; constructor
    · intro hx; exact ⟨choose x, (hchoose x hx).1, mem_filter.mpr ⟨hx, rfl⟩⟩
    · rintro ⟨f,_,hx⟩; exact (mem_filter.mp hx).1
  · apply Nat.le_of_mul_le_mul_left (c := r) _ hr
    calc
      _ = ∑ f ∈ F, r * (f.totalDegree * (g f).totalDegree) := by rw [mul_sum]
      _ ≤ ∑ f ∈ F, (15*r^2 * f.totalDegree + 9*(bag f).card) :=
        sum_le_sum fun f hf => (hg f hf).2.2.2
      _ = 15*r^2 * (∑ f ∈ F, f.totalDegree) + 9*P.card := by
        rw [sum_add_distrib, ←mul_sum, ←mul_sum, hsum]
      _ ≤ 15*r^2 * (3*r) + 9*r^3 := by gcongr; exact hdegF.trans hd₀
      _ = _ := by ring

private theorem weight_biUnion_le {α ι : Type*} [DecidableEq ι]
    (A : Finset α) (S : α → Finset ι) (w : ι → ℕ) :
    ∑ i ∈ A.biUnion S, w i ≤ ∑ a ∈ A, ∑ i ∈ S a, w i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hu := sum_union_inter (s₁ := S a) (s₂ := s.biUnion S) (f := w)
    omega

/-- After decomposing each proper complete intersection by an affine Bézout
 theorem, its irreducible curves may be merged across all the cuts without
 increasing the total degree. Every point is assigned to just one curve.
 The argument needs only components covering the tested points. -/
theorem exists_curve_bags {ι : Type*} [Nonempty ι] [DecidableEq K] (deg : ι → ℕ)
    (liesOn : ι → (Fin 3 → K) → Prop) (P : Finset (Fin 3 → K))
    (r : ℕ) (hr : 0 < r) (hP : P.card ≤ r^3)
    (hbezout : ∀ f g : MvPolynomial (Fin 3) K, Irreducible f → g ≠ 0 → ¬ f ∣ g →
      ∃ S : Finset ι, (∑ i ∈ S, deg i) ≤ f.totalDegree * g.totalDegree ∧
        ∀ x ∈ P, eval x f = 0 → eval x g = 0 → ∃ i ∈ S, liesOn i x) :
    ∃ (S : Finset ι) (bag : ι → Finset (Fin 3 → K)),
      (∑ i ∈ S, deg i) ≤ 54*r^2 ∧ (∑ i ∈ S, (bag i).card) = P.card ∧
      P = S.biUnion bag ∧ ∀ i ∈ S, ∀ x ∈ bag i, liesOn i x := by
  classical
  obtain ⟨F,g,pop,hcut,hzero,hcover,_,hdeg⟩ := exists_proper_cuts P r hr hP
  let S : MvPolynomial (Fin 3) K → Finset ι := fun f => if hf : f ∈ F then
    Classical.choose (hbezout f (g f) (hcut f hf).1 (hcut f hf).2.1 (hcut f hf).2.2) else ∅
  have hs f (hf : f ∈ F) :
      (∑ i ∈ S f, deg i) ≤ f.totalDegree * (g f).totalDegree ∧
        ∀ x ∈ P, eval x f = 0 → eval x (g f) = 0 → ∃ i ∈ S f, liesOn i x := by
    simpa [S, hf] using Classical.choose_spec (hbezout f (g f) (hcut f hf).1
      (hcut f hf).2.1 (hcut f hf).2.2)
  let U := F.biUnion S
  have hw x (hx : x ∈ P) : ∃ i ∈ U, liesOn i x := by
    rcases (hcover x).mp hx with ⟨f,hf,hy⟩
    rcases (hs f hf).2 x hx (hzero f hf x hy).1 (hzero f hf x hy).2 with ⟨i,hi,hix⟩
    exact ⟨i, mem_biUnion.mpr ⟨f,hf,hi⟩, hix⟩
  let pick : (Fin 3 → K) → ι := fun x => if hx : x ∈ P then Classical.choose (hw x hx)
    else Classical.ofNonempty
  have hpick x (hx : x ∈ P) : pick x ∈ U ∧ liesOn (pick x) x := by
    simpa [pick,hx] using Classical.choose_spec (hw x hx)
  let bag := fun i => P.filter fun x => pick x = i
  refine ⟨U, bag, (weight_biUnion_le F S deg).trans ((sum_le_sum fun f hf =>
    (hs f hf).1).trans hdeg), ?_, ?_, ?_⟩
  · simpa [bag] using sum_fiberwise_of_maps_to (fun x hx => (hpick x hx).1) (fun _ => (1 : ℕ))
  · ext x; constructor
    · intro hx; exact mem_biUnion.mpr ⟨pick x,(hpick x hx).1, mem_filter.mpr ⟨hx,rfl⟩⟩
    · intro hx; rcases mem_biUnion.mp hx with ⟨_,_,hy⟩; exact (mem_filter.mp hy).1
  · intro i _ x hx
    exact (mem_filter.mp hx).2 ▸ (hpick x (mem_filter.mp hx).1).2

end Erdos1083.CurveCover3
