import Submission.RawRedrawDefs
import Mathlib
import Submission.CircleRadChart
import Submission.RedrawExceptional
import Submission.RowWallPeel
import Submission.TransverseCharts
noncomputable section
namespace Erdos104.CleanOrdinaryRedraw
open CircleRadChart TransverseCharts RedrawExceptional Finset MvPolynomial
attribute [local instance low] Classical.propDecidable
universe u
variable {E : Type u}
theorem d2_eq_dist_sq (z w : ℂ) : d2 z w = (dist z w)^2 := by
  rw [dist_eq_norm]; exact Complex.normSq_eq_norm_sq _
theorem d2_eq_one_iff_dist (z w : ℂ) : d2 z w = 1 ↔ dist z w = 1 := by
  rw [d2_eq_dist_sq]; constructor
  · intro h; rcases sq_eq_one_iff.mp h with h | h
    · exact h
    · linarith [dist_nonneg (x := z) (y := w)]
  · rintro h; rw [h, one_pow]
theorem pt_injective : Function.Injective pt := inc_injective.comp rp.injective
theorem quad_pt_sub (z w : ℂ) : quad (pt z - pt w) = (d2 z w : ℂ) := by
  change ((z.re : ℂ) - w.re)^2 + ((z.im : ℂ) - w.im)^2 = _
  simp [d2, Complex.normSq_apply, sq]
private theorem unit_pt {z w : ℂ} (h : d2 z w = 1) : quad (pt z - pt w) = 1 := by
  rw [quad_pt_sub, h, Complex.ofReal_one]
theorem d2_ne_zero {z w : ℂ} (h : z ≠ w) : d2 z w ≠ 0 :=
  fun h0 ↦ h (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0))
variable {S T : Finset E} {a b c q : E → ℂ} {q' : E → CP} {gB gC : ℂ → CP}
theorem GenuineOn.mono (G : GenuineOn S a b c q) (h : T ⊆ S) : GenuineOn T a b c q :=
  ⟨G.inj.mono h, fun e he ↦ G.distinct e (h he), fun e he ↦ G.bars e (h he)⟩
theorem pairCap_two {x y : E → ℂ} (hi : Set.InjOn q S) (hne : ∀ e ∈ S, x e ≠ y e)
    (hx : ∀ e ∈ S, d2 (q e) (x e) = 1) (hy : ∀ e ∈ S, d2 (q e) (y e) = 1) :
    RowWallPeel.PairCap S x y 2 := by
  intro i j
  let F := S.filter fun e ↦ x e = i ∧ y e = j
  change F.card ≤ 2
  rcases F.eq_empty_or_nonempty with h | ⟨k, hk⟩
  · simp [h]
  have mem {e : E} (he : e ∈ F) : e ∈ S ∧ x e = i ∧ y e = j := mem_filter.mp he
  obtain ⟨hkS, hki, hkj⟩ := mem hk
  have hji : pt j ≠ pt i := by
    rw [← hki, ← hkj]; exact pt_injective.ne (hne k hkS).symm
  apply common_unit_at_most_two F (fun e ↦ pt (q e)) hji
  · exact fun _ he _ he' hh ↦ hi (mem he).1 (mem he').1 (pt_injective hh)
  · exact fun e he ↦ (mem he).2.1 ▸ unit_pt (hx e (mem he).1)
  · exact fun e he ↦ (mem he).2.2 ▸ unit_pt (hy e (mem he).1)
theorem GenuineOn.ab (G : GenuineOn S a b c q) : RowWallPeel.PairCap S a b 2 :=
  pairCap_two G.inj (fun e he ↦ (G.distinct e he).1) (fun e he ↦ (G.bars e he).1)
    (fun e he ↦ (G.bars e he).2.1)
theorem GenuineOn.ac (G : GenuineOn S a b c q) : RowWallPeel.PairCap S a c 2 :=
  pairCap_two G.inj (fun e he ↦ (G.distinct e he).2.1) (fun e he ↦ (G.bars e he).1)
    (fun e he ↦ (G.bars e he).2.2)
theorem GenuineOn.bc (G : GenuineOn S a b c q) : RowWallPeel.PairCap S b c 2 :=
  pairCap_two G.inj (fun e he ↦ (G.distinct e he).2.2) (fun e he ↦ (G.bars e he).2.1)
    (fun e he ↦ (G.bars e he).2.2)
theorem GenuineOn.pair (G : GenuineOn S a b c q) (p : ℂ × ℂ) :
    (S.filter fun e ↦ (b e, c e) = p).card ≤ 2 := by
  rcases p with ⟨i, j⟩; simpa only [Prod.mk.injEq] using G.bc i j
theorem incidence_sq_le {X Y : Type*} (A : Finset X) (B : Finset Y) (r : X → Y → Prop)
    {n : ℕ} (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hcommon : ∀ x ∈ A, ∀ z ∈ A, x ≠ z → (B.filter fun y ↦ r x y ∧ r z y).card ≤ 2) :
    ((A ×ˢ B).filter fun p ↦ r p.1 p.2).card ^ 2 ≤ 3 * n^3 := by
  let I (x : X) (y : Y) : ℕ := if r x y then 1 else 0
  have hc (x : X) (hx : x ∈ A) (z : X) (hz : z ∈ A) :
      ∑ y ∈ B, I x y * I z y ≤ (if x = z then n else 0) + 2 := by
    have he : ∑ y ∈ B, I x y * I z y = (B.filter fun y ↦ r x y ∧ r z y).card := by
      rw [card_filter]; apply sum_congr rfl; intro y _
      by_cases h : r x y <;> simp [I, h]
    rw [he]; split_ifs with h
    · exact (card_filter_le ..).trans (by omega)
    · simpa only [zero_add] using hcommon x hx z hz h
  have energy : ∑ y ∈ B, (∑ x ∈ A, I x y)^2 ≤ A.card * (n + A.card * 2) := calc
    _ = ∑ y ∈ B, ∑ x ∈ A, ∑ z ∈ A, I x y * I z y := by
      simp only [sq, sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ A, I x y * I z y := sum_comm
    _ = ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ B, I x y * I z y := sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ x ∈ A, ∑ z ∈ A, ((if x = z then n else 0) + 2) :=
      sum_le_sum fun x hx ↦ sum_le_sum (hc x hx)
    _ = ∑ _x ∈ A, (n + A.card * 2) := by
      apply sum_congr rfl; intro x hx; simp [sum_add_distrib, hx]
    _ = _ := by simp
  have count : ((A ×ˢ B).filter fun p ↦ r p.1 p.2).card = ∑ y ∈ B, ∑ x ∈ A, I x y := by
    rw [card_filter]; exact sum_product_right' A B I
  rw [count]
  calc
    _ ≤ B.card * ∑ y ∈ B, (∑ x ∈ A, I x y)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ n * (A.card * (n + A.card * 2)) := Nat.mul_le_mul hB energy
    _ ≤ n * (n * (n + n * 2)) := by gcongr
    _ = _ := by ring
theorem common_radius_le_two (B : Finset ℂ) {x z : ℂ} (hxz : x ≠ z) {r : ℝ} (hr : r ≠ 0) :
    (B.filter fun y ↦ d2 y x = r^2 ∧ d2 y z = r^2).card ≤ 2 := by
  let v (w : ℂ) := pt (w / (r : ℂ))
  have hi : Function.Injective v := fun _ _ h ↦
    (div_left_inj' (Complex.ofReal_ne_zero.mpr hr)).mp (pt_injective h)
  have bar (y w : ℂ) (h : d2 y w = r^2) : quad (v y - v w) = 1 := by
    apply unit_pt
    change Complex.normSq (y / (r : ℂ) - w / (r : ℂ)) = 1
    rw [← sub_div, Complex.normSq_div, Complex.normSq_ofReal, ← sq, ← d2, h,
      div_self (pow_ne_zero 2 hr)]
  apply common_unit_at_most_two _ v (hi.ne hxz.symm) hi.injOn
  · exact fun y hy ↦ bar y x (mem_filter.mp hy).2.1
  · exact fun y hy ↦ bar y z (mem_filter.mp hy).2.2
theorem fixedDistance_pairs_sq (A B : Finset ℂ) {n : ℕ} (hA : A.card ≤ n) (hB : B.card ≤ n)
    {r : ℝ} (hr : r ≠ 0) : ((A ×ˢ B).filter fun p ↦ d2 p.2 p.1 = r^2).card ^ 2 ≤ 3 * n^3 :=
  incidence_sq_le A B (fun x y ↦ d2 y x = r^2) hA hB fun _ _ _ _ h ↦ common_radius_le_two B h hr
theorem diameter_marks_sq {x y : E → ℂ} {n : ℕ} (hx : (S.image x).card ≤ n)
    (hy : (S.image y).card ≤ n) (pair : RowWallPeel.PairCap S x y 2) :
    (S.filter fun e ↦ d2 (y e) (x e) = 4).card ^ 2 ≤ 12 * n^3 := by
  let P := ((S.image x) ×ˢ (S.image y)).filter fun p ↦ d2 p.2 p.1 = 4
  let D := S.filter fun e ↦ d2 (y e) (x e) = 4
  have hP : P.card ^ 2 ≤ 3 * n^3 := by
    simpa only [P, show (2 : ℝ)^2 = 4 by norm_num] using
      fixedDistance_pairs_sq _ _ hx hy (by norm_num : (2 : ℝ) ≠ 0)
  have hm : D.card ≤ 2 * P.card := by
    apply card_le_mul_card_image_of_maps_to (f := fun e ↦ (x e, y e))
    · intro e he; obtain ⟨heS, h4⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem x heS, mem_image_of_mem y heS⟩, h4⟩
    · rintro ⟨i, j⟩ _; refine (card_le_card ?_).trans (pair i j)
      intro e he; obtain ⟨heD, hxy⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp heD).1, Prod.mk.inj hxy⟩
  calc D.card ^ 2 ≤ (2 * P.card)^2 := Nat.pow_le_pow_left hm _
       _ = 4 * P.card^2 := by ring
       _ ≤ 4 * (3 * n^3) := Nat.mul_le_mul_left _ hP
       _ = _ := by ring
theorem stationary_le (G : GenuineOn S a b c q) (R : RedrawOn S a b c q' gB gC) :
    (S.filter fun e ↦ q' e = pt (q e)).card ≤ 2 * (S.image b).card := by
  let T := S.filter fun e ↦ q' e = pt (q e)
  apply card_le_mul_card_image_of_maps_to (f := b)
  · exact fun e he ↦ mem_image_of_mem b (mem_filter.mp he).1
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have mem {e : E} (he : e ∈ T.filter (fun e ↦ b e = b i)) :
        (e ∈ S ∧ q' e = pt (q e)) ∧ b e = b i := by
      simpa only [T, mem_filter] using he
    apply eq_center_at_most_two _ (fun e ↦ rp (q e)) (R.movedB i hi)
    · exact fun _ he _ he' hh ↦ G.inj (mem he).1.1 (mem he').1.1 (rp.injective hh)
    · intro e he; exact (mem he).2 ▸ unit_pt (G.bars e (mem he).1.1).2.1
    · intro e he
      simpa only [(mem he).2, (mem he).1.2] using (R.bars e (mem he).1.1).2.1
def SupportSix (S : Finset E) (a : E → ℂ) (t n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 6 →
    t * (S.filter fun e ↦ eval ![(a e).re, (a e).im] f = 0).card ≤ n^2
theorem supportSix_iff_on_sublists {t n : ℕ} : SupportSix S a t n ↔
    ∀ T ⊆ S, ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 6 →
      (∀ e ∈ T, eval ![(a e).re, (a e).im] f = 0) → t*T.card ≤ n^2 := by
  constructor
  · intro h T hT f hf hd hz
    exact (Nat.mul_le_mul_left t (card_le_card (t := S.filter _) (fun e he ↦
      mem_filter.mpr ⟨hT he, hz e he⟩))).trans (h f hf hd)
  · exact fun h f hf hd ↦ h _ (filter_subset _ _) f hf hd (fun _ he ↦ (mem_filter.mp he).2)
theorem antipodal_raw (G : GenuineOn S a b c q) (R : RedrawOn S a b c q' gB gC) {n W h : ℕ}
    (ha : (S.image a).card ≤ n) (hb : (S.image b).card ≤ n)
    (hs : ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 6 →
      (S.filter fun e ↦ eval ![(a e).re, (a e).im] f = 0).card ≤ W) (hh : 0 < h) :
    (S.filter fun e ↦ q' e = pt (a e) + (pt (a e) - pt (q e))).card ≤ n / h * W + 2*n*h := by
  let f (y : ℂ) := antipodalPoly (rp y) (gB y)
  let row (y : ℂ) : Set ℂ := {z | eval ![z.re, z.im] (f y) = 0}
  have supp : RowWallPeel.UniformSupport S a (Set.range row) W := by
    rintro _ ⟨y, rfl⟩
    exact hs (f y) (antipodalPoly_ne_zero (rp y) (gB y)) (antipodalPoly_totalDegree_le (rp y) (gB y))
  refine (card_le_card (t := RowWallPeel.rowHits S a b row) ?_).trans
    (RowWallPeel.card_rowHits_le ha hb G.ab supp (fun y _ ↦ ⟨y, rfl⟩) hh)
  intro e he; obtain ⟨heS, hant⟩ := mem_filter.mp he
  refine RowWallPeel.mem_rowHits.mpr ⟨heS, ?_⟩
  exact antipodal_eval_zero (a := rp (a e)) (q := rp (q e)) (b := rp (b e)) (b' := gB (b e))
    (unit_pt (G.bars e heS).1) (unit_pt (G.bars e heS).2.1) (R.bars e heS).2.1 hant
def peelDivisor (k : ℕ) : ℕ := 8*k + 1
def wallDen (k : ℕ) : ℕ := 2*k*peelDivisor k + 1
theorem antipodal_reciprocal (G : GenuineOn S a b c q) (R : RedrawOn S a b c q' gB gC) {k n : ℕ}
    (hn : peelDivisor k ≤ n) (ha : (S.image a).card ≤ n) (hb : (S.image b).card ≤ n)
    (hs : SupportSix S a (wallDen k) n) :
    k * (S.filter fun e ↦ q' e = pt (a e) + (pt (a e) - pt (q e))).card ≤ n^2 := by
  let p := peelDivisor k
  let h := n / p + 1
  let W := n^2 / wallDen k
  have hp : 0 < p := Nat.succ_pos _
  have hh : 0 < h := Nat.succ_pos _
  have supp (f : MvPolynomial (Fin 2) ℝ) (hf : f ≠ 0) (hd : f.totalDegree ≤ 6) :
      (S.filter fun e ↦ eval ![(a e).re, (a e).im] f = 0).card ≤ W := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2
    rw [Nat.mul_comm]; exact hs f hf hd
  have fixed : (2*k*p)*W ≤ n^2 := (Nat.mul_le_mul_right W (Nat.le_succ _)).trans (Nat.mul_div_le ..)
  have hcount : n / h ≤ p := by
    apply Nat.div_le_of_le_mul; rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ n hp).le
  have hsize : p*h ≤ n+n := by
    rw [show p*h = p*(n/p)+p from Nat.mul_succ ..]; exact Nat.add_le_add (Nat.mul_div_le ..) hn
  have light : 4*k*h ≤ n := by
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    calc 2*(4*k*h) = (8*k)*h := by ring
         _ ≤ p*h := Nat.mul_le_mul_right _ (Nat.le_succ _)
         _ ≤ 2*n := by simpa only [two_mul] using hsize
  have raw := antipodal_raw G R ha hb supp hh
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    _ ≤ 2*(k*(n/h*W + 2*n*h)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k raw)
    _ = (2*k*(n/h))*W + (4*k*h)*n := by ring
    _ ≤ (2*k*p)*W + n*n := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcount)) (Nat.mul_le_mul_right _ light)
    _ ≤ n^2+n^2 := Nat.add_le_add fixed (sq n).symm.le
    _ = 2*n^2 := (two_mul _).symm
abbrev GoodAt (a b c q : ℂ) (q' b' c' : CP) : Prop :=
  Regular (rp a) (pt q) (pt b) (pt c) ∧ Regular (rp a) q' b' c' ∧
    q' ≠ pt q ∧ q' ≠ pt a + (pt a - pt q)
theorem good_of_avoiding (G : GenuineOn S a b c q) (R : RedrawOn S a b c q' gB gC)
    {e : E} (he : e ∈ S) (hm : q' e ≠ pt (q e)) (ht : q' e ≠ pt (a e) + (pt (a e) - pt (q e)))
    (hab : d2 (b e) (a e) ≠ 4) (hac : d2 (c e) (a e) ≠ 4) (hbc : d2 (c e) (b e) ≠ 4) :
    GoodAt (a e) (b e) (c e) (q e) (q' e) (gB (b e)) (gC (c e)) := by
  obtain ⟨uA, uB, uC⟩ := G.bars e he
  obtain ⟨vA, vB, vC⟩ := R.bars e he
  obtain ⟨dab, dac, dbc⟩ := G.distinct e he
  obtain ⟨gAB, gAC, gBC⟩ := R.guards e he
  have nz {z w : ℂ} (h : z ≠ w) : quad (pt z - pt w) ≠ 0 := by
    rw [quad_pt_sub]; exact Complex.ofReal_ne_zero.mpr (d2_ne_zero h)
  have n4 {z w : ℂ} (h : d2 z w ≠ 4) : quad (pt z - pt w) ≠ 4 := by
    rw [quad_pt_sub]; exact_mod_cast h
  exact ⟨⟨unit_pt uA, unit_pt uB, unit_pt uC, nz dab.symm, nz dac.symm, nz dbc.symm,
      n4 hab, n4 hac, n4 hbc⟩,
    ⟨vA, vB, vC, fun h ↦ d2_ne_zero dab.symm (gAB.1 h), fun h ↦ d2_ne_zero dac.symm (gAC.1 h),
      fun h ↦ d2_ne_zero dbc.symm (gBC.1 h), fun h ↦ hab (gAB.2 h), fun h ↦ hac (gAC.2 h),
      fun h ↦ hbc (gBC.2 h)⟩, hm, ht⟩
def supportHat (D : ℕ) : ℕ := wallDen (5*D)
def sizeHat (D : ℕ) : ℕ := max (peelDivisor (5*D)) (12*(5*D)^2 + 2*(5*D))
private theorem scaled_diameter {k n m : ℕ} (hd : m^2 ≤ 12*n^3) (hn : 12*k^2 ≤ n) : k*m ≤ n^2 := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc (k*m)^2 = k^2*m^2 := mul_pow ..
       _ ≤ k^2*(12*n^3) := Nat.mul_le_mul_left _ hd
       _ = (12*k^2)*n^3 := by ring
       _ ≤ n*n^3 := Nat.mul_le_mul_right _ hn
       _ = (n^2)^2 := by ring
theorem clean_loss [DecidableEq E] {D n : ℕ} (hn : sizeHat D ≤ n)
    (ha : (S.image a).card ≤ n) (hb : (S.image b).card ≤ n) (hc : (S.image c).card ≤ n)
    (G : GenuineOn S a b c q) (R : RedrawOn S a b c q' gB gC) (hs : SupportSix S a (supportHat D) n) :
    ∃ H ⊆ S, D*(S \ H).card ≤ n^2 ∧
      ∀ e ∈ H, GoodAt (a e) (b e) (c e) (q e) (q' e) (gB (b e)) (gC (c e)) := by
  let k := 5*D
  have hp : peelDivisor k ≤ n := (le_max_left ..).trans hn
  have hsize : 12*k^2 + 2*k ≤ n := (le_max_right ..).trans hn
  let Q := S.filter fun e ↦ q' e = pt (q e)
  let A := S.filter fun e ↦ q' e = pt (a e) + (pt (a e) - pt (q e))
  let B := S.filter fun e ↦ d2 (b e) (a e) = 4
  let C := S.filter fun e ↦ d2 (c e) (a e) = 4
  let F := S.filter fun e ↦ d2 (c e) (b e) = 4
  let U := Q ∪ (A ∪ (B ∪ (C ∪ F)))
  have hQ : k*Q.card ≤ n^2 := calc
    _ ≤ k*(2*n) := Nat.mul_le_mul_left _ ((stationary_le G R).trans (Nat.mul_le_mul_left _ hb))
    _ = (2*k)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    _ = n^2 := (sq n).symm
  have hA : k*A.card ≤ n^2 := antipodal_reciprocal G R hp ha hb hs
  have hd : 12*k^2 ≤ n := by omega
  have hB : k*B.card ≤ n^2 := scaled_diameter (diameter_marks_sq ha hb G.ab) hd
  have hC : k*C.card ≤ n^2 := scaled_diameter (diameter_marks_sq ha hc G.ac) hd
  have hF : k*F.card ≤ n^2 := scaled_diameter (diameter_marks_sq hb hc G.bc) hd
  have hU : U.card ≤ Q.card + (A.card + (B.card + (C.card + F.card))) := by
    have h₁ := card_union_le Q (A ∪ (B ∪ (C ∪ F)))
    have h₂ := card_union_le A (B ∪ (C ∪ F))
    have h₃ := card_union_le B (C ∪ F)
    have h₄ := card_union_le C F
    dsimp only [U]; omega
  have hU' := Nat.mul_le_mul_left k hU
  simp only [Nat.mul_add] at hU'
  have hbad : D*U.card ≤ n^2 := by
    have h : k*U.card ≤ 5*n^2 := by omega
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_assoc 5 D U.card) ▸ h) (by decide)
  refine ⟨S \ U, sdiff_subset, ?_, ?_⟩
  · refine (Nat.mul_le_mul_left D (card_le_card (t := U) ?_)).trans hbad
    intro e he; obtain ⟨heS, heH⟩ := mem_sdiff.mp he
    by_contra h; exact heH (mem_sdiff.mpr ⟨heS, h⟩)
  · intro e he; obtain ⟨heS, heU⟩ := mem_sdiff.mp he
    simp only [U, Q, A, B, C, F, mem_union, mem_filter, heS, true_and, not_or] at heU
    exact good_of_avoiding G R heS heU.1 heU.2.1 heU.2.2.1 heU.2.2.2.1 heU.2.2.2.2
theorem dense_of_loss [DecidableEq E] {n J : ℕ} (h : T ⊆ S) (den : n^2 ≤ J*S.card)
    (cost : (2*J)*(S \ T).card ≤ n^2) : n^2 ≤ (2*J)*T.card := by
  have add : J*(S \ T).card + J*T.card = J*S.card := by rw [← Nat.mul_add, card_sdiff_add_card_eq_card h]
  rw [Nat.mul_assoc] at cost ⊢
  omega
theorem clean_dense {J n : ℕ} (hn : sizeHat (2*J) ≤ n) (den : n^2 ≤ J*S.card)
    (ha : (S.image a).card ≤ n) (hb : (S.image b).card ≤ n) (hc : (S.image c).card ≤ n)
    (G : GenuineOn S a b c q) (R : RedrawOn S a b c q' gB gC) (hs : SupportSix S a (supportHat (2*J)) n) :
    ∃ H ⊆ S, n^2 ≤ (2*J)*H.card ∧
      ∀ e ∈ H, GoodAt (a e) (b e) (c e) (q e) (q' e) (gB (b e)) (gC (c e)) := by
  obtain ⟨H, hH, cost, good⟩ := clean_loss hn ha hb hc G R hs
  exact ⟨H, hH, dense_of_loss hH den cost, good⟩
def FixedSixLaw : Prop := ∀ t : ℕ, ∃ m : ℕ, ∀ {E : Type u} (S : Finset E) (a b c q : E → ℂ) (n : ℕ),
  m ≤ n → (S.image a).card ≤ n → (S.image b).card ≤ n → (S.image c).card ≤ n →
    GenuineOn S a b c q → SupportSix S a t n
theorem fixedSixLaw_of_supported
    (wall : ∀ t : ℕ, ∃ m : ℕ, ∀ {E : Type u} (S : Finset E) (a b c q : E → ℂ) (n : ℕ),
      m ≤ n → (S.image a).card ≤ n → (S.image b).card ≤ n → (S.image c).card ≤ n →
      GenuineOn S a b c q → ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 6 →
      (∀ e ∈ S, eval ![(a e).re, (a e).im] f = 0) → t*S.card ≤ n^2) : FixedSixLaw.{u} := by
  intro t; obtain ⟨m, hm⟩ := wall t; refine ⟨m, ?_⟩
  intro E S a b c q n hn ha hb hc G
  apply supportSix_iff_on_sublists.mpr
  intro T hT
  have sub (z : E → ℂ) : (T.image z).card ≤ (S.image z).card := card_le_card (image_subset_image hT)
  exact hm T a b c q n hn ((sub a).trans ha) ((sub b).trans hb) ((sub c).trans hc) (G.mono hT)
end Erdos104.CleanOrdinaryRedraw
