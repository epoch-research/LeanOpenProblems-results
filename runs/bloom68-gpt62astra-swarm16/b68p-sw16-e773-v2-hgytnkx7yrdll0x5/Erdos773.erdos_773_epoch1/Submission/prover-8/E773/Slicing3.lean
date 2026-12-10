import Submission.E773.Base

/-! # Finite directional slicing of the E773 root chart

A finite triangle inequality on colored affine lines, followed by conversion
of a nonempty order-connected integer fiber to a half-open interval. No root
at zero is inserted: for the E773 specialization the color is the tuple of
four strict signs. The sums in this module are unnormalized.
-/

namespace E773.Slicing3

open Finset
noncomputable section

/-- Horizontal, vertical, and slope-one directions. -/
inductive Dir | hor | ver | diag deriving DecidableEq, Repr

namespace Dir

/-- `t` is the transverse label; `i` is the integer being summed. -/
def pt : Dir → ℤ → ℤ → ℤ × ℤ
  | .hor, t, i => (i,t)
  | .ver, t, i => (t,i)
  | .diag, t, i => (i,i+t)

def row : Dir → ℤ × ℤ → ℤ
  | .hor, p => p.2 | .ver, p => p.1 | .diag, p => p.2-p.1

def par : Dir → ℤ × ℤ → ℤ
  | .hor, p => p.1 | .ver, p => p.2 | .diag, p => p.1

@[simp] lemma row_pt (d : Dir) (t i : ℤ) : d.row (d.pt t i) = t := by
  cases d <;> simp [row, pt]

@[simp] lemma par_pt (d : Dir) (t i : ℤ) : d.par (d.pt t i) = i := by
  cases d <;> rfl

@[simp] lemma pt_row_par (d : Dir) (p : ℤ × ℤ) : d.pt (d.row p) (d.par p) = p := by
  cases d <;> simp [row, par, pt]

lemma par_mem {k : ℕ} (d : Dir) {p : ℤ × ℤ} (h : p ∈ intBox k ×ˢ intBox k) :
    d.par p ∈ intBox k := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  cases d <;> assumption

lemma row_mem {k : ℕ} (d : Dir) {p : ℤ × ℤ} (h : p ∈ intBox k ×ˢ intBox k) :
    d.row p ∈ intBox (2*k) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  simp only [intBox, mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂ ⊢
  cases d <;> simp only [row] <;> omega

private lemma pt_mono (d : Dir) (t : ℤ) {a b : ℤ} (h : a ≤ b) : d.pt t a ≤ d.pt t b := by
  cases d <;> constructor <;> simp [pt, h]

/-- The parameter square itself never disconnects a line fiber. -/
lemma square_between {k : ℕ} (d : Dir) {t a i b : ℤ} (hai : a ≤ i) (hib : i ≤ b)
    (ha : d.pt t a ∈ intBox k ×ˢ intBox k) (hb : d.pt t b ∈ intBox k ×ˢ intBox k) :
    d.pt t i ∈ intBox k ×ˢ intBox k := by
  have h := d.pt_mono t hai
  have h' := d.pt_mono t hib
  simp only [mem_product, intBox, mem_Icc] at ha hb ⊢
  exact ⟨⟨ha.1.1.trans h.1, h'.1.trans hb.1.2⟩, ⟨ha.2.1.trans h.2, h'.2.trans hb.2.2⟩⟩

end Dir

lemma card_intBox (k : ℕ) : (intBox k).card = 2*k+1 := by
  simp only [intBox, Int.card_Icc]; omega

/-- Convexity is required only within each color of a line. With a single
color this is just interval convexity of every fiber. -/
def ConvexFibers {κ : Type*} (d : Dir) (D : Finset (ℤ × ℤ)) (color : ℤ × ℤ → κ) : Prop :=
  ∀ {t a i b : ℤ} {c : κ}, a ≤ i → i ≤ b →
    d.pt t a ∈ D → color (d.pt t a) = c → d.pt t b ∈ D → color (d.pt t b) = c →
    d.pt t i ∈ D ∧ color (d.pt t i) = c

/-- Exact set of integer parameters of one colored line of `D`. -/
def fiber {κ : Type*} [DecidableEq κ] (d : Dir) (D : Finset (ℤ × ℤ))
    (color : ℤ × ℤ → κ) (t : ℤ) (c : κ) : Finset ℤ :=
  (D.filter fun p => (d.row p, color p) = (t,c)).image d.par

@[simp] lemma mem_fiber {κ : Type*} [DecidableEq κ] {d : Dir} {D : Finset (ℤ × ℤ)}
    {color : ℤ × ℤ → κ} {t i : ℤ} {c : κ} :
    i ∈ fiber d D color t c ↔ d.pt t i ∈ D ∧ color (d.pt t i) = c := by
  constructor
  · intro hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨ht,hc⟩ := Prod.mk.inj he
    rw [← ht, Dir.pt_row_par]
    exact ⟨hp,hc⟩
  · rintro ⟨hp,hc⟩
    exact mem_image.mpr ⟨d.pt t i, mem_filter.mpr ⟨hp, by simp [hc]⟩, Dir.par_pt ..⟩

private lemma sum_one_fiber {κ : Type*} [DecidableEq κ] (d : Dir) (D : Finset (ℤ × ℤ))
    (color : ℤ × ℤ → κ) (F : ℤ × ℤ → ℂ) (t : ℤ) (c : κ) :
    ∑ i ∈ fiber d D color t c, F (d.pt t i) =
      ∑ p ∈ D with (d.row p, color p) = (t,c), F p := by
  unfold fiber
  rw [sum_image]
  · apply sum_congr rfl
    intro p hp
    rw [← (Prod.mk.inj (mem_filter.mp hp).2).1, Dir.pt_row_par]
  · intro x hx y hy hxy
    have he := (Prod.mk.inj (mem_filter.mp hx).2).1.trans (Prod.mk.inj (mem_filter.mp hy).2).1.symm
    calc x = d.pt (d.row x) (d.par x) := (d.pt_row_par x).symm
         _ = d.pt (d.row y) (d.par y) := by rw [he, hxy]
         _ = y := d.pt_row_par y

/-- Regroup the original sum, counting each point exactly once, with at most
`(4*k+1)*card κ` summands in the outer sum. -/
theorem sum_fibers {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ} (d : Dir)
    (D : Finset (ℤ × ℤ)) (color : ℤ × ℤ → κ) (F : ℤ × ℤ → ℂ)
    (hD : D ⊆ intBox k ×ˢ intBox k) :
    ∑ s ∈ intBox (2*k) ×ˢ (univ : Finset κ),
      ∑ i ∈ fiber d D color s.1 s.2, F (d.pt s.1 i) = ∑ p ∈ D, F p := by
  simp_rw [sum_one_fiber]
  exact sum_fiberwise_of_maps_to (g := fun p => (d.row p,color p))
    (fun p hp => mem_product.mpr ⟨d.row_mem (hD hp),mem_univ _⟩) F

/-- Min/max identify a nonempty finite convex set of integers as an `Ico`
with a strictly positive *natural* length (the interval format for Weyl). -/
theorem exists_Ico {s : Finset ℤ} (hs : s.Nonempty)
    (hc : ∀ {a i b : ℤ}, a ∈ s → b ∈ s → a ≤ i → i ≤ b → i ∈ s) :
    ∃ (a : ℤ) (L : ℕ), 0 < L ∧ Ico a (a+(L:ℤ)) = s := by
  let a := s.min' hs
  let b := s.max' hs
  have ha : a ∈ s := min'_mem s hs
  have hb : b ∈ s := max'_mem s hs
  have hab : a ≤ b := min'_le s b hb
  let L := (b+1-a).toNat
  have hL : a+(L:ℤ) = b+1 := by dsimp only [L]; omega
  refine ⟨a,L,by omega,?_⟩
  ext i
  rw [hL, mem_Ico]
  constructor
  · rintro ⟨hai,hib⟩
    exact hc ha hb hai (by omega)
  · intro hi
    exact ⟨min'_le s i hi, (le_max' s i hi).trans_lt (Int.lt_succ _)⟩

/-- General slicing lemma: any finite colored domain in a square whose
same-color line fibers are convex. No affine or phase structure is assumed
of the complex summand. The output is a nonempty interval on an actual line,
with its color and membership in the original domain. -/
theorem interval_slice {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ] {k : ℕ}
    (d : Dir) (D : Finset (ℤ × ℤ)) (color : ℤ × ℤ → κ) (F : ℤ × ℤ → ℂ)
    (hD : D ⊆ intBox k ×ˢ intBox k) (hc : ConvexFibers d D color)
    {r : ℝ} (hr : 0 < r)
    (hbig : ((4*k+1:ℕ):ℝ)*(Fintype.card κ:ℝ)*r ≤ ‖∑ p ∈ D, F p‖) :
    ∃ t ∈ intBox (2*k), ∃ (c : κ) (a : ℤ) (L : ℕ),
      0 < L ∧ L ≤ 2*k+1 ∧ Ico a (a+(L:ℤ)) ⊆ intBox k ∧
      (∀ i ∈ Ico a (a+(L:ℤ)), d.pt t i ∈ D ∧ color (d.pt t i) = c) ∧
      r ≤ ‖∑ i ∈ Ico a (a+(L:ℤ)), F (d.pt t i)‖ := by
  classical
  let K := intBox (2*k) ×ˢ (univ : Finset κ)
  let S (s : ℤ × κ) := ∑ i ∈ fiber d D color s.1 s.2, F (d.pt s.1 i)
  have hK : K.Nonempty := by
    exact ⟨(0,Classical.arbitrary κ),mem_product.mpr
      ⟨mem_Icc.mpr ⟨by simp,by positivity⟩,mem_univ _⟩⟩
  have hsum : ∑ _s ∈ K, r ≤ ∑ s ∈ K, ‖S s‖ := calc
    _ = ((4*k+1:ℕ):ℝ)*(Fintype.card κ:ℝ)*r := by
      simp only [sum_const, K, card_product, card_intBox, card_univ, nsmul_eq_mul, Nat.cast_mul]
      congr 3; omega
    _ ≤ ‖∑ p ∈ D, F p‖ := hbig
    _ = ‖∑ s ∈ K, S s‖ := congrArg norm (sum_fibers d D color F hD).symm
    _ ≤ _ := norm_sum_le ..
  obtain ⟨s,hs,hpeak⟩ := exists_le_of_sum_le hK hsum
  obtain ⟨t,c⟩ := s
  let s := fiber d D color t c
  have hne : s.Nonempty := by
    by_contra he
    have hz := not_nonempty_iff_eq_empty.mp he
    change r ≤ ‖∑ i ∈ s, F (d.pt t i)‖ at hpeak
    simp [hz] at hpeak
    exact (not_le.mpr hr) hpeak
  obtain ⟨a,L,hL,hI⟩ := exists_Ico hne (fun hx hy hxi hiy => by
    obtain ⟨hx,hxc⟩ := mem_fiber.mp hx
    obtain ⟨hy,hyc⟩ := mem_fiber.mp hy
    exact mem_fiber.mpr (hc hxi hiy hx hxc hy hyc))
  have hIn (i : ℤ) (hi : i ∈ Ico a (a+(L:ℤ))) := mem_fiber.mp (hI ▸ hi : i ∈ s)
  have hsub : Ico a (a+(L:ℤ)) ⊆ intBox k := by
    intro i hi
    simpa only [Dir.par_pt] using d.par_mem (hD (hIn i hi).1)
  have hlen := card_le_card hsub
  rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, card_intBox] at hlen
  exact ⟨t,(mem_product.mp hs).1,c,a,L,hL,hlen,hsub,hIn,by simpa only [hI] using hpeak⟩

/-- An integral linear form, recorded by its two coefficients. -/
def lin (v p : ℤ × ℤ) : ℤ := v.1*p.1+v.2*p.2

private lemma lin_pt (v : ℤ × ℤ) (d : Dir) (t i : ℤ) :
    lin v (d.pt t i) = lin v (d.pt 0 1)*i + lin v (d.pt t 0) := by
  cases d <;> simp [lin, Dir.pt] <;> ring

/-- Convexity of the inverse image of any closed integer strip on a line;
negative, positive, and zero slopes are all allowed. -/
theorem band_between (v : ℤ × ℤ) (d : Dir) {t a i b lo hi : ℤ} (hai : a ≤ i) (hib : i ≤ b)
    (ha : lin v (d.pt t a) ∈ Icc lo hi) (hb : lin v (d.pt t b) ∈ Icc lo hi) :
    lin v (d.pt t i) ∈ Icc lo hi := by
  rw [lin_pt, mem_Icc] at ha hb ⊢
  rcases le_total 0 (lin v (d.pt 0 1)) with h | h
  · exact ⟨ha.1.trans (by gcongr), (show _ ≤ _ from add_le_add_left
      (mul_le_mul_of_nonneg_left hib h) _).trans hb.2⟩
  · exact ⟨hb.1.trans (add_le_add_left (mul_le_mul_of_nonpos_left hib h) _),
      (add_le_add_left (mul_le_mul_of_nonpos_left hai h) _).trans ha.2⟩

private lemma signed_iff (N : ℕ) (c : Bool) (z : ℤ) :
    z ∈ Icc (if c then 1 else -(N:ℤ)) (if c then (N:ℤ) else -1) ↔
      z ∈ (intBox N).erase 0 ∧ decide (0 < z) = c := by
  cases c <;> simp [intBox] <;> omega

/-- On one strict sign the preimage of a *punctured* box is convex, including
when the form is constant on the line. -/
theorem punctured_between (v : ℤ × ℤ) (d : Dir) {N : ℕ} {c : Bool} {t a i b : ℤ}
    (hai : a ≤ i) (hib : i ≤ b)
    (ha : lin v (d.pt t a) ∈ (intBox N).erase 0 ∧ decide (0 < lin v (d.pt t a)) = c)
    (hb : lin v (d.pt t b) ∈ (intBox N).erase 0 ∧ decide (0 < lin v (d.pt t b)) = c) :
    lin v (d.pt t i) ∈ (intBox N).erase 0 ∧ decide (0 < lin v (d.pt t i)) = c :=
  (signed_iff ..).mp (band_between v d hai hib ((signed_iff ..).mpr ha) ((signed_iff ..).mpr hb))

/-- The four tests use the actual `Base.rootBox` (it excludes zero). -/
def InRoots (Y m n : ℕ) (u v : ℤ) : Prop :=
  L1 m n u v ∈ rootBox Y ∧ L2 m n u v ∈ rootBox Y ∧
  L3 m n u v ∈ rootBox Y ∧ L4 m n u v ∈ rootBox Y

instance (Y m n : ℕ) (u v : ℤ) : Decidable (InRoots Y m n u v) := by
  unfold InRoots; infer_instance

def rootDomain (Y m n : ℕ) : Finset (ℤ × ℤ) :=
  (paramBox Y ×ˢ paramBox Y).filter fun p => InRoots Y m n p.1 p.2

@[simp] theorem mem_rootDomain {Y m n : ℕ} {p : ℤ × ℤ} :
    p ∈ rootDomain Y m n ↔ p.1 ∈ paramBox Y ∧ p.2 ∈ paramBox Y ∧ InRoots Y m n p.1 p.2 := by
  simp [rootDomain, and_assoc]

def rootCoeff (m n : ℕ) : Fin 4 → ℤ × ℤ :=
  ![((m:ℤ),(n:ℤ)), ((m:ℤ),-(n:ℤ)), ((n:ℤ),(m:ℤ)), ((n:ℤ),-(m:ℤ))]

theorem inRoots_iff {Y m n : ℕ} {p : ℤ × ℤ} :
    InRoots Y m n p.1 p.2 ↔ ∀ j, lin (rootCoeff m n j) p ∈ rootBox Y := by
  simp [InRoots, rootCoeff, Fin.forall_fin_succ, lin, L1, L2, L3, L4, sub_eq_add_neg]

def rootColor (m n : ℕ) (p : ℤ × ℤ) (j : Fin 4) : Bool :=
  decide (0 < lin (rootCoeff m n j) p)

/-- Every same-sign line fiber of the *actual* four-root chart is convex. -/
theorem rootBox_convex (Y m n : ℕ) (d : Dir) :
    ConvexFibers d (rootDomain Y m n) (rootColor m n) := by
  intro t a i b c hai hib ha hca hb hcb
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hsign (j : Fin 4) := punctured_between (rootCoeff m n j) d (c := c j) (N := rootN Y)
    hai hib ⟨inRoots_iff.mp ha' j, congrFun hca j⟩ ⟨inRoots_iff.mp hb' j, congrFun hcb j⟩
  exact ⟨mem_filter.mpr ⟨d.square_between hai hib ha hb,
    inRoots_iff.mpr (fun j => (hsign j).1)⟩, funext (fun j => (hsign j).2)⟩

/-- The real quadratic polynomial in the original coordinates. -/
def quad (A B C P R : ℝ) (u v : ℤ) : ℝ :=
  A*(u:ℝ)^2+B*(v:ℝ)^2+C*(u:ℝ)*(v:ℝ)+P*(u:ℝ)+R*(v:ℝ)

namespace Dir

/-- Leading coefficient after restriction to the chosen direction. -/
def lead (d : Dir) (A B C : ℝ) : ℝ := match d with
  | .hor => A | .ver => B | .diag => A+B+C

/-- The actual linear coefficient, including the transverse contribution. -/
def tilt (d : Dir) (B C P R : ℝ) (t : ℤ) : ℝ := match d with
  | .hor => P+C*(t:ℝ) | .ver => R+C*(t:ℝ) | .diag => P+R+(2*B+C)*(t:ℝ)

private def bias (d : Dir) (A B P R : ℝ) (t : ℤ) : ℝ := match d with
  | .ver => A*(t:ℝ)^2+P*(t:ℝ) | _ => B*(t:ℝ)^2+R*(t:ℝ)

private lemma quad_pt (d : Dir) (t i : ℤ) (A B C P R : ℝ) :
    quad A B C P R (d.pt t i).1 (d.pt t i).2 = d.bias A B P R t +
      (d.lead A B C*(i:ℝ)^2 + d.tilt B C P R t*(i:ℝ)) := by
  cases d <;> simp only [quad, pt, lead, tilt, bias, Int.cast_add] <;> ring

end Dir

private lemma e_sum (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e; rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Restricting the two-variable phase to a line introduces only a
constant unit factor, which disappears from the norm. -/
theorem norm_sum_line (d : Dir) (s : Finset ℤ) (t : ℤ) (A B C P R : ℝ) :
    ‖∑ i ∈ s, e (quad A B C P R (d.pt t i).1 (d.pt t i).2)‖ =
      ‖∑ i ∈ s, chirp (d.lead A B C) (d.tilt B C P R t) i‖ := by
  simp_rw [Dir.quad_pt, e_sum (d.bias A B P R t)]
  rw [← mul_sum, norm_mul, show ‖e (d.bias A B P R t)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  rfl

/-- The original doubly-indexed, unnormalized root-masked quadratic sum. -/
def rootSum (Y m n : ℕ) (A B C P R : ℝ) : ℂ :=
  ∑ u ∈ paramBox Y, ∑ v ∈ paramBox Y,
    if InRoots Y m n u v then e (quad A B C P R u v) else 0

theorem rootSum_eq (Y m n : ℕ) (A B C P R : ℝ) :
    rootSum Y m n A B C P R = ∑ p ∈ rootDomain Y m n, e (quad A B C P R p.1 p.2) := by
  simp only [rootSum, rootDomain, sum_filter, sum_product]

/-- Complex-valued cutoff, for formulations using a *product* of indicators. -/
def rootInd (Y : ℕ) (z : ℤ) : ℂ := if z ∈ rootBox Y then 1 else 0

theorem rootSum_eq_product (Y m n : ℕ) (A B C P R : ℝ) :
    rootSum Y m n A B C P R = ∑ u ∈ paramBox Y, ∑ v ∈ paramBox Y,
      rootInd Y (L1 m n u v) * rootInd Y (L2 m n u v) *
      rootInd Y (L3 m n u v) * rootInd Y (L4 m n u v) * e (quad A B C P R u v) := by
  unfold rootSum
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h₁ : L1 m n u v ∈ rootBox Y <;> by_cases h₂ : L2 m n u v ∈ rootBox Y <;>
    by_cases h₃ : L3 m n u v ∈ rootBox Y <;> by_cases h₄ : L4 m n u v ∈ rootBox Y <;>
    simp [rootInd, InRoots, h₁, h₂, h₃, h₄]

/-- A witness directly consumable as an integer interval of natural length.
The last inequality uses the *bare* one-dimensional Base chirp, with no mask.
Every point of the interval on the stated affine line really belongs to `D`. -/
def HasSlice (Y : ℕ) (D : Finset (ℤ × ℤ)) (d : Dir) (A B C P R r : ℝ) : Prop :=
  ∃ t ∈ intBox (4*longU Y), ∃ (a : ℤ) (L : ℕ),
    0 < L ∧ L ≤ 4*longU Y+1 ∧ Ico a (a+(L:ℤ)) ⊆ paramBox Y ∧
    (∀ i ∈ Ico a (a+(L:ℤ)), d.pt t i ∈ D) ∧
    r ≤ ‖∑ i ∈ Ico a (a+(L:ℤ)), chirp (d.lead A B C) (d.tilt B C P R t) i‖

/-- Generic quadratic specialization for any domain in the parameter box
with convex same-color line fibers. The precise line count allows any
positive user-supplied height `r`. -/
theorem quadratic_slice {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ] {Y : ℕ}
    (d : Dir) (D : Finset (ℤ × ℤ)) (color : ℤ × ℤ → κ) {A B C P R r : ℝ}
    (hD : D ⊆ paramBox Y ×ˢ paramBox Y) (hc : ConvexFibers d D color) (hr : 0 < r)
    (hbig : ((8*longU Y+1:ℕ):ℝ)*(Fintype.card κ:ℝ)*r ≤
      ‖∑ p ∈ D, e (quad A B C P R p.1 p.2)‖) : HasSlice Y D d A B C P R r := by
  obtain ⟨t,ht,_,a,L,hL,hlen,hsub,hs,hpeak⟩ := interval_slice (k := 2*longU Y) d D color
    (fun p => e (quad A B C P R p.1 p.2)) hD hc hr (by
      rwa [show 4*(2*longU Y) = 8*longU Y by omega])
  rw [show 2*(2*longU Y) = 4*longU Y by omega] at ht hlen
  exact ⟨t,ht,a,L,hL,hlen,hsub,fun i hi => (hs i hi).1,
    hpeak.trans_eq (norm_sum_line ..)⟩

/-- Main theorem. It is uniform in the two slopes (no nondegeneracy,
primality or distinctness hypotheses). A 16-color split handles all four
*erased* zeros exactly. There are at most `8*U+1 ≤ 9*U` line labels. -/
theorem rootBox_slice {Y m n : ℕ} {A B C P R η : ℝ}
    (hU : 0 < longU Y) (hη : 0 < η)
    (hbig : η*(longU Y:ℝ)^2 ≤ ‖rootSum Y m n A B C P R‖) (d : Dir) :
    HasSlice Y (rootDomain Y m n) d A B C P R (η*(longU Y:ℝ)/144) := by
  have hU' : (1:ℝ) ≤ longU Y := by exact_mod_cast hU
  have hr : 0 < η*(longU Y:ℝ)/144 := by positivity
  apply quadratic_slice (Y := Y) d (rootDomain Y m n) (rootColor m n)
    (filter_subset ..) (rootBox_convex Y m n d) hr
  rw [← rootSum_eq]
  refine le_trans ?_ hbig
  have hcard : Fintype.card (Fin 4 → Bool) = 16 := by simp
  rw [hcard]
  push_cast
  calc
    _ ≤ (9*(longU Y:ℝ))*16*(η*(longU Y:ℝ)/144) := by gcongr; linarith
    _ = _ := by ring

/-- Reciprocal-height interface: an original sum at least `U²/E` gives,
in each direction, a bare interval sum of size at least `U/(144E)`. -/
theorem rootBox_slice_div {Y m n : ℕ} {A B C P R E : ℝ}
    (hU : 0 < longU Y) (hE : 0 < E)
    (hbig : (longU Y:ℝ)^2/E ≤ ‖rootSum Y m n A B C P R‖) (d : Dir) :
    HasSlice Y (rootDomain Y m n) d A B C P R ((longU Y:ℝ)/(144*E)) := by
  have hb : (1/E)*(longU Y:ℝ)^2 ≤ ‖rootSum Y m n A B C P R‖ := by
    simpa only [one_div, div_eq_inv_mul, mul_one] using hbig
  convert rootBox_slice hU (one_div_pos.mpr hE) hb d using 1; ring

/-- Unpunctured alternative: an arbitrary finite family of closed linear
strips with arbitrary integral endpoints. This includes parallelograms and
cutoffs in which zero is allowed. No sign partition is needed. -/
def stripDomain {ι : Type*} [Fintype ι] (Y : ℕ) (v : ι → ℤ × ℤ) (lo hi : ι → ℤ) :
    Finset (ℤ × ℤ) := (paramBox Y ×ˢ paramBox Y).filter (fun p => ∀ j, lin (v j) p ∈ Icc (lo j) (hi j))

theorem stripDomain_convex {ι : Type*} [Fintype ι] (Y : ℕ) (v : ι → ℤ × ℤ)
    (lo hi : ι → ℤ) (d : Dir) : ConvexFibers d (stripDomain Y v lo hi) (fun _ => ()) := by
  intro t a i b c hai hib ha hca hb _
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  exact ⟨mem_filter.mpr ⟨d.square_between hai hib ha hb,
    fun j => band_between (v j) d hai hib (ha' j) (hb' j)⟩, hca⟩

/-- Exact threshold for arbitrary closed-strip indicators at scale `η U²`.
The number of strips does not enter the conclusion. -/
theorem strip_slice {ι : Type*} [Fintype ι] {Y : ℕ} (v : ι → ℤ × ℤ) (lo hi : ι → ℤ)
    {A B C P R η : ℝ} (hU : 0 < longU Y) (hη : 0 < η)
    (hbig : η*(longU Y:ℝ)^2 ≤ ‖∑ u ∈ paramBox Y, ∑ w ∈ paramBox Y,
      if ∀ j, lin (v j) (u,w) ∈ Icc (lo j) (hi j) then e (quad A B C P R u w) else 0‖)
    (d : Dir) : HasSlice Y (stripDomain Y v lo hi) d A B C P R (η*(longU Y:ℝ)/9) := by
  have hU' : (1:ℝ) ≤ longU Y := by exact_mod_cast hU
  have hr : 0 < η*(longU Y:ℝ)/9 := by positivity
  apply quadratic_slice (Y := Y) d (stripDomain Y v lo hi) (fun _ => ())
    (filter_subset ..) (stripDomain_convex Y v lo hi d) hr
  simp only [stripDomain, sum_filter, sum_product, Fintype.card_unit, Nat.cast_one, mul_one]
  refine le_trans ?_ hbig
  push_cast
  calc _ ≤ (9*(longU Y:ℝ))*(η*(longU Y:ℝ)/9) := by gcongr; linarith
       _ = _ := by ring

/-- Bridge to the four literal `L1`--`L4` support inequalities when zero is
allowed. Use `strip_slice (rootCoeff m n) (fun _ => -N) (fun _ => N)`.
The equivalence works at an arbitrary cutoff, not only `rootN Y`. -/
theorem full_roots_iff {m n N : ℕ} {p : ℤ × ℤ} :
    (∀ j, lin (rootCoeff m n j) p ∈ Icc (-(N:ℤ)) (N:ℤ)) ↔
    L1 m n p.1 p.2 ∈ intBox N ∧ L2 m n p.1 p.2 ∈ intBox N ∧
    L3 m n p.1 p.2 ∈ intBox N ∧ L4 m n p.1 p.2 ∈ intBox N := by
  simp [intBox, rootCoeff, Fin.forall_fin_succ, lin, L1, L2, L3, L4, sub_eq_add_neg]

end
end E773.Slicing3
