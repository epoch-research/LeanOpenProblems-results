import Submission.PlanarST

/-! # Projection of finite line incidence systems to nonvertical lines in the plane -/
namespace Erdos1083.RichLinePrune
open Finset Classical Erdos1083.PlanarST

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A generic pair of real linear functionals on a finite configuration,
the first separating points and the pair preserving all collinear triples.
Neither completeness nor finite-dimensionality is needed. -/
theorem exists_projection (P : Finset V) : ∃ (g : V → Point) (L : V → V → Line),
    Set.InjOn g P ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z ∈ P,
      On (g z) (L x y) ↔ z ∈ affineSpan ℝ ({x,y} : Set V) := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun u : P.offDiag => u.val.2 - u.val.1)
    (fun u => sub_ne_zero.mpr (mem_offDiag.mp u.property).2.2.symm)
  have hf' {x y : V} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : f y - f x ≠ 0 := by
    simpa using hf ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hne⟩⟩
  let a (x y z : V) := (f z - f x) / (f y - f x)
  let w (x y z : V) := z - x - (a x y z) • (y - x)
  let W := ((P ×ˢ P ×ˢ P).image (fun h : V × V × V => w h.1 h.2.1 h.2.2)).erase 0
  obtain ⟨h,hh⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun u : W => u.val) (fun u => (mem_erase.mp u.property).1)
  have hreg {x y z : V} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
      h (w x y z) = 0 → w x y z = 0 := by
    intro he; by_contra! hw
    exact hh ⟨_, mem_erase.mpr ⟨hw,mem_image.mpr ⟨(x,y,z),by simp [hx,hy,hz],rfl⟩⟩⟩ he
  let g (x : V) : Point := ![f x, h x]
  let slope (x y : V) := (h y - h x)/(f y - f x)
  let line (x y : V) : Line := (slope x y, h x - slope x y * f x)
  refine ⟨g,line, ?_, fun x hx y hy hxy z hz => ?_⟩
  · intro x hx y hy he; by_contra! hne
    exact hf' hx hy hne <| sub_eq_zero.mpr (congrFun he 0).symm
  · have d := hf' hx hy hxy
    constructor
    · intro hrow
      have hr : h (w x y z) = 0 := by
        change h z = slope x y * f z + (h x - slope x y * f x) at hrow
        simp only [w, map_sub,map_smul,smul_eq_mul,a]
        dsimp only [slope] at hrow
        field_simp [d] at hrow ⊢; linarith only [hrow]
      have hw' := hreg hx hy hz hr
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨a x y z, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      exact eq_sub_iff_add_eq.mp (sub_eq_zero.mp hw').symm
    · intro hline
      obtain ⟨c,hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hc
      change h z = slope x y * f z + (h x - slope x y * f x)
      rw [←hc]; simp only [map_add,map_sub,map_smul,smul_eq_mul,slope]
      field_simp [d]; ring

/-- Finite set of all affine lines spanned by distinct input points. -/
noncomputable def spanned (P : Finset V) : Finset (AffineSubspace ℝ V) :=
  P.offDiag.image fun ab => affineSpan ℝ ({ab.1,ab.2} : Set V)

/-- The `t`-rich count for arbitrary spanned lines in a real vector space. -/
theorem richLines (hp : Partition2D) (P : Finset V) (U : Finset (AffineSubspace ℝ V))
    (hU : U ⊆ spanned P) {t : ℕ} (ht : 2 ≤ t)
    (h : ∀ u ∈ U, t ≤ (P.filter (· ∈ u)).card) :
    (U.card : ℝ) ≤ 1000000 * (P.card : ℝ)^2 / (t : ℝ)^3 + 2 * P.card / t := by
  classical
  obtain ⟨g,L,hi,hL⟩ := exists_projection P
  let Q := P.image g
  have qq : Q.card = P.card := card_image_of_injOn hi
  have hrep (u) (hu : u ∈ U) : ∃ ab ∈ P.offDiag, affineSpan ℝ ({ab.1,ab.2} : Set V) = u :=
    mem_image.mp (hU hu)
  choose ab hab heq using hrep
  let row (u : U) : Line := L (ab u u.property).1 (ab u u.property).2
  have eqI (u : U) (z : V) (hz : z ∈ P) : On (g z) (row u) ↔ z ∈ u.val := by
    obtain ⟨a,b,c⟩ := mem_offDiag.mp (hab u u.property)
    simpa only [row, heq u u.property] using hL _ a _ b c z hz
  have rowi : Function.Injective row := by
    intro u v hrow
    have eqrow (z : V) (hz : z ∈ P) : z ∈ u.val ↔ z ∈ v.val := by rw [← eqI _ _ hz, ← eqI _ _ hz, hrow]
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp (hab u u.property)
    have eq1 := heq u u.property; have eq2 := heq v v.property
    apply Subtype.ext
    rw [← eq1, ← eq2]
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne _ _ hn
    · rw [eq2, ← eqrow _ ha]; exact (congrArg ((ab u u.property).1 ∈ ·) eq1).mp (left_mem_affineSpan_pair ..)
    · rw [eq2, ← eqrow _ hb]; exact (congrArg ((ab u u.property).2 ∈ ·) eq1).mp (right_mem_affineSpan_pair ..)
  let U' := univ.image row
  have uu : U'.card = U.card := (card_image_of_injective _ rowi).trans (by simp)
  rw [←qq, ←uu]; apply richLines_of_partition hp Q U' ht
  intro l hl
  obtain ⟨u, _, rfl⟩ := mem_image.mp hl
  apply (h u u.property).trans
  apply card_le_card_of_injOn g (fun x hx => ?_) (hi.mono (filter_subset ..))
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  exact mem_incident.mpr ⟨mem_image_of_mem _ hx,(eqI u _ hx).mpr hu⟩


/-- A weak third-moment count implies a second-moment bound above any
threshold, with no logarithm lost in the linear rich-object term. -/
theorem tail_sq {ι : Type*} (I : Finset ι) (w : ι → ℕ) {t M : ℕ} {A B : ℝ}
    (ht : 0 < t) (htM : t ≤ M) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : ∀ i ∈ I, t ≤ w i ∧ w i ≤ M)
    (hcount : ∀ q ≥ t, ((I.filter fun i => q ≤ w i).card : ℝ) ≤ A / (q : ℝ)^3 + B/q) :
    (∑ i ∈ I, (w i : ℝ)^2) ≤ 3*A/t + 2*B*M := by
  classical
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hinc (k : ℕ) (hk : t ≤ k) :
      (2*(k:ℝ)+1)*(A / (k+1 : ℝ)^3 + B/(k+1:ℝ)) ≤ 2*A/k - 2*A/(k+1:ℝ) + 2*B := by
    have hkR : (0:ℝ)<k := htR.trans_le (by exact_mod_cast hk)
    have hk1 : 0 < (k:ℝ)+1 := by positivity
    field_simp
    nlinarith only [mul_nonneg ha hkR.le, ha, hb, mul_nonneg hb hkR.le,
      mul_nonneg hb (sq_nonneg (k:ℝ)), mul_nonneg hb (pow_nonneg hkR.le 3)]
  have aux (k : ℕ) (hk : t ≤ k) : (∑ i ∈ I, ((min k (w i) : ℕ):ℝ)^2) ≤
      3*A/t - 2*A/k + 2*B*k - B*t := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hi : I.filter (fun i => t ≤ w i) = I := filter_eq_self.mpr (fun i h => (hw i h).1)
      have h0 := hcount t le_rfl; rw [hi] at h0
      simp only [sum_congr rfl (show ∀ i ∈ I, ((min t (w i) : ℕ):ℝ)^2 = (t:ℝ)^2 from
                                      fun i h => by rw [min_eq_left (hw i h).1]), sum_const, nsmul_eq_mul]
      calc (I.card : ℝ)*(t:ℝ)^2 ≤ (A/(t:ℝ)^3+B/t)*(t:ℝ)^2 := by gcongr
           _ = _ := by field_simp; ring
    | succ k hk ih =>
      let R := I.filter (fun i => k+1 ≤ w i)
      have hdiff (i : ι) : ((min (k+1) (w i) : ℕ):ℝ)^2 =
          ((min k (w i) : ℕ):ℝ)^2 + (if k+1 ≤ w i then 1 else 0)*(2*(k:ℝ)+1) := by
        split_ifs with h
        · rw [min_eq_left h, min_eq_left (by omega : k ≤ w i)]; push_cast; ring
        · simp [min_eq_right (show w i ≤ k + 1 by omega), min_eq_right (show w i ≤ k by omega)]
      simp only [hdiff, sum_add_distrib, ← sum_mul, sum_boole, Nat.cast_add, Nat.cast_one]
      have cc : (R.card : ℝ) ≤ A/((k:ℝ)+1)^3 + B/((k:ℝ)+1) := by
        simpa [R] using hcount (k+1) (by omega)
      have c := (mul_le_mul_of_nonneg_left cc (by positivity : 0 ≤ 2*(k:ℝ)+1)).trans (hinc k hk)
      change _ + (R.card : ℝ)*_ ≤ _
      linarith only [ih,c]
  have hh := aux M htM
  rw [sum_congr rfl (show ∀ i ∈ I, ((min M (w i) : ℕ):ℝ)^2 = (w i:ℝ)^2 from
                         fun i h => by rw [min_eq_right (hw i h).2])] at hh
  have haM : 0 ≤ 2*A/M := by positivity
  have hbt : 0 ≤ B*(t:ℝ) := by positivity
  linarith

/-- The number of ordered pairs discarded by a rich-line deletion. -/
noncomputable def discarded (P : Finset V) (t : ℕ) := P.offDiag.filter fun xy =>
  t ≤ (P.filter (· ∈ affineSpan ℝ ({xy.1,xy.2} : Set V))).card

theorem discarded_bound (hp : Partition2D) (P : Finset V) {t M : ℕ} (ht : 2 ≤ t)
    (hm : ∀ l ∈ spanned P, (P.filter (· ∈ l)).card ≤ M) :
    ((discarded P t).card : ℝ) ≤ 3000000 * (P.card : ℝ)^2 / t + 4 * P.card * M := by
  classical
  let w (l : AffineSubspace ℝ V) := (P.filter (· ∈ l)).card
  let U := (spanned P).filter (fun l => t ≤ w l)
  let c (xy : V × V) := affineSpan ℝ ({xy.1,xy.2} : Set V)
  have maps : Set.MapsTo c (discarded P t) U := fun xy h =>
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have cardfiber (l : AffineSubspace ℝ V) : ((discarded P t).filter (fun xy => c xy = l)).card ≤ (w l)^2 := by
    let T := P.filter (· ∈ l)
    suffices (discarded P t).filter (fun xy => c xy = l) ⊆ T ×ˢ T by simpa only [card_product, sq] using card_le_card this
    intro xy hxy
    obtain ⟨hr,hcl⟩ := mem_filter.mp hxy
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_filter.mp hr).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,hcl ▸ left_mem_affineSpan_pair ..⟩,
      mem_filter.mpr ⟨hb,hcl ▸ right_mem_affineSpan_pair ..⟩⟩
  have hh : (discarded P t).card ≤ ∑ l ∈ U, (w l)^2 :=
    (card_eq_sum_card_fiberwise maps).le.trans (sum_le_sum (fun l _ => cardfiber l))
  rcases le_or_gt t M with htm | hmt
  · have hh' : ((discarded P t).card : ℝ) ≤ ∑ l ∈ U, (w l:ℝ)^2 := by exact_mod_cast hh
    have hg := tail_sq U w (A := 1000000 * (P.card:ℝ)^2) (B := 2*P.card)
      (by omega : 0<t) htm (by positivity) (by positivity)
      (fun l hl => ⟨(mem_filter.mp hl).2,hm _ (mem_filter.mp hl).1⟩) (by
        intro j hj; exact richLines hp P _ ((filter_subset ..).trans (filter_subset ..)) (ht.trans hj)
          (fun l hl => (mem_filter.mp hl).2))
    exact hh'.trans (hg.trans_eq (by ring))
  · have hU : U = ∅ := eq_empty_iff_forall_notMem.mpr (fun l hl =>
      hmt.not_ge ((mem_filter.mp hl).2.trans (hm _ (mem_filter.mp hl).1)))
    rw [hU] at hh; simp only [sum_empty, Nat.le_zero] at hh; rw [hh, Nat.cast_zero]; positivity

end Erdos1083.RichLinePrune
