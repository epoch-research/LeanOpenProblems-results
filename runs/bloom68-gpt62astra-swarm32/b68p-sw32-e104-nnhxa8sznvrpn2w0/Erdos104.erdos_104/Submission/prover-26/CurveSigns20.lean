import Submission.SignCritical20
import Submission.BezoutPlane104

/-! # Sharp sign-pattern count on an irreducible real plane curve

Use one common exponentially tilted wall polynomial and the critical-witness
argument on a compact disk. An affine family of three tilt choices suffices.
-/

open Set MvPolynomial Finset

namespace Erdos104.CurveSigns20
open SignCritical20

lemma irreducible_pos {f : Poly} (hf : Irreducible f) : 0 < f.totalDegree := by
  by_contra! h
  have h' := (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h))
  have hc : f.coeff 0 ≠ 0 := by intro e; rw [e,map_zero] at h'; exact hf.ne_zero h'
  exact hf.not_isUnit (h' ▸ (isUnit_iff_ne_zero.mpr hc).map C)

lemma pderiv_degree_lt (f : Poly) (i : Fin 2) (hf : 0 < f.totalDegree) :
    (pderiv i f).totalDegree < f.totalDegree := by
  apply (Finset.sup_lt_iff hf).2
  intro m hm
  have hh := mem_support_iff.mp hm
  rw [coeff_pderiv] at hh
  have hb := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hh))
  have hw : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_fintype _ (fun _ (v : ℕ) => v) (fun _ => rfl),
      Finsupp.sum_fintype _ (fun _ (v : ℕ) => v) (fun _ => rfl)]
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  rw [hw] at hb
  exact hb

lemma pderiv_degree_le (f : Poly) (i : Fin 2) : (pderiv i f).totalDegree ≤ f.totalDegree := by
  by_cases h : f.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp h,pderiv_C,totalDegree_zero,totalDegree_C]
  · exact (pderiv_degree_lt _ _ (Nat.pos_of_ne_zero h)).le

lemma some_partial {f : Poly} (he : 0 < f.totalDegree) : ∃ i, pderiv i f ≠ 0 := by
  by_contra! h
  have hn : ∃ m ∈ f.support, m ≠ 0 := by
    by_contra! hv
    have hh : f.totalDegree ≤ 0 := Finset.sup_le fun m hm => by simp [hv m hm]
    omega
  obtain ⟨m,hm,hne⟩ := hn
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by contrapose! hne; ext j; simpa using hne j
  have hmi : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have hz := congrArg (coeff (m-Finsupp.single i 1)) (h i)
  rw [coeff_pderiv,tsub_add_cancel_of_le hmi,coeff_zero] at hz
  exact mul_ne_zero (mem_support_iff.mp hm) (by positivity) hz

private lemma curveCrit_degree (f R : Poly) (v : Input) :
    (curveCrit f R v).totalDegree ≤ f.totalDegree + R.totalDegree := by
  have hh (i) : (crit R v i).totalDegree ≤ R.totalDegree :=
    (totalDegree_add ..).trans (max_le (pderiv_degree_le ..)
      ((totalDegree_mul ..).trans (by simp)))
  apply (totalDegree_sub ..).trans (max_le _ _)
  · exact (totalDegree_mul ..).trans (Nat.add_le_add (pderiv_degree_le ..) (hh _))
  · exact (totalDegree_mul ..).trans (Nat.add_le_add (pderiv_degree_le ..) (hh _))

/-- Only three fixed tilt vectors need be tried, regardless of the test walls. -/
lemma exists_tilt {f R : Poly} (hf : Irreducible f) (hR : ¬ f ∣ R) :
    ∃ v : Input, ¬ f ∣ curveCrit f R v := by
  by_contra! hd
  have he := irreducible_pos hf
  obtain ⟨i,hi⟩ := some_partial he
  have hfi : ¬ f ∣ pderiv i f := fun hv => (pderiv_degree_lt f i he).not_ge
    (totalDegree_le_of_dvd_of_isDomain hv hi)
  have hnn := hf.prime.not_dvd_mul hfi hR
  apply hnn
  fin_cases i
  · convert dvd_sub (hd ![0,1]) (hd 0) using 1
    simp [curveCrit, crit]; ring
  · convert dvd_sub (hd 0) (hd ![1,0]) using 1
    simp [curveCrit, crit]; ring

private lemma cutoff_degree (c : ℝ) : (cutoff c).totalDegree ≤ 2 := by
  apply (totalDegree_sub ..).trans (max_le _ _)
  · exact (totalDegree_sub ..).trans (by simp)
  · simp

/-- One point on the curve per distinct strict sign vector. Indexing by the
actual representatives makes this usable as a packing bound. -/
theorem strict_witness_bound {ι : Type*} [Fintype ι] {f : Poly} (hf : Irreducible f)
    (h : ι → Poly) (s : Finset Input) (hs : ∀ w ∈ s, eval w f = 0)
    (ht : ∀ w ∈ s, ∀ j, eval w (h j) ≠ 0) (hinj : Set.InjOn (intSigns h) s) :
    s.card ≤ f.totalDegree * (f.totalDegree + 2 + ∑ i, (h i).totalDegree) := by
  classical
  obtain he | ⟨w0,hw0⟩ := s.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨c,hc,hwall,hw⟩ := exists_cutoff_walls h s ht
  let R := cutoff c * ∏ j, h j
  have hn : ¬ f ∣ R := by
    rintro ⟨q,hq⟩
    apply (hw _ hw0).2
    change eval w0 R = 0
    rw [hq,map_mul,hs w0 hw0,zero_mul]
  obtain ⟨v,hv⟩ := exists_tilt hf hn
  have H (w : s) := exists_curve_critical (disk_isCompact c) hwall v f
    (interior_subset (hw w w.2).1) (hw w w.2).2 (hs w w.2)
  choose x hx hx0 heq hxR hxcrit using H
  have hxi : Function.Injective x := by
    intro i j hij
    apply Subtype.ext
    exact hinj i.2 j.2 ((heq i).intSigns_eq.trans ((hij ▸ (heq j).intSigns_eq).symm))
  let t := Finset.univ.image x
  have hcon : (curveCrit f R v) ≠ 0 := fun hz => hv (hz ▸ dvd_zero f)
  have hbound := BezoutPlane.card_le_totalDegree_mul t hf.ne_zero hcon
    (hf.isRelPrime_iff_not_dvd.mpr hv) (by
      intro y hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨hx0 u,hxcrit u⟩)
  have hd : R.totalDegree ≤ 2 + ∑ i, (h i).totalDegree :=
    (totalDegree_mul ..).trans (Nat.add_le_add (cutoff_degree c) (totalDegree_finsetProd ..))
  calc s.card = t.card := by simp [t,card_image_of_injective _ hxi]
       _ ≤ _ := hbound.trans (Nat.mul_le_mul_left _ ((curveCrit_degree ..).trans (by omega)))


/-- The zero sign is allowed. Tests divisible by the support equation are
identically zero there; the remaining wall hits cost one Bézout bound. -/
theorem irreducible_witness_bound {ι : Type*} [Fintype ι] {f : Poly} (hf : Irreducible f)
    (h : ι → Poly) (s : Finset Input) (hs : ∀ w ∈ s, eval w f = 0)
    (hinj : Set.InjOn (intSigns h) s) :
    s.card ≤ f.totalDegree * (f.totalDegree + 2 + 2 * ∑ i, (h i).totalDegree) := by
  classical
  let good := Finset.univ.filter fun j => ¬ f ∣ h j
  let g (u : good) := h u
  let Q := ∏ u, g u
  have hn : ¬ f ∣ Q := hf.prime.not_dvd_finsetProd (fun u _ => (mem_filter.mp u.2).2)
  have hQ : Q ≠ 0 := fun hh => hn (hh ▸ dvd_zero f)
  have hg0 {x} (hx : eval x Q ≠ 0) (u : good) : eval x (g u) ≠ 0 := by
    apply (Finset.prod_ne_zero_iff.mp (by simpa [Q] using hx : (∏ u, eval x (g u)) ≠ 0))
    exact mem_univ _
  have hi : Set.InjOn (intSigns g) s := by
    intro x hx y hy hxy
    apply hinj hx hy
    funext j
    by_cases hj : j ∈ good
    · exact congrFun hxy ⟨j,hj⟩
    · have hd : f ∣ h j := by simpa [good] using hj
      obtain ⟨a,ha⟩ := hd
      simp [intSigns,ha,hs x hx,hs y hy]
  let T := s.filter fun x => eval x Q = 0
  let S := s.filter fun x => eval x Q ≠ 0
  have hb := BezoutPlane.card_le_totalDegree_mul T hf.ne_zero hQ
    (hf.isRelPrime_iff_not_dvd.mpr hn) (fun x hx =>
      ⟨hs x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
  have hd : (∑ u, (g u).totalDegree) ≤ ∑ j, (h j).totalDegree := by
    dsimp [g]
    rw [Finset.sum_attach good (fun j => (h j).totalDegree)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hqdeg : Q.totalDegree ≤ ∑ u, (g u).totalDegree := totalDegree_finsetProd ..
  have hS := strict_witness_bound hf g S (fun x hx => hs x (mem_filter.mp hx).1)
    (fun _ hx => hg0 (mem_filter.mp hx).2) (hi.mono (Finset.filter_subset ..))
  calc s.card = T.card + S.card := (s.card_filter_add_card_filter_not _).symm
       _ ≤ f.totalDegree * Q.totalDegree + f.totalDegree * (f.totalDegree + 2 + ∑ u, (g u).totalDegree) := by omega
       _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

/-- Applies to any nonzero support polynomial, including a union of curves,
linear factors, singular curves, and nonzero constants. -/
theorem witness_bound {ι : Type*} [Fintype ι] {f : Poly} (h : ι → Poly)
    (hf : f ≠ 0) (s : Finset Input) (hs : ∀ w ∈ s, eval w f = 0)
    (hinj : Set.InjOn (intSigns h) s) :
    s.card ≤ f.totalDegree * (f.totalDegree + 2 + 2 * ∑ i, (h i).totalDegree) := by
  classical
  induction f using WfDvdMonoid.induction_on_irreducible generalizing s with
  | zero => exact (hf rfl).elim
  | unit u hu =>
    have hz : s = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
      (hu.map (eval w)).ne_zero (hs w hw)
    simp [hz]
  | mul a i ha hi ih =>
    let T := s.filter fun w => eval w i = 0
    let S := s.filter fun w => eval w i ≠ 0
    have hs0 (w : Input) (hw : w ∈ S) : eval w a = 0 := by
      have hh := hs w (mem_filter.mp hw).1
      rw [map_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (mem_filter.mp hw).2
    have hS := ih ha S hs0 (hinj.mono (Finset.filter_subset ..))
    have hT := irreducible_witness_bound hi h T (fun _ hw => (mem_filter.mp hw).2)
      (hinj.mono (Finset.filter_subset ..))
    rw [←s.card_filter_add_card_filter_not (fun w => eval w i = 0),totalDegree_mul_of_isDomain hi.ne_zero ha]
    exact (Nat.add_le_add hT hS).trans (by nlinarith [Nat.zero_le (i.totalDegree*a.totalDegree)])

open scoped Classical in
/-- Number of different ternary sign vectors of the tests on a plane curve
of total degree `e` is at most `e*(e+2+2*D)` for aggregate test degree `D`.
It suffices to bound vectors realized on an arbitrary finite set. -/
theorem image_card_le {ι : Type*} [Fintype ι] {f : Poly} (h : ι → Poly)
    (hf : f ≠ 0) (s : Finset Input) (hs : ∀ w ∈ s, eval w f = 0) :
    (s.image (intSigns h)).card ≤ f.totalDegree * (f.totalDegree + 2 + 2*∑ i, (h i).totalDegree) := by
  classical
  obtain ⟨W,hW,hi,heq⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (s : Set Input)
    (s.image (intSigns h)) (by rw [Finset.coe_image]; exact Set.surjOn_image _ _)
  simpa [← heq,card_image_of_injOn hi] using witness_bound h hf W (fun w hw => hs w (hW hw)) hi

end Erdos104.CurveSigns20
