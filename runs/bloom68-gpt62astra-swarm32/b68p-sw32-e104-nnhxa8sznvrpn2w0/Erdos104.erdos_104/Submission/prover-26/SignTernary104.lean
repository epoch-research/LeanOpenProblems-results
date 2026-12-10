import Submission.SignCount104

/-! # Sharp-order counting for all planar polynomial sign components, including zeros -/

noncomputable section
open Set Filter MvPolynomial SignMax104
open scoped Topology
namespace Erdos104.SignCount

/-- Cantor intersection for connectedness, in a normal Hausdorff space. -/
theorem preconnected_inter_antitone {E : Type*} [TopologicalSpace E] [T4Space E]
    (S : ℕ → Set E) (hm : Antitone S) (hc : ∀ n, IsClosed (S n)) (hk : IsCompact (S 0))
    (hp : ∀ n, IsPreconnected (S n)) : IsPreconnected (⋂ n, S n) := by
  classical
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter hc)).mpr
  intro a b ha hb hcov hdis
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation ha hb hdis
  let K := S 0 ∩ (u ∪ v)ᶜ
  have hK : IsCompact K := hk.inter_right (hu.union hv).isClosed_compl
  have hi : K ∩ ⋂ n, S n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨_, hx⟩, hy⟩
    exact hx (union_subset_union hau hbv (hcov hy))
  obtain ⟨n, hn⟩ := hK.elim_directed_family_closed S hc hi hm.directed_ge
  have hsub : S n ⊆ u ∪ v := by
    intro x hx
    by_contra he
    exact eq_empty_iff_forall_notMem.mp hn x ⟨⟨hm (Nat.zero_le _) hx, he⟩, hx⟩
  rcases (hp n).subset_or_subset hu hv huv hsub with h | h
  · left
    intro x hx
    exact (hcov hx).resolve_right fun hxb => disjoint_left.mp huv (h (iInter_subset S n hx)) (hbv hxb)
  · right
    intro x hx
    exact (hcov hx).resolve_left fun hxa => disjoint_left.mp huv (hau hxa) (h (iInter_subset S n hx))

def signCell {ι : Type*} (H : ι → SignMax104.Poly) (x : Point) : Set Point :=
  {y | ∀ i, SignType.sign (eval y (H i)) = SignType.sign (eval x (H i))}

private def tick (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
private theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick; positivity
private theorem tick_mono : Antitone tick := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

/-- Freeze a positive margin `d` for every strict sign and thicken equality constraints by `e`. -/
private def bandAtom (d e s : ℝ) : Set ℝ :=
  if s = 0 then Icc (-e) e else if 0 < s then Ici d else Iic (-d)

private theorem isClosed_bandAtom (d e s : ℝ) : IsClosed (bandAtom d e s) := by
  unfold bandAtom
  split_ifs <;> first | exact isClosed_Icc | exact isClosed_Iic | exact isClosed_Ici

private theorem bandAtom_mono {d e e' s : ℝ} (he : e ≤ e') : bandAtom d e s ⊆ bandAtom d e' s := by
  unfold bandAtom
  split_ifs
  · exact Icc_subset_Icc (neg_le_neg he) he
  all_goals exact Subset.rfl

private theorem bandAtom_self {d e s : ℝ} (he : 0 ≤ e) (hs : s ≠ 0 → d ≤ |s|) : s ∈ bandAtom d e s := by
  unfold bandAtom
  split_ifs with h h'
  · subst s; exact ⟨neg_nonpos.mpr he, he⟩
  · simpa [abs_of_pos h'] using hs h
  · have := hs h
    rw [abs_of_nonpos (not_lt.mp h')] at this
    exact le_neg.mpr this

private theorem sign_of_all_bandAtom {d s t : ℝ} (hd : 0 < d) (h : ∀ n, t ∈ bandAtom d (tick n) s) :
    SignType.sign t = SignType.sign s := by
  by_cases he : s = 0
  · subst s
    suffices ht : t = 0 by rw [ht]
    by_contra ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr ht)
    have hb : t ∈ Icc (-(tick n)) (tick n) := by simpa [bandAtom] using h n
    exact hn.not_ge (abs_le.mpr hb)
  · by_cases hs : 0 < s
    · have hb : d ≤ t := by simpa [bandAtom, he, hs] using h 0
      rw [sign_pos (hd.trans_le hb), sign_pos hs]
    · have hb : t ≤ -d := by simpa [bandAtom, he, hs] using h 0
      rw [sign_neg (hb.trans_lt (neg_neg_of_pos hd)), sign_neg ((lt_or_eq_of_le (not_lt.mp hs)).resolve_right he)]

private def closedBand {ι : Type*} (H : ι → SignMax104.Poly) (R d : ℝ) (n : ℕ) (x : Point) : Set Point :=
  Icc (fun _ => -R) (fun _ => R) ∩ ⋂ i, (fun z => eval z (H i)) ⁻¹' bandAtom d (tick n) (eval x (H i))

private theorem closedBand_mono {ι : Type*} (H : ι → SignMax104.Poly) (R d : ℝ) (x : Point) :
    Antitone (fun n => closedBand H R d n x) := by
  intro i j hij y hy
  exact ⟨hy.1, mem_iInter.mpr fun l => bandAtom_mono (tick_mono hij) (mem_iInter.mp hy.2 l)⟩

private theorem isClosed_closedBand {ι : Type*} (H : ι → SignMax104.Poly) (R d : ℝ) (n : ℕ) (x : Point) :
    IsClosed (closedBand H R d n x) :=
  isClosed_Icc.inter (isClosed_iInter fun i => (isClosed_bandAtom _ _ _).preimage (H i).continuous_eval)

private theorem eventually_separated {ι : Type*} (H : ι → SignMax104.Poly) (R d : ℝ) (x y : Point)
    (hx : ∀ j, |x j| < R) (hd : 0 < d) (hs : ∀ i, eval x (H i) ≠ 0 → d < |eval x (H i)|)
    (hsep : y ∉ connectedComponentIn (signCell H x) x) :
    ∀ᶠ n in atTop, y ∉ connectedComponentIn (closedBand H R d n x) x := by
  let B := fun n => closedBand H R d n x
  let S := fun n => closure (connectedComponentIn (B n) x)
  have hm : Antitone S := fun _ _ h => closure_mono (connectedComponentIn_mono x (closedBand_mono H R d x h))
  have hsub (n : ℕ) : S n ⊆ B n := closure_minimal (connectedComponentIn_subset (B n) x) (isClosed_closedBand ..)
  have hk : IsCompact (S 0) := isCompact_Icc.of_isClosed_subset isClosed_closure fun _ hy => (hsub 0 hy).1
  have hxp : x ∈ ⋂ n, S n := by
    refine mem_iInter.mpr fun n => subset_closure (mem_connectedComponentIn ⟨?_, mem_iInter.mpr fun i => ?_⟩)
    · exact ⟨fun j => (abs_lt.mp (hx j)).1.le, fun j => (abs_lt.mp (hx j)).2.le⟩
    · exact bandAtom_self (tick_pos n).le (fun h => (hs i h).le)
  have hconn := preconnected_inter_antitone S hm (fun _ => isClosed_closure) hk
    (fun _ => isPreconnected_connectedComponentIn.closure)
  have hlim : ⋂ n, S n ⊆ signCell H x := by
    intro z hz i
    exact sign_of_all_bandAtom hd fun n => mem_iInter.mp (hsub n (mem_iInter.mp hz n)).2 i
  have hyn : y ∉ ⋂ n, S n := fun hy => hsep (hconn.subset_connectedComponentIn hxp hlim hy)
  simp only [mem_iInter, not_forall] at hyn
  obtain ⟨n, hn⟩ := hyn
  filter_upwards [eventually_ge_atTop n] with m hm'
  exact fun h => hn (hm hm' (subset_closure h))

private def cut (d e : ℝ) : Fin 4 → ℝ := ![-d, d, -e, e]

private theorem ne_cut {d e s : ℝ} (he : 0 < e) (he' : e ≤ d) (hs : s ≠ 0 → d < |s|) (j : Fin 4) :
    s ≠ cut d e j := by
  have hd := he.trans_le he'
  intro hc
  subst s
  fin_cases j
  · have h : d < |-d| := hs (neg_ne_zero.mpr hd.ne')
    simp [abs_of_pos hd] at h
  · have h : d < |d| := hs hd.ne'
    simp [abs_of_pos hd] at h
  · have h : d < |-e| := hs (neg_ne_zero.mpr he.ne')
    rw [abs_neg, abs_of_pos he] at h
    exact h.not_ge he'
  · have h : d < |e| := hs he.ne'
    rw [abs_of_pos he] at h
    exact h.not_ge he' 

private theorem mem_band_of_same {d e s t : ℝ} (he : 0 < e) (hs : s ≠ 0 → d < |s|)
    (h : ∀ j, 0 < (s-cut d e j) * (t-cut d e j)) : t ∈ bandAtom d e s := by
  rcases lt_trichotomy s 0 with hn | hz | hp
  · have hsd := hs hn.ne
    rw [abs_of_neg hn] at hsd
    have hh : 0 < (s - -d)*(t - -d) := h 0
    have hh' : t - -d < 0 := (mul_pos_iff.mp hh).resolve_left (by rintro ⟨h', _⟩; linarith) |>.2
    simpa [bandAtom, hn.ne, not_lt_of_ge hn.le] using sub_nonpos.mp hh'.le
  · subst s
    have h1 : 0 < (0 - -e) * (t - -e) := h 2
    have h2 : 0 < (0 - e) * (t - e) := h 3
    have hl : 0 < t - -e := ((mul_pos_iff.mp h1).resolve_right (by rintro ⟨h', _⟩; linarith)).2
    have hr : t-e < 0 := ((mul_pos_iff.mp h2).resolve_left (by rintro ⟨h', _⟩; linarith)).2
    simpa [bandAtom] using And.intro (sub_nonneg.mp hl.le) (sub_nonpos.mp hr.le)
  · have hsd := hs hp.ne'
    rw [abs_of_pos hp] at hsd
    have hh : 0 < (s-d) * (t-d) := h 1
    have hh' : 0 < t-d := ((mul_pos_iff.mp hh).resolve_right (by rintro ⟨h', _⟩; linarith)).2
    simpa [bandAtom, hp.ne', hp] using sub_nonneg.mp hh'.le

private def shifted {ι : Type*} (H : ι → SignMax104.Poly) (d e : ℝ) : ι × Fin 4 → SignMax104.Poly :=
  fun (i,j) => H i - C (cut d e j)

private theorem strict_shifted_bound {ι : Type*} [Fintype ι] (H : ι → SignMax104.Poly) (d e : ℝ) :
    (∑ ij, (shifted H d e ij).totalDegree) ≤ 4 * ∑ i, (H i).totalDegree := by
  classical
  calc
    _ ≤ ∑ ij : ι × Fin 4, (H ij.1).totalDegree := Finset.sum_le_sum fun ⟨i,j⟩ _ =>
      totalDegree_sub_C_le (H i) (cut d e j)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.mul_sum]; simp

private theorem eventually_smalldelta {ι : Type*} [Fintype ι] (H : ι → SignMax104.Poly) (W : Finset Point) :
    ∀ᶠ n in atTop, ∀ x : W, ∀ i, eval x.val (H i) ≠ 0 → tick n < |eval x.val (H i)| := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun i => ?_
  by_cases h : eval x.val (H i) = 0
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr h)
    exact (eventually_ge_atTop n).mono fun _ hm _ => (tick_mono hm).trans_lt hn

/-- A finite set meeting every connected component of each ternary sign condition at most once
has size `O((1+sum of degrees)^2)`. Vanishing and disconnected sign sets are both allowed. -/
theorem sign_component_bound {ι : Type*} [Fintype ι] (H : ι → SignMax104.Poly) (W : Finset Point)
    (hdist : ∀ x ∈ W, ∀ y ∈ W, y ∈ connectedComponentIn (signCell H x) x → x = y) :
    W.card ≤ (4 + 4 * ∑ i, (H i).totalDegree)^2 := by
  classical
  obtain ⟨R, _, hr⟩ := exists_boxRadius W
  obtain ⟨k, hk⟩ := (eventually_smalldelta H W).exists
  let d := tick k
  have hd : 0 < d := tick_pos k
  have hsep : ∀ᶠ n in atTop, ∀ x y : W, x ≠ y → y.val ∉ connectedComponentIn (closedBand H R d n x.val) x.val := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ hn => (hn hxy).elim
    · apply (eventually_separated H R d x.val y.val (hr x x.prop) hd (hk x) ?_).mono
      · exact fun _ hn _ => hn
      · exact fun h => hxy (Subtype.ext (hdist x.val x.prop y.val y.prop h))
  obtain ⟨n, hle, hn⟩ := ((eventually_ge_atTop k).and hsep).exists
  let H' := shifted H d (tick n)
  have hW : ∀ x ∈ W, x ∈ strictRegion R H' := by
    intro x hx
    refine ⟨hr x hx, ?_⟩
    rintro ⟨i,j⟩
    simpa [H', shifted, sub_ne_zero] using ne_cut (tick_pos n) (tick_mono hle) (hk ⟨x,hx⟩ i) j
  apply (strict_box_component_bound H' R W hW ?_).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left (strict_shifted_bound H _ _) 4) _)
  intro x hx y hy hxy
  by_contra hneq
  apply hn ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hneq (congrArg Subtype.val h))
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hW x hx)) ?_ hxy
  intro z hz
  have hz' := (connectedComponentIn_subset _ _ hz).1
  refine ⟨⟨fun j => (abs_lt.mp (hz' j)).1.le, fun j => (abs_lt.mp (hz' j)).2.le⟩, mem_iInter.mpr fun i => ?_⟩
  apply mem_band_of_same (tick_pos n) (hk ⟨x,hx⟩ i)
  intro j
  simpa [H', shifted] using same_sign_of_mem_component (hW x hx) hz (i,j)

/-- Finite labels constant on each sign component realized by their planar parameter. -/
theorem sign_labels_bound {ι M L : Type*} [Fintype ι] [DecidableEq L] (H : ι → SignMax104.Poly)
    (s : Finset M) (x : M → Point) (label : M → L)
    (hconst : ∀ i ∈ s, ∀ j ∈ s, x j ∈ connectedComponentIn (signCell H (x i)) (x i) → label i = label j) :
    (s.image label).card ≤ (4 + 4 * ∑ i, (H i).totalDegree)^2 := by
  classical
  obtain ⟨t, ht, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (s : Set M) (s.image label)
    (show Set.SurjOn label (s : Set M) ↑(s.image label) by rw [Finset.coe_image]; exact surjOn_image ..)
  have hW : ∀ xi ∈ t.image x, ∀ xj ∈ t.image x, xj ∈ connectedComponentIn (signCell H xi) xi → xi = xj := by
    intro xi hxi xj hxj hcomp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxj
    exact congrArg x (hinj hi hj (hconst i (ht hi) j (ht hj) hcomp))
  have hxi : Set.InjOn x ↑t := by
    intro i hi j hj h
    apply hinj hi hj (hconst i (ht hi) j (ht hj) ?_)
    rw [h]
    exact mem_connectedComponentIn (fun _ => rfl)
  rw [← himg, Finset.card_image_of_injOn hinj, ← Finset.card_image_of_injOn hxi]
  exact sign_component_bound H _ hW

end Erdos104.SignCount
