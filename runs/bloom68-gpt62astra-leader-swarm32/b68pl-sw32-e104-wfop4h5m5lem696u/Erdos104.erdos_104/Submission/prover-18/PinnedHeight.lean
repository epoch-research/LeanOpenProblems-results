import Submission.RobustHeight

/-! # Intrinsic height scale in a pinned model

The pin (one original site and one original spoke) may be chosen *before* selecting the
function field model. No special behavior of heights under conjugation is needed. -/
namespace Erdos104.HeightFrame
open Finset

variable {V K : Type*} [Field K] [Fintype V] [DecidableEq V]

/-- Sum of the actual, unnormalized coordinate heights of a record. -/
noncomputable def pointHeight (H : DegreeHeight K) (p : Pt K) := H.h p.1 + H.h p.2

lemma chord_le_dist (H : DegreeHeight K) {g : K} (hg : g ≠ 0) (p s : Pt K) :
    H.h (chord p s) ≤ gaugeDist H g p s := by
  have h := H.mul_le ((p.1-s.1)/g) ((p.2-s.2)*g)
  rw [show ((p.1-s.1)/g)*((p.2-s.2)*g) = chord p s by unfold chord; field_simp] at h
  exact h

lemma dist_zero_left (H : DegreeHeight K) (p : Pt K) :
    gaugeDist H 1 (0,0) p = pointHeight H p := by simp [gaugeDist,pointHeight,H.neg]

private theorem in_chart {H : DegreeHeight K} {x : V → Pt K} {Γ : Set K} {R : ℝ}
    (h : Charted H x Γ R univ) (T : Finset (Finset V)) (q : Finset V → Pt K)
    (hw : Function.Injective (fun i ↦ (x i).2)) (h3 : ∀ t∈T, t.card = 3)
    (hu : ∀t∈T,∀i∈t,unit (x i) (q t)) :
    ∃ p g, g≠0 ∧ (∀ i, gaugeDist H g p (x i) ≤ R) ∧
      (∀t∈T, ∀ i∈t, gaugeDist H g (x i) (q t) ≤ 8*R) ∧
      (∀t∈T, gaugeDist H g p (q t) ≤ 9*R) := by
  obtain ⟨p,g,_,hg,hs⟩ := h
  have hv (i : V) := hs i (mem_univ _)
  have he (t : Finset V) (ht : t∈T) (i : V) (hi : i∈t) :
      gaugeDist H g (x i) (q t) ≤ 8*R := by
    have hc := card_erase_add_one hi
    rw [h3 t ht] at hc
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (t.erase i).card)
    obtain ⟨hne,hjt⟩ := mem_erase.mp hj
    have d := dist_triangle H g (x i) p (x j)
    rw [dist_symm H g (x i) p] at d
    linarith [center_bound H hg (hu t ht i hi) (hu t ht j hjt) (hw.ne hne.symm),hv i,hv j]
  refine ⟨p,g,hg,hv,he,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [h3 t ht]; decide : 0 < t.card)
  linarith [dist_triangle H g p (x i) (q t),hv i,he t ht i hi]

/-- Passing from the height-normalized chart back to a beforehand-fixed site/spoke costs
only an absolute factor. The center-to-center chord bound does not use the pin. -/
theorem pinned_bounds {H : DegreeHeight K} {x : V → Pt K} {Γ : Set K} {R : ℝ}
    (h : Charted H x Γ R univ) (T : Finset (Finset V)) (q : Finset V → Pt K)
    (hw : Function.Injective (fun i ↦ (x i).2)) (h3 : ∀t∈T,t.card=3)
    (hu : ∀t∈T,∀i∈t,unit (x i) (q t)) (root : V) (hr : x root = (0,0))
    {t₀ : Finset V} (ht₀ : t₀∈T) {a : V} (ha : a∈t₀) (hpin : (x a).1-(q t₀).1=1) :
    (∀ i, pointHeight H (x i) ≤ 18*R) ∧ (∀ t∈T, pointHeight H (q t) ≤ 26*R) ∧
      (∀ t∈T, ∀e∈T,H.h (chord (q t) (q e)) ≤ 18*R) := by
  obtain ⟨p,g,hg,hsite,hspoke,hcenter⟩ := in_chart h T q hw h3 hu
  have hb := hspoke t₀ ht₀ a ha
  unfold gaugeDist at hb
  rw [hpin,one_div,H.inv] at hb
  have hg8 : H.h g ≤ 8*R := by linarith [H.nonneg (((x a).2-(q t₀).2)*g)]
  have hroot := hsite root
  rw [hr,dist_symm H g p (0,0)] at hroot
  have transfer (u : Pt K) : pointHeight H u ≤ gaugeDist H g p u + 17*R := by
    have b := gauge_change H one_ne_zero hg (0,0) u
    rw [dist_zero_left,div_one] at b
    linarith [dist_triangle H g (0,0) p u]
  refine ⟨fun i ↦ by linarith [transfer (x i),hsite i],
    fun t ht ↦ by linarith [transfer (q t),hcenter t ht],?_⟩
  intro t ht e he
  have d := dist_triangle H g (q t) p (q e)
  rw [dist_symm H g (q t) p] at d
  linarith [chord_le_dist H hg (q t) (q e),hcenter t ht,hcenter e he]

omit [Fintype V] [DecidableEq V] in
private lemma edge_le {H : DegreeHeight K} {x : V → Pt K} {t : Finset V} (h3 : t.card = 3)
    {M : ℝ} (hM : ∀i∈t,∀j∈t,H.h (chord (x i) (x j)) ≤ M) : edgeHeight H x t ≤ 9*M := by
  have hs := sum_le_sum (s:=t) (fun i hi ↦ sum_le_sum (hM i hi))
  simpa only [edgeHeight,sum_const,nsmul_eq_mul,h3,Nat.cast_ofNat,←mul_assoc,show (3:ℝ)*3=9 by norm_num] using hs

/-- A reverse Markov estimate with explicit membership certificates: the retained whole
edges have at least one high squared chord (not necessarily all three). -/
theorem high_chords {H : DegreeHeight K} {x : V → Pt K} {Γ : Set K} {R : ℝ}
    (h : Charted H x Γ R univ) (T : Finset (Finset V)) (h3 : ∀t∈T,t.card=3) {E : ℝ}
    (he : 0≤E) (hm : T.card*E ≤ ∑ t∈T,edgeHeight H x t) :
    ∃ J ⊆ T, (T.card:ℝ)*E ≤ 36*R*J.card ∧
      ∀t∈J,∃i∈t,∃j∈t, E/18 < H.h (chord (x i) (x j)) := by
  classical
  let J := T.filter fun t ↦ ∃i∈t,∃j∈t, E/18 < H.h (chord (x i) (x j))
  have hJ : J ⊆ T := filter_subset _ _
  refine ⟨J,hJ,?_,fun t ht ↦ (mem_filter.mp ht).2⟩
  obtain ⟨p,g,_,hg,hs⟩ := h
  have hall (i j : V) : H.h (chord (x i) (x j)) ≤ 2*R := by
    have d := dist_triangle H g (x i) p (x j)
    rw [dist_symm H g (x i) p] at d
    linarith [chord_le_dist H hg (x i) (x j),hs i (mem_univ _),hs j (mem_univ _)]
  have hbig := sum_le_sum (s:=J) fun t ht ↦ edge_le (h3 t (hJ ht)) (fun i _ j _ ↦ hall i j)
  have hsmall := sum_le_sum (s:=T\J) fun t ht ↦ edge_le (h3 t (mem_sdiff.mp ht).1) (M:=E/18)
    (fun i hi j hj ↦ le_of_not_gt fun hh ↦ (mem_sdiff.mp ht).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp ht).1,i,hi,j,hj,hh⟩))
  rw [←sum_sdiff hJ] at hm
  simp only [sum_const,nsmul_eq_mul] at hbig hsmall
  have c : ((T\J).card:ℝ) ≤ T.card := by exact_mod_cast card_le_card (sdiff_subset : T\J ⊆ T)
  nlinarith only [hm,hbig,hsmall,mul_le_mul_of_nonneg_right c he]

/-- Intrinsic scale on the preselected core in its original pinned realization. `C,N`
depend only on the quadratic density parameter. A single center-pair of positive chord
height suffices for `E>0`; if it has height at least one, necessarily `C*E≥1`.
There is no phase/field-stability or upper genus assumption. -/
theorem pinned_intrinsic_scale (d : ℕ) (hd : 0<d) : ∃ N : ℕ, ∃ C : ℝ, 0<C ∧
    ∀ {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    (H : DegreeHeight K) (x : V→Pt K) (T : Finset (Finset V)) (q : Finset V→Pt K),
    N≤Fintype.card V → Fintype.card V^2 ≤ d*T.card → Pocket T → Linear T →
    Function.Injective (fun i ↦ (x i).1) → Function.Injective (fun i ↦ (x i).2) →
    Set.InjOn (fun t ↦ (q t).2) T → (∀t∈T,t.card=3) → (∀t∈T,∀i∈t,unit (x i) (q t)) →
    (∃r, x r = (0,0)) → (∃t∈T,∃i∈t,(x i).1-(q t).1=1) →
    (∃t∈T, ∃s∈T, 0<H.h (chord (q t) (q s))) →
    ∃ E : ℝ, 0<E ∧ E*T.card = ∑t∈T,edgeHeight H x t ∧
      (∀ i, pointHeight H (x i) ≤ C*E) ∧ (∀t∈T,pointHeight H (q t) ≤ C*E) ∧
      (∀t∈T,∀s∈T,H.h (chord (q t) (q s)) ≤ C*E) ∧
      ∃ J ⊆ T, (T.card:ℝ) ≤ C*J.card ∧ ∀t∈J,∃i∈t,∃j∈t,E/18 < H.h (chord (x i) (x j)) := by
  classical
  obtain ⟨N,B,hB⟩ := robust_normalize d hd
  let A := max B 1
  have hA : (0:ℝ) < A := (zero_lt_one).trans_le (le_max_right _ _)
  refine ⟨N,36*A,by positivity,?_⟩
  intro K V _ _ _ H x T q hn hden hp hl hz hw hqw h3 hu ⟨root,hr⟩ ⟨t₀,ht₀,a,ha,hpin⟩
    ⟨t,ht,s,hs,hgap⟩
  let E := (∑e∈T,edgeHeight H x e) / T.card
  have positive : (T.card:ℝ) > 0 := by exact_mod_cast card_pos.mpr ⟨t,ht⟩
  have hsum : E*T.card = ∑e∈T,edgeHeight H x e := div_mul_cancel₀ _ positive.ne'
  have hm : T.card*E = ∑e∈T,edgeHeight H x e := (mul_comm _ _).trans hsum
  have he : 0≤E := div_nonneg (sum_nonneg fun e _ ↦ edgeHeight_nonneg H x e) positive.le
  have hc := hB H x Set.univ T q hn hden hp hl hz hw hqw h3 (fun e h i hi ↦ ⟨hu e h i hi,by trivial⟩) he hm.ge
  have hc' := hc.mono Subset.rfl (mul_le_mul_of_nonneg_right (le_max_left B 1) he)
  change Charted H x Set.univ (A*E) univ at hc'
  obtain ⟨hdx,hdq,hdc⟩ := pinned_bounds hc' T q hw h3 hu root hr ht₀ ha hpin
  have he' : 0<E := by
    by_contra! hn
    have he0 := le_antisymm hn he
    have hh := hdc t ht s hs
    simp [he0] at hh
    linarith
  have hA' : 0 ≤ A*E := mul_nonneg hA.le he
  obtain ⟨J,hJ,mass,high⟩ := high_chords hc' T h3 he hm.le
  have ratio : (T.card:ℝ) ≤ (36*A)*J.card := by
    apply le_of_mul_le_mul_right _ he'
    nlinarith only [mass]
  exact ⟨E,he',hsum,fun i ↦ by linarith [hdx i],fun e h ↦ by linarith [hdq e h],
    fun e h f hf ↦ by linarith [hdc e h f hf],J,hJ,ratio,high⟩

end Erdos104.HeightFrame
