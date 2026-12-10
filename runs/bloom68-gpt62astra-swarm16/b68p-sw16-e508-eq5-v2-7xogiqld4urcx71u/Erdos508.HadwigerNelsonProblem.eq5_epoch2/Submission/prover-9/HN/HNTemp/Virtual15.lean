import Submission.HN.HNTemp.RibbonBase
import Submission.HN.HNTemp.LocalHue15
import Submission.HN.HNTemp.BinaryEnd15

/-! Uniform approach by curves in the triangle locus and transfer of strict
crossings into exact unit edges. The limiting arcs need not lie in the domain. -/
namespace HN15
open Set Filter MeasureTheory HNRibbon
open scoped Topology

lemma preconnected_subcover {A : Set ℂ} {H : Fin 3 → Set ℂ} (hd : Pairwise (fun i j ↦ Disjoint (H i) (H j)))
    (ho : ∀ i, IsOpen (H i)) (hc : IsPreconnected A) (hA : A.Nonempty) (hU : A ⊆ ⋃ i, H i) :
    ∃ i, A ⊆ H i := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hU ha)
  refine ⟨i, IsPreconnected.subset_left_of_subset_union (ho i) (v := ⋃ j : {j // j ≠ i}, H j.val)
    (isOpen_iUnion fun j ↦ ho j.val) (disjoint_iUnion_right.mpr (fun j ↦ hd j.property.symm)) ?_ ⟨a,ha,hi⟩ hc⟩
  intro p hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hU hp)
  by_cases e : j = i
  · exact Or.inl (e ▸ hj)
  · exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)

/-- Each compact-interval approximant gets one hue by connectedness.
A finite-intersection argument yields a hue working on every compact interval
and at every error tolerance. -/
theorem virtual_hue_of_cover {c : ℂ → Fin 3} {E B : Set ℂ} {lo hi : ℝ} {Z : ℝ → ℂ}
    (hcov : B ⊆ ⋃ i, hueOpen c E i) (hZ : ArcsNear B lo hi Z) :
    ∃ i, ArcsNear (hueOpen c E i) lo hi Z := by
  classical
  by_contra! hh
  unfold ArcsNear at hh
  push Not at hh
  choose u v hlu huv hvh ε hε hbad using hh
  let L := Finset.univ.inf' Finset.univ_nonempty u
  let U := Finset.univ.sup' Finset.univ_nonempty v
  let δ := Finset.univ.inf' Finset.univ_nonempty ε
  have hLu (i : Fin 3) : L ≤ u i := Finset.inf'_le u (Finset.mem_univ i)
  have hvU (i : Fin 3) : v i ≤ U := Finset.le_sup' v (Finset.mem_univ i)
  have hL : lo < L := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hlu i
  have hH : U < hi := (Finset.sup'_lt_iff _).mpr fun i _ ↦ hvh i
  have hD : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hε i
  have hLH := ((hLu 0).trans (huv 0)).trans (hvU 0)
  obtain ⟨z,hzc,hz⟩ := hZ L U hL hLH hH δ hD
  obtain ⟨i,hi⟩ := preconnected_subcover (hueOpen_pairwise_disjoint c E) (isOpen_hueOpen c E)
    (isPreconnected_Icc.image z hzc) ((nonempty_Icc.mpr hLH).image z)
    (fun _ ⟨t,ht,he⟩ ↦ he ▸ hcov (hz t ht).1)
  have hsub := Icc_subset_Icc (hLu i) (hvU i)
  have hde : δ ≤ ε i := Finset.inf'_le ε (Finset.mem_univ i)
  have hb := hbad i z (hzc.mono hsub)
  obtain ⟨t,ht,hfail⟩ := hb
  have ht' := hsub ht
  exact (not_le.mpr ((hz t ht').2.trans_le hde)) (hfail (hi ⟨t,ht',rfl⟩))

/-- Strict straddling of distance one along an open-parameter limiting arc.
Parameters need not be in increasing order. -/
def Cross (p : ℂ) (lo hi : ℝ) (Z : ℝ → ℂ) : Prop :=
  ∃ a ∈ Ioo lo hi, ∃ b ∈ Ioo lo hi, dist p (Z a) < 1 ∧ 1 < dist p (Z b)

theorem isOpen_cross (lo hi : ℝ) (Z : ℝ → ℂ) : IsOpen {p | Cross p lo hi Z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨a,ha,b,hb,h1,h2⟩
  have hl : {q : ℂ | dist q (Z a) < 1} ∈ 𝓝 p :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds h1
  have hr : {q : ℂ | 1 < dist q (Z b)} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds h2
  exact mem_of_superset (inter_mem hl hr) (fun q hq ↦ ⟨a,ha,b,hb,hq.1,hq.2⟩)

lemma arc_mem_closure {B : Set ℂ} {lo hi t : ℝ} {Z : ℝ → ℂ} (hZ : ArcsNear B lo hi Z)
    (ht : t ∈ Ioo lo hi) : Z t ∈ closure B := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,_,hz⟩ := hZ t t ht.1 le_rfl ht.2 ε hε
  obtain ⟨hm,hd⟩ := hz t ⟨le_rfl,le_rfl⟩
  exact ⟨z t,hm,(dist_comm _ _).le.trans_lt hd⟩

theorem arc_unit_witness {B : Set ℂ} {lo hi : ℝ} {Z : ℝ → ℂ} (hZ : ArcsNear B lo hi Z)
    {p : ℂ} (h : Cross p lo hi Z) : ∃ w ∈ B, dist p w = 1 := by
  obtain ⟨a,ha,b,hb,har,hbr⟩ := h
  let δ := min (1-dist p (Z a)) (dist p (Z b)-1)
  have he : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨z,hzc,hz⟩ := hZ (min a b) (max a b) (lt_min ha.1 hb.1)
    ((min_le_left _ _).trans (le_max_left _ _)) (max_lt ha.2 hb.2) δ he
  have ha' : a ∈ Icc (min a b) (max a b) := ⟨min_le_left .., le_max_left ..⟩
  have hb' : b ∈ Icc (min a b) (max a b) := ⟨min_le_right .., le_max_right ..⟩
  have hl : dist p (z a) ≤ 1 := by
    linarith [dist_triangle_right p (z a) (Z a), (hz a ha').2.trans_le (min_le_left ..)]
  have hh : 1 ≤ dist p (z b) := by
    linarith [dist_triangle p (z b) (Z b), (hz b hb').2.trans_le (min_le_right ..)]
  obtain ⟨t,ht,heq⟩ := isPreconnected_Icc.intermediate_value ha' hb'
    (f := fun t ↦ dist p (z t)) ((continuous_const.dist continuous_id).continuousOn.comp hzc
      (mapsTo_univ _ _)) (show 1 ∈ Icc (dist p (z a)) (dist p (z b)) from ⟨hl,hh⟩)
  exact ⟨z t,(hz t ht).1,heq⟩

theorem avoids_virtual {c : ℂ → Fin 3} {E : Set ℂ} {i : Fin 3} (hc : UnitProperOn c E)
    {Z : ℝ → ℂ} {lo hi : ℝ} (hZ : ArcsNear (hueOpen c E i) lo hi Z)
    {p : ℂ} (h : Cross p lo hi Z) : AvoidsHueNear c E p i := by
  obtain ⟨w,hw,he⟩ := arc_unit_witness hZ h
  exact avoidsHueNear_of_dist_one hc hw he

theorem virtual_hues_ne {c : ℂ → Fin 3} {E : Set ℂ} (hc : UnitProperOn c E)
    {i j : Fin 3} {A B : ℝ → ℂ} {lo₁ hi₁ lo₂ hi₂ t : ℝ}
    (hA : ArcsNear (hueOpen c E i) lo₁ hi₁ A) (hB : ArcsNear (hueOpen c E j) lo₂ hi₂ B)
    (ht : t ∈ Ioo lo₁ hi₁) (h : Cross (A t) lo₂ hi₂ B) : i ≠ j := by
  rintro rfl
  obtain ⟨p,hp,hpA⟩ := mem_closure_iff.mp (arc_mem_closure hA ht) _ (isOpen_cross lo₂ hi₂ B) h
  exact (arc_unit_witness hB hp).elim fun w ⟨hw,he⟩ ↦ dist_ne_one_of_mem_hueOpen hc hpA hw he

theorem hue_subseq {ι : Type*} [Finite ι] (f : ℕ → ι) :
    ∃ i : ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = i := by
  obtain ⟨i,hi⟩ := Finite.exists_infinite_fiber f
  refine ⟨i, Nat.exists_strictMono_subsequence (P := fun m ↦ f m = i) (fun n ↦ ?_)⟩
  have hInf : (f ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi
  obtain ⟨m,hm,hgt⟩ := hInf.exists_gt n
  exact ⟨m,hgt,hm⟩

/-- Input from the local geometry at a single putative nontransporting gap
endpoint. `A n k` and `B n k` denote its rotated outer and inner arcs. -/
structure RibbonPacket (E : Set ℂ) (lo : ℝ) (hi : ℕ → ℝ) (A B : ℕ → Fin 6 → ℝ → ℂ) where
  outer (n k) : ArcsNear (TriLocus E) lo (hi n) (A n k)
  inner (n k) : ArcsNear (TriLocus E) lo (hi n) (B n k)
  oo (k) : ∀ᶠ n in atTop, ∀ᶠ m in atTop,
    (∃ t ∈ Ioo lo (hi n), Cross (A n k t) lo (hi m) (A m (k+1))) ∨
      ∃ t ∈ Ioo lo (hi m), Cross (A m (k+1) t) lo (hi n) (A n k)
  oi (k) : ∀ᶠ n in atTop, ∃ t ∈ Ioo lo (hi n), Cross (A n k t) lo (hi n) (B n (k+1))
  center (j : Fin 6) : ∃ p ∈ closure E, ∀ k : Fin 6, ∀ᶠ n in atTop,
    Cross p lo (hi n) (if k = j-1 ∨ k = j ∨ k = j+1 then A n k else B n k)
  tips : Fin 3 → ℂ
  tips_mem (j) : tips j ∈ E
  tips_unit : Pairwise fun a b ↦ dist (tips a) (tips b) = 1
  tip_cross (j : Fin 3) : let k : Fin 6 := ⟨2*j.val, by omega⟩
    ∀ᶠ n in atTop, Cross (tips j) lo (hi n) (A n k) ∨ Cross (tips j) lo (hi n) (B n k)

/-- Complete transfer of crossing inequalities and triangle-rigidity cover
to an impossibility of a three-coloring on the underlying open domain. -/
theorem RibbonPacket.false_of_cover {c : ℂ → Fin 3} {E : Set ℂ} {lo hi A B}
    (Z : RibbonPacket E lo hi A B) (hE : IsOpen E) (hc : UnitProperOn c E)
    (hcov : TriLocus E ⊆ ⋃ i, hueOpen c E i) : False := by
  classical
  choose u hu using fun n k ↦ virtual_hue_of_cover hcov (Z.outer n k)
  choose v hv using fun n k ↦ virtual_hue_of_cover hcov (Z.inner n k)
  obtain ⟨⟨o,i⟩, φ, hφ, hsel⟩ := hue_subseq (fun n ↦ (u n,v n))
  have hlim := hφ.tendsto_atTop
  have hO (n k) : ArcsNear (hueOpen c E (o k)) lo (hi (φ n)) (A (φ n) k) := by
    rw [← (show u (φ n) = o from congrArg Prod.fst (hsel n))]; exact hu _ _
  have hI (n k) : ArcsNear (hueOpen c E (i k)) lo (hi (φ n)) (B (φ n) k) := by
    rw [← (show v (φ n) = i from congrArg Prod.snd (hsel n))]; exact hv _ _
  have hoo (k) : o k ≠ o (k+1) := by
    obtain ⟨n,hn⟩ := (hlim.eventually (Z.oo k)).exists
    obtain ⟨m,⟨t,ht,htc⟩|⟨t,ht,htc⟩⟩ := (hlim.eventually hn).exists
    · exact virtual_hues_ne hc (hO n k) (hO m (k+1)) ht htc
    · exact (virtual_hues_ne hc (hO m (k+1)) (hO n k) ht htc).symm
  have hoi (k) : o k ≠ i (k+1) := by
    obtain ⟨n,t,ht,htc⟩ := (hlim.eventually (Z.oi k)).exists
    exact virtual_hues_ne hc (hO n k) (hI n (k+1)) ht htc
  let front (j k : Fin 6) := k = j-1 ∨ k = j ∨ k = j+1
  have hcenter (j : Fin 6) : ∃ K : Fin 3, ∀ k : Fin 6, K ≠ (if front j k then o k else i k) := by
    obtain ⟨p,hp,ht⟩ := Z.center j
    apply exists_color_of_finite_avoidsHueNear hE hp
    intro k
    obtain ⟨n,hn⟩ := (hlim.eventually (ht k)).exists
    by_cases h : front j k
    · change k = j-1 ∨ k = j ∨ k = j+1 at h
      rw [if_pos h] at hn ⊢
      exact avoids_virtual hc (hO n k) hn
    · change ¬(k = j-1 ∨ k = j ∨ k = j+1) at h
      rw [if_neg h] at hn ⊢
      exact avoids_virtual hc (hI n k) hn
  choose K hK using hcenter
  let C : Chambers := ⟨o, i, K, hoo, hoi, fun j k h ↦ by simpa only [front,if_pos h] using hK j k,
    fun j k h ↦ by simpa only [front,if_neg h] using hK j k⟩
  apply false_of_triangle_avoidsHueNear hc hE Z.tips_mem Z.tips_unit (k := o 0)
  intro j
  let k : Fin 6 := ⟨2*j.val,by omega⟩
  have h0 : o k = o 0 := by
    change C.O k = C.O 0
    have h2 := C.O_alt 0; have h4 := C.O_alt 2
    fin_cases j <;> first | rfl | exact h2.symm | exact (h2.trans h4).symm
  rw [← h0]
  obtain ⟨n,hn⟩ := (hlim.eventually (Z.tip_cross j)).exists
  obtain h|h := hn
  · exact avoids_virtual hc (hO n k) h
  · have hi0 : i k = o k := C.I_eq_O k
    rw [←hi0]
    exact avoids_virtual hc (hI n k) h

#print axioms RibbonPacket.false_of_cover

#print axioms virtual_hue_of_cover
#print axioms virtual_hues_ne
end HN15
