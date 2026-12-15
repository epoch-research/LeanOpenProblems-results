import Submission.GCore

/-! # Maximal extensions and thinning regular plane covers -/

namespace Erdos508.Geom.Cover
open Set Metric Filter Topology
open scoped Pointwise

/- ## Extending one colour -/

private lemma extend_avoid {A B : Set ℂ} (ho : IsOpen B)
    (h : ∀ x ∈ A, ∀ y ∈ B, dist x y ≠ 1) :
    ∀ x ∈ closure A, ∀ y ∈ B, dist x y ≠ 1 := by
  intro x hx y hy d
  have t : ContinuousAt (fun z : ℂ => y - x + z) x := by fun_prop
  have u := t.eventually (ho.eventually_mem (by simpa using hy : y-x+x ∈ B))
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually u).exists
  exact h z hz _ hz' (by simpa [dist_eq_norm_sub] using d)

private lemma enlarge (A : Set ℂ) (ho : IsOpen A)
    (ha : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) :
    ∃ B : Set ℂ, A ⊆ B ∧ B = closure (interior B) ∧ IsClosed B ∧
      (∀ x ∈ B, ∀ y ∈ interior B, dist x y ≠ 1) ∧
      ∀ x, x ∈ interior B ↔ ¬∃ y ∈ B, dist x y = 1 := by
  let S : Set (Set ℂ) := {U | IsOpen U ∧ ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1}
  have ub : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ U ∈ S, ∀ s ∈ c, s ⊆ U := by
    intro c hc ht _
    refine ⟨⋃₀ c, ⟨isOpen_sUnion fun s hs => (hc hs).1, ?_⟩, fun _ hs => subset_sUnion_of_mem hs⟩
    intro x hx y hy
    obtain ⟨s,hs,hx⟩ := mem_sUnion.mp hx
    obtain ⟨t,ht',hy⟩ := mem_sUnion.mp hy
    obtain ⟨u,hu,su,tu⟩ := ht.directedOn s hs t ht'
    exact (hc hu).2 x (su hx) y (tu hy)
  obtain ⟨U,AU,hm⟩ := zorn_subset_nonempty S ub A ⟨ho,ha⟩
  have hU : IsOpen U := hm.1.1
  have hB := extend_avoid hU hm.1.2
  have hav : ∀ x ∈ closure U, ∀ y ∈ interior (closure U), dist x y ≠ 1 := by
    intro x hx y hy
    apply extend_avoid isOpen_interior _ x hx y hy
    intro a ha b hb
    rw [dist_comm]
    exact hB b (interior_subset hb) a ha
  have sub : U ⊆ interior (closure U) := interior_maximal subset_closure hU
  refine ⟨closure U, AU.trans subset_closure, le_antisymm (closure_mono sub)
    (closure_minimal interior_subset isClosed_closure), isClosed_closure, hav, fun x => ⟨?_,?_⟩⟩
  · rintro hx ⟨y,hy,d⟩
    exact hav y hy x hx ((dist_comm _ _).trans d)
  · intro hx
    let V := closure U + sphere (0 : ℂ) 1
    have hV : IsClosed V := isClosed_closure.add_right_of_isCompact (isCompact_sphere _ _)
    have hxV : x ∈ Vᶜ := by
      intro h
      obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp h
      exact hx ⟨y,hy,by simpa [dist_eq_norm_sub] using mem_sphere_zero_iff_norm.mp hz⟩
    let W := Vᶜ ∩ ball x (1/2)
    have hw : ∀ a ∈ W, ∀ b ∈ U, dist a b ≠ 1 := by
      intro a ha b hb d
      exact ha.1 (Set.mem_add.mpr ⟨b,subset_closure hb,a-b,
        mem_sphere_zero_iff_norm.mpr (by rwa [dist_eq_norm_sub] at d), by abel⟩)
    have huge : U ∪ W ∈ S := by
      refine ⟨hU.union (hV.isOpen_compl.inter isOpen_ball), ?_⟩
      rintro a (ha|ha) b (hb|hb)
      · exact hm.1.2 a ha b hb
      · rw [dist_comm]; exact hw b hb a ha
      · exact hw a ha b hb
      · have ha' := mem_ball.mp ha.2
        have hb' := mem_ball.mp hb.2
        linarith [dist_triangle a x b, dist_comm b x]
    apply sub
    rw [hm.eq_of_le huge subset_union_left]
    exact Or.inr ⟨hxV, mem_ball_self (by norm_num)⟩

theorem maximal_exists (C : Cover) : ∃ M : Cover, M.Maximal := by
  have h i := enlarge (interior (C.Q i)) isOpen_interior
    (fun x hx y hy => C.avoid i x y (interior_subset hx) hy)
  choose Q hsub hreg hcl hav hmax using h
  refine ⟨⟨Q,hcl,hreg,?_,fun i x y hx hy => hav i x hx y hy⟩, hmax⟩
  intro x
  obtain ⟨i,hi⟩ := C.cover x
  rw [C.reg] at hi
  exact ⟨i,closure_minimal (hsub i) (hcl i) hi⟩

/- ## Thinning the hard locus -/

private lemma separate_leaders (H : Set ℂ) (hc : IsClosed H) (d : ℂ → Hue)
    (hd : ∀ x ∈ H, ∀ᶠ y in 𝓝 x, y ∈ H → d y = d x) :
    ∃ W : Hue → Set ℂ, (∀ i, IsOpen (W i)) ∧ (∀ x ∈ H, x ∈ W (d x)) ∧
      ∀ x i j, x ∈ W i → x ∈ W j → i = j := by
  let A (i : Hue) := {x | x ∈ H ∧ d x = i}
  let B (i : Hue) := {x | ∀ᶠ y in 𝓝 x, y ∈ H → d y = i}
  have cA (i) : IsClosed (A i) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases h : x ∈ H
    · filter_upwards [hd x h] with y hy he
      exact hx ⟨h,(hy he.1).symm.trans he.2⟩
    · filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy he
      exact hy he.1
  have ab i : A i ⊆ B i := by
    rintro x ⟨hx,rfl⟩
    exact hd x hx
  choose U ho hs ht using fun i =>
    normal_exists_closure_subset (cA i) isOpen_setOfPred_eventually_nhds (ab i)
  let W (i : Hue) := {x | x ∈ U i ∧ ∀ j, j ≠ i → x ∉ closure (U j)}
  refine ⟨W, fun i => ?_, ?_, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have ha : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → y ∉ closure (U j) := by
      apply eventually_all.mpr
      intro j
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => (h hj).elim
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hx.2 j hj)] with y hy _
      exact hy
    filter_upwards [(ho i).mem_nhds hx.1,ha] with y hy hy'
    exact ⟨hy,hy'⟩
  · intro x hx
    refine ⟨hs _ ⟨hx,rfl⟩, fun j hj h => ?_⟩
    have e : ∀ᶠ y in 𝓝 x, y ∈ H → d y = j := ht j h
    exact hj (e.self_of_nhds hx).symm
  · intro x i j hi hj
    exact by_contra fun h => hj.2 i h (subset_closure hi.1)

private lemma free_iff (C : Cover) (m : C.Maximal) (x : ℂ) :
    ¬C.Hard x ↔ ∃ i, x ∈ interior (C.Q i) := by
  unfold Hard
  push Not
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,(m i x).mpr fun ⟨y,hy,d⟩ => hi y hy d⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,C.mem.mpr (interior_subset hi),fun y hy d => (m i x).mp hi ⟨y,hy,d⟩⟩

private lemma prune (C : Cover) (m : C.Maximal)
    (h4 : ∀ p, C.Hard p → (C.L p).ncard ≤ 4)
    (d : ℂ → Hue) (h : ∀ p, C.Hard p → 4 ≤ (C.L p).ncard →
      (∀ᶠ y in 𝓝 p, C.Hard y → 4 ≤ (C.L y).ncard → d y = d p) ∧
      ∃ a ∈ C.L p, a ≠ d p ∧ (∀ᶠ z in 𝓝 p, z ∈ C.Q a → z ∈ C.Q (d p))) :
    ∃ F : Hue → Set ℂ, (∀ i, IsClosed (F i)) ∧ (∀ i, F i ⊆ C.Q i) ∧
      (∀ x, ∃ i, x ∈ F i) ∧ ∀ x, (∃ i, x ∈ interior (F i)) ∨ {i | x ∈ F i}.ncard ≤ 3 := by
  let H := {p | C.Hard p ∧ 4 ≤ (C.L p).ncard}
  have hc : IsClosed H := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases e : C.Hard x
    · filter_upwards [C.upper x] with y hy he
      exact hx ⟨e,he.2.trans (ncard_le_ncard hy)⟩
    obtain ⟨i,hi⟩ := (free_iff C m x).mp e
    filter_upwards [isOpen_interior.mem_nhds hi] with y hy he
    exact (free_iff C m y).mpr ⟨i,hy⟩ he.1
  obtain ⟨W,wo,ws,wd⟩ := separate_leaders H hc d (fun x hx => by
    filter_upwards [(h x hx.1 hx.2).1] with y hy he
    exact hy he.1 he.2)
  let V (i : Hue) := {x | (∀ᶠ y in 𝓝 x, y ∈ H → i ∈ C.L y) ∧
    ∃ j, i ≠ j ∧ x ∈ W j ∧ (∀ᶠ y in 𝓝 x, y ∈ C.Q i → y ∈ C.Q j)}
  have vo (i) : IsOpen (V i) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hL,j,ne,hj,localSub⟩
    filter_upwards [eventually_eventually_nhds.mpr hL, (wo j).mem_nhds hj,
      eventually_eventually_nhds.mpr localSub] with y hy hyj sub
    exact ⟨hy,j,ne,hyj,sub⟩
  have vs : H ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi,ne,sub⟩ := (h x hx.1 hx.2).2
    refine mem_iUnion.mpr ⟨i,?_,d x,ne,ws x hx,sub⟩
    filter_upwards [C.upper x] with y hy he
    rw [eq_of_subset_of_ncard_le hy ((h4 x hx.1).trans he.2)]
    exact hi
  -- Shrink before deleting, so at a boundary of a deletion patch the leader
  -- still inherits the whole germ of the deleted colour.
  obtain ⟨v,vs',op,cl⟩ := exists_subset_iUnion_closure_subset hc vo
    (fun _ _ => toFinite _) vs
  let F i := C.Q i \ v i
  have save (x : ℂ) (i : Hue) : ∃ j, ∀ᶠ y in 𝓝 x, y ∈ C.Q i → y ∈ F j := by
    by_cases hx : x ∈ closure (v i)
    · obtain ⟨_,j,_,hj,sub⟩ := cl i hx
      refine ⟨j,?_⟩
      filter_upwards [(wo j).mem_nhds hj,sub] with y hy hsub hi
      refine ⟨hsub hi, fun he => ?_⟩
      obtain ⟨_,k,ne,hk,_⟩ := cl j (subset_closure he)
      exact ne (wd y j k hy hk)
    · refine ⟨i,?_⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy hi
      exact ⟨hi, fun he => hy (subset_closure he)⟩
  refine ⟨F,fun i => (C.closed i).sdiff (op i),fun _ => sdiff_subset,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := C.cover x
    obtain ⟨j,hj⟩ := save x i
    exact ⟨j,hj.self_of_nhds hi⟩
  · intro x
    by_cases hx : C.Hard x
    · right
      have le : {i | x ∈ F i} ⊆ C.L x := fun _ hi => hi.1
      by_cases high : 4 ≤ (C.L x).ncard
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (vs' (show x ∈ H from ⟨hx,high⟩))
        have e : ∀ᶠ y in 𝓝 x, y ∈ H → i ∈ C.L y := (cl i (subset_closure hi)).1
        have lt := ncard_lt_ncard (show {i | x ∈ F i} ⊂ C.L x from
          ⟨le,fun ge => (ge (e.self_of_nhds ⟨hx,high⟩)).2 hi⟩)
        have := h4 x hx
        omega
      · have := ncard_le_ncard le
        omega
    · left
      obtain ⟨i,hi⟩ := (free_iff C m x).mp hx
      obtain ⟨j,hj⟩ := save x i
      refine ⟨j,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [hj, mem_interior_iff_mem_nhds.mp hi] with y h₁ h₂
      exact h₁ h₂

/- ## Generic weights on the free region

If four scores `f i x / t i` coincide at a positive value, the vector of weights
`t` has just four real parameters: the point `x`, the reciprocal common score,
and one unrestricted weight. Such vectors cannot fill an open set in dimension 5. -/

private lemma param_lip (f : Hue → ℂ → ℝ) (hf : ∀ i, LipschitzWith 1 (f i)) (b : Hue) :
    LocallyLipschitz (fun p : ℂ × ℝ × ℝ => fun i : Hue =>
      if i = b then p.2.2 else f i p.1 * p.2.1) := by
  intro z
  let g (p : ℂ × ℝ × ℝ) : Hue → ℝ := fun i => f i p.1
  have gc : Continuous g := continuous_pi fun i => (hf i).continuous.comp continuous_fst
  let B := ‖g z‖ + |z.2.1| + 1
  have hb : 0 < B := by unfold B; positivity
  let U := {p : ℂ × ℝ × ℝ | ‖g p‖ < B} ∩ {p | |p.2.1| < B}
  have hu : U ∈ 𝓝 z := by
    apply ((isOpen_lt gc.norm continuous_const).inter
      (isOpen_lt ((continuous_fst.comp continuous_snd).abs) continuous_const)).mem_nhds
    constructor
    · exact show ‖g z‖ < B by unfold B; linarith [abs_nonneg z.2.1]
    · exact show |z.2.1| < B by unfold B; linarith [norm_nonneg (g z)]
  refine ⟨⟨B+B+1,by positivity⟩,U,hu,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  refine (dist_pi_le_iff (r := (B+B+1)*dist p q) (by positivity)).mpr ?_
  intro i
  have hx : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq (x := p)]; exact le_max_right _ _
  rw [Prod.dist_eq] at hy
  have hu' := (le_max_left _ _).trans hy
  have hv' := (le_max_right _ _).trans hy
  change dist (if i = b then p.2.2 else f i p.1 * p.2.1)
      (if i = b then q.2.2 else f i q.1 * q.2.1) ≤ (B+B+1)*dist p q
  by_cases e : i = b
  · rw [if_pos e,if_pos e]
    exact hv'.trans (le_mul_of_one_le_left dist_nonneg (by linarith))
  rw [if_neg e,if_neg e]
  have h1 : |f i p.1| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (g p) i).trans (le_of_lt hp.1)
  have h2 : |q.2.1| ≤ B := le_of_lt hq.2
  have h3 : dist (f i p.1) (f i q.1) ≤ dist p q := by
    apply le_trans _ hx
    simpa using (hf i).dist_le_mul p.1 q.1
  calc
    _ ≤ dist (f i p.1 * p.2.1) (f i p.1 * q.2.1) +
        dist (f i p.1 * q.2.1) (f i q.1 * q.2.1) := dist_triangle _ _ _
    _ = |f i p.1| * dist p.2.1 q.2.1 + dist (f i p.1) (f i q.1) * |q.2.1| := by
      rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,← mul_sub,← sub_mul,abs_mul,abs_mul]
    _ ≤ B * dist p q + dist p q * B := by gcongr
    _ ≤ _ := by linarith [dist_nonneg (x := p) (y := q)]

private lemma generic_weights (f : Hue → ℂ → ℝ) (hf : ∀ i, LipschitzWith 1 (f i)) :
    ∃ t : Hue → ℝ, (∀ i, 0 < t i) ∧ ∀ (x : ℂ) (r : ℝ) (s : Set Hue),
      (∀ i ∈ s, t i = f i x * r) → s.ncard ≤ 3 := by
  let P (b : Hue) (p : ℂ × ℝ × ℝ) (i : Hue) := if i = b then p.2.2 else f i p.1 * p.2.1
  have hd : Dense (⋃ b, range (P b))ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le (fun b => dimH_range_le_of_locally_lipschitzOn
      (f := P b) (param_lip f hf b))) ?_
    rw [Real.dimH_univ_eq_finrank]
    norm_num [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,
      Complex.finrank_real_complex,Hue]
  have ho : IsOpen {t : Hue → ℝ | ∀ i, 0 < t i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨t,ht,ht'⟩ := hd.exists_mem_open ho ⟨fun _ => 1,fun _ => zero_lt_one⟩
  refine ⟨t,ht',?_⟩
  intro x r s hs
  by_contra! h
  have small : sᶜ.ncard ≤ 1 := by
    rw [ncard_compl,show Nat.card Hue = 5 by simp [Hue]]
    omega
  obtain ⟨b,hb⟩ : ∃ b : Hue, ∀ i, i ≠ b → i ∈ s := by
    by_cases hn : sᶜ.Nonempty
    · obtain ⟨b,hb⟩ := hn
      exact ⟨b,fun i hi => by_contra fun he => hi ((ncard_le_one_iff (toFinite _)).mp small he hb)⟩
    · exact ⟨0,fun i _ => by_contra fun he => hn ⟨i,he⟩⟩
  apply ht
  refine mem_iUnion.mpr ⟨b,(x,r,t b),?_⟩
  funext i
  by_cases e : i = b
  · simp [P,e]
  · simpa [P,e] using (hs i (hb i e)).symm

private lemma free_refinement (C : Cover) (F : Hue → Set ℂ) (fc : ∀ i, IsClosed (F i))
    (fs : ∀ i, F i ⊆ C.Q i) (fv : ∀ x, ∃ i, x ∈ F i)
    (fh : ∀ x, (∃ i, x ∈ interior (F i)) ∨ {i | x ∈ F i}.ncard ≤ 3) :
    ∃ G : Hue → Set ℂ, (∀ i, IsClosed (G i)) ∧ (∀ i, G i ⊆ C.Q i) ∧
      (∀ x, ∃ i, x ∈ G i) ∧ ∀ x, {i | x ∈ G i}.ncard ≤ 3 := by
  have ne (i) : (F i)ᶜ.Nonempty := by
    apply nonempty_compl.mpr
    intro hu
    have he : univ ⊆ C.Q i := hu ▸ fs i
    exact C.avoid i 0 1 (he (mem_univ _)) (interior_maximal he isOpen_univ (mem_univ _))
      (by simp)
  let f (i : Hue) (x : ℂ) := infDist x (F i)ᶜ
  have hf (i) : LipschitzWith 1 (f i) := lipschitz_infDist_pt _
  obtain ⟨t,ht,no_ties⟩ := generic_weights f hf
  let g (i : Hue) (x : ℂ) := f i x / t i
  have gc (i) : Continuous (g i) := (hf i).continuous.div_const _
  let G i := F i ∩ {x | ∀ j, g j x ≤ g i x}
  have gv (x) : ∃ i, x ∈ G i := by
    obtain ⟨i,hi,hm⟩ := exists_max_image {i | x ∈ F i} (fun i => g i x) (toFinite _) (fv x)
    refine ⟨i,hi,fun j => ?_⟩
    by_cases hj : x ∈ F j
    · exact hm j hj
    change infDist x (F j)ᶜ / t j ≤ infDist x (F i)ᶜ / t i
    rw [infDist_zero_of_mem (show x ∈ (F j)ᶜ from hj),zero_div]
    exact div_nonneg infDist_nonneg (ht i).le
  refine ⟨G,?_,fun i => inter_subset_left.trans (fs i),gv,?_⟩
  · intro i
    apply (fc i).inter
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (gc j) (gc i)
  intro x
  rcases fh x with ⟨a,ha⟩ | h
  · have pos : 0 < g a x := by
      apply div_pos _ (ht a)
      apply (infDist_pos_iff_notMem_closure (ne a)).mp
      simpa only [closure_compl,mem_compl_iff,not_not] using ha
    obtain ⟨b,hb⟩ := gv x
    have hmax := pos.trans_le (hb.2 a)
    apply no_ties x (g b x)⁻¹
    intro i hi
    have eq : f i x / t i = g b x := le_antisymm (hb.2 i) (hi.2 b)
    rw [← div_eq_mul_inv,eq_div_iff hmax.ne',mul_comm]
    exact ((div_eq_iff (ht i).ne').mp eq).symm
  · exact (ncard_le_ncard (show {i | x ∈ G i} ⊆ {i | x ∈ F i} from fun _ hi => hi.1)).trans h

private lemma regularize_thin (C : Cover) (G : Hue → Set ℂ) (hc : ∀ i, IsClosed (G i))
    (hs : ∀ i, G i ⊆ C.Q i) (hv : ∀ x, ∃ i, x ∈ G i)
    (ht : ∀ x, {i | x ∈ G i}.ncard ≤ 3) : ∃ D : Cover, D.Thin := by
  let R (i) := closure (interior (G i))
  have sub i : R i ⊆ G i := closure_minimal interior_subset (hc i)
  have reg i : R i = closure (interior (R i)) :=
    le_antisymm (closure_mono (interior_maximal subset_closure isOpen_interior))
      (closure_minimal interior_subset isClosed_closure)
  have cover (x) : ∃ i, x ∈ R i := by
    have hu : ⋃ i, G i = univ := eq_univ_iff_forall.mpr fun y => mem_iUnion.mpr (hv y)
    have hd := (dense_iUnion_interior_of_closed hc hu).closure_eq
    rw [closure_iUnion_of_finite] at hd
    exact mem_iUnion.mp (eq_univ_iff_forall.mp hd x)
  have hav (i) (x y) (hx : x ∈ R i) (hy : y ∈ interior (R i)) : dist x y ≠ 1 :=
    C.avoid i x y (hs i (sub i hx)) (interior_mono ((sub i).trans (hs i)) hy)
  refine ⟨⟨R,fun _ => isClosed_closure,reg,cover,hav⟩, fun x => ?_⟩
  exact (ncard_le_ncard (show {i | x ∈ R i} ⊆ {i | x ∈ G i} from fun i hi => sub i hi)).trans (ht x)

/-- At hard points with at least four labels, assume the leader `d` can be chosen
locally constantly on that locus, and that at least one other label there is
locally redundant relative to `d`. -/
theorem thin_exists (C : Cover)
    (h : ∃ d : ℂ → Hue, ∀ p, C.Hard p → 4 ≤ (C.L p).ncard →
      (∀ᶠ y in 𝓝 p, C.Hard y → 4 ≤ (C.L y).ncard → d y = d p) ∧
      ∃ a ∈ C.L p, a ≠ d p ∧ (∀ᶠ z in 𝓝 p, z ∈ C.Q a → z ∈ C.Q (d p)))
    (h4 : ∀ p, C.Hard p → (C.L p).ncard ≤ 4)
    (m : C.Maximal) : ∃ D : Cover, D.Thin := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨F,fc,fs,fv,fh⟩ := prune C m h4 d hd
  obtain ⟨G,gc,gs,gv,gt⟩ := free_refinement C F fc fs fv fh
  exact regularize_thin C G gc gs gv gt

end Erdos508.Geom.Cover
