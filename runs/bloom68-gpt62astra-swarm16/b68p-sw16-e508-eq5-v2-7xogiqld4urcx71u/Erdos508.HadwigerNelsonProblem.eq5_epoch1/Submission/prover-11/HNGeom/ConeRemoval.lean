import Mathlib

/-! In the plane, a relatively closed overlap of two regular closed pieces whose
fibers of one projection are cross-singletons does not disconnect open domains. -/
namespace HNCones
open Set Filter
open scoped Topology

/-- Removability for connected open subsets of a chart. -/
def RemovableIn {X : Type*} [TopologicalSpace X] (U E : Set X) : Prop :=
  ∀ (W : Set X), W ⊆ U → IsOpen W → IsPreconnected W → IsPreconnected (W \ E)

lemma RemovableIn.mono {X : Type*} [TopologicalSpace X] {U V E : Set X}
    (h : RemovableIn U E) (hV : V ⊆ U) : RemovableIn V E :=
  fun W hWV ho hc => h W (hWV.trans hV) ho hc

lemma RemovableIn.union {X : Type*} [TopologicalSpace X] {U A B : Set X}
    (ha : RemovableIn U A) (hb : RemovableIn U B) (hc : IsClosed A) : RemovableIn U (A ∪ B) := by
  intro W hW ho hp
  rw [← sdiff_sdiff]
  exact hb _ (sdiff_subset.trans hW) (ho.sdiff hc) (ha _ hW ho hp)

/-- A local rectangular-passage criterion. For every point of a connected open set,
a neighborhood, with the defect removed, lies in a single connected piece. -/
private theorem removal_of_neighborhoods {X : Type*} [TopologicalSpace X] {W E : Set X}
    (hp : IsPreconnected W) (hd : W ⊆ closure (W \ E))
    (hlocal : ∀ x ∈ W, ∃ s ∈ 𝓝 x, ∃ K ⊆ W \ E, IsPreconnected K ∧ s \ E ⊆ K) :
    IsPreconnected (W \ E) := by
  intro U V hU hV hcov h1 h2
  by_contra hn
  let A := (W \ E) ∩ U
  let B := (W \ E) ∩ V
  have hc : W ⊆ closure A ∪ closure B := by
    rw [← closure_union]
    apply hd.trans (closure_mono _)
    intro y hy
    exact (hcov hy).elim (fun h => Or.inl ⟨hy,h⟩) (fun h => Or.inr ⟨hy,h⟩)
  obtain ⟨x, hx, hxA, hxB⟩ := isPreconnected_closed_iff.mp hp _ _ isClosed_closure
    isClosed_closure hc (h1.imp fun x h => ⟨h.1.1,subset_closure h⟩)
    (h2.imp fun x h => ⟨h.1.1,subset_closure h⟩)
  obtain ⟨s, hxs, K, hKW, hK, hsK⟩ := hlocal x hx
  obtain ⟨p, hps, hpA⟩ := mem_closure_iff_nhds.mp hxA s hxs
  obtain ⟨q, hqs, hqB⟩ := mem_closure_iff_nhds.mp hxB s hxs
  obtain ⟨z, hzK, hzU, hzV⟩ := hK _ _ hU hV (hKW.trans hcov)
    ⟨p,hsK ⟨hps,hpA.1.2⟩,hpA.2⟩ ⟨q,hsK ⟨hqs,hqB.1.2⟩,hqB.2⟩
  exact hn ⟨z,hKW hzK,hzU,hzV⟩

private abbrev P := ℝ × ℝ

private theorem frame {l r b t c : ℝ} {E : Set P} (hc : c ∈ Icc l r) (hbt : b ≤ t)
    (htop : ∀ x ∈ Icc l r, (x,t) ∉ E) (hbot : ∀ x ∈ Icc l r, (x,b) ∉ E)
    (hgap : ∀ y ∈ Icc b t, (c,y) ∉ E)
    (hfib : ∀ x ∈ Icc l r, ∀ a ∈ Icc b t, ∀ d ∈ Icc b t,
        (x,a) ∈ E → (x,d) ∈ E → a = d) :
    IsPreconnected (Icc l r ×ˢ Icc b t \ E) := by
  let R : Set P := Icc l r ×ˢ Icc b t \ E
  let L : Set P := Icc l r ×ˢ {b}
  let H : Set P := Icc l r ×ˢ {t}
  let C : Set P := {c} ×ˢ Icc b t
  have hL : IsPreconnected L := isPreconnected_Icc.prod isPreconnected_singleton
  have hH : IsPreconnected H := isPreconnected_Icc.prod isPreconnected_singleton
  have hC : IsPreconnected C := isPreconnected_singleton.prod isPreconnected_Icc
  have hcL : (c,b) ∈ L := ⟨hc,rfl⟩
  have hcH : (c,t) ∈ H := ⟨hc,rfl⟩
  have hbC : (c,b) ∈ C := ⟨rfl,le_rfl,hbt⟩
  have htC : (c,t) ∈ C := ⟨rfl,hbt,le_rfl⟩
  let F := L ∪ C ∪ H
  have hF : IsPreconnected F := (hL.union' ⟨_,hcL,hbC⟩ hC).union' ⟨_,Or.inr htC,hcH⟩ hH
  have hbF : (c,b) ∈ F := Or.inl (Or.inl hcL)
  have hFR : F ⊆ R := by
    rintro ⟨x,y⟩ ((h|h)|h)
    · obtain ⟨hx, rfl : y=b⟩ := h
      exact ⟨⟨hx,le_rfl,hbt⟩, hbot _ hx⟩
    · obtain ⟨rfl : x=c, hy⟩ := h
      exact ⟨⟨hc,hy⟩,hgap _ hy⟩
    · obtain ⟨hx,rfl : y=t⟩ := h
      exact ⟨⟨hx,hbt,le_rfl⟩,htop _ hx⟩
  apply isPreconnected_of_forall (c,b)
  rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hne⟩
  have hguard : (∀ d ∈ Icc b y, (x,d) ∉ E) ∨ (∀ d ∈ Icc y t, (x,d) ∉ E) := by
    by_cases h : ∀ d ∈ Icc b y, (x,d) ∉ E
    · exact Or.inl h
    right
    push Not at h
    obtain ⟨a, ha, hE⟩ := h
    intro d hd hD
    have had := hfib x hx a ⟨ha.1, ha.2.trans hy.2⟩ d ⟨hy.1.trans hd.1, hd.2⟩ hE hD
    have hay : a = y := le_antisymm ha.2 (had ▸ hd.1)
    exact hne (hay ▸ hE)
  rcases hguard with hg|hg
  · let S := ({x} : Set ℝ) ×ˢ Icc b y
    have hSR : S ⊆ R := by
      rintro ⟨x',z⟩ ⟨rfl : x'=x,hz⟩
      exact ⟨⟨hx, hz.1, hz.2.trans hy.2⟩, hg _ hz⟩
    refine ⟨F ∪ S, union_subset hFR hSR, Or.inl hbF, Or.inr ⟨rfl,hy.1,le_rfl⟩, ?_⟩
    exact hF.union' ⟨(x,b), Or.inl (Or.inl ⟨hx,rfl⟩), rfl,le_rfl,hy.1⟩
      (isPreconnected_singleton.prod isPreconnected_Icc)
  · let S := ({x} : Set ℝ) ×ˢ Icc y t
    have hSR : S ⊆ R := by
      rintro ⟨x',z⟩ ⟨rfl : x'=x,hz⟩
      exact ⟨⟨hx, hy.1.trans hz.1, hz.2⟩, hg _ hz⟩
    refine ⟨F ∪ S, union_subset hFR hSR, Or.inl hbF, Or.inr ⟨rfl,le_rfl,hy.2⟩, ?_⟩
    exact hF.union' ⟨(x,t), Or.inr ⟨hx,rfl⟩, rfl,hy.2,le_rfl⟩
      (isPreconnected_singleton.prod isPreconnected_Icc)

/-- Fiber condition inherited from the open test patch, in coordinates with
first axis in the radial direction. It only holds inside the local chart `V`. -/
def FiberUnique (A B V : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃p q : ℝ × ℝ⦄, p ∈ closure A ∩ V → q ∈ closure B ∩ V → p.1 = q.1 → p = q

private lemma interval_gap {A B V : Set P} (ha : IsOpen A) (hv : IsOpen V) (uniq : FiberUnique A B V)
    {l r : ℝ} (hlr : l < r) : ∃ c ∈ Ioo l r, ∀ y, (c,y) ∈ V → (c,y) ∉ closure A ∩ closure B := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hcl, hcr⟩ := exists_between hlr
  obtain ⟨y, hV, hA, _⟩ := hn c ⟨hcl,hcr⟩
  have hO : IsOpen (V ∩ Prod.fst ⁻¹' Ioo l r : Set P) := hv.inter (isOpen_Ioo.preimage continuous_fst)
  obtain ⟨⟨a,b⟩, ⟨hab, hab'⟩, hIn⟩ := mem_closure_iff.mp hA _ hO ⟨hV,hcl,hcr⟩
  obtain ⟨q,hqV,_,hqB⟩ := hn a hab'
  have eq1 := uniq ⟨subset_closure hIn, hab⟩ ⟨hqB,hqV⟩ rfl
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (ha.inter hv) (a,b) ⟨hIn,hab⟩
  have hm : (a,b + ε/2) ∈ Metric.ball (a,b) ε := by
    simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos hε, hε]
  have hm' := hball hm
  have eq2 := uniq ⟨subset_closure hm'.1,hm'.2⟩ ⟨hqB,hqV⟩ rfl
  have : b + ε/2 = b := congrArg Prod.snd (eq2.trans eq1.symm)
  linarith

private lemma frame_around {A B V W : Set P} (ha : IsOpen A) (hv : IsOpen V)
    (uniq : FiberUnique A B V) (hWV : W ⊆ V) (ho : IsOpen W) {p : P} (hp : p ∈ W) :
    ∃ Q ∈ 𝓝 p, Q ⊆ W ∧ (Q \ (closure A ∩ closure B)).Nonempty ∧
      IsPreconnected (Q \ (closure A ∩ closure B)) := by
  let E := closure A ∩ closure B
  have hEc : IsClosed E := isClosed_closure.inter isClosed_closure
  rcases p with ⟨x,y⟩
  by_cases hxy : (x,y) ∈ E
  swap
  · obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.mp (ho.sdiff hEc) _ ⟨hp,hxy⟩
    refine ⟨Metric.ball (x,y) ε, Metric.ball_mem_nhds _ hε, fun p h => (hε' h).1,
      ⟨(x,y),Metric.mem_ball_self hε, hxy⟩, ?_⟩
    have heq : Metric.ball (x,y) ε \ E = Metric.ball (x,y) ε :=
      Set.Subset.antisymm Set.sdiff_subset (fun p h => ⟨h,(hε' h).2⟩)
    change IsPreconnected (_ \ E)
    rw [heq]
    exact (convex_ball _ _).isPreconnected
  obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.mp ho (x,y) hp
  let b := y-ε/2; let t := y+ε/2
  have hby : b<y := by dsimp [b]; linarith
  have hyt : y<t := by dsimp [t]; linarith
  have guard : ∀ z ∈ Icc b t, (x,z) ∈ W := by
    intro z hz
    apply hε'
    dsimp [b,t] at hz
    simp [Metric.mem_ball,Prod.dist_eq,Real.dist_eq, abs_lt]
    grind
  have hb := guard b ⟨le_rfl, hby.le.trans hyt.le⟩
  have ht := guard t ⟨hby.le.trans hyt.le, le_rfl⟩
  have hbE : (x,b) ∉ E := fun h => hby.ne <| congrArg Prod.snd (uniq ⟨h.1,hWV hb⟩ ⟨hxy.2,hWV hp⟩ rfl)
  have htE : (x,t) ∉ E := fun h => hyt.ne <| congrArg Prod.snd (uniq ⟨hxy.1,hWV hp⟩ ⟨h.2,hWV ht⟩ rfl)
  obtain ⟨s,hs,hs'⟩ := Metric.isOpen_iff.mp hEc.isOpen_compl (x,b) hbE
  obtain ⟨s',hst,hst'⟩ := Metric.isOpen_iff.mp hEc.isOpen_compl (x,t) htE
  let w := min ε (min s s')/2
  have hw : 0<w := by dsimp [w]; positivity
  have w1 : w<ε := (half_lt_self (lt_min hε (lt_min hs hst))).trans_le (min_le_left ..)
  have w2 : w<s := (half_lt_self (lt_min hε (lt_min hs hst))).trans_le ((min_le_right ..).trans (min_le_left ..))
  have w3 : w<s' := (half_lt_self (lt_min hε (lt_min hs hst))).trans_le ((min_le_right ..).trans (min_le_right ..))
  let I := Icc (x-w) (x+w)
  let J := Icc b t
  have hdx {v : ℝ} (hv : v∈I) : dist v x ≤ w := by
    rw [Real.dist_eq,abs_le]; change x-w≤v ∧ v≤x+w at hv; constructor <;> linarith [hv.1,hv.2]
  have hbox : I ×ˢ J ⊆ W := by
    rintro ⟨v,z⟩ ⟨hI,hJ⟩
    apply hε'
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨(hdx hI).trans_lt w1, ?_⟩
    rw [Real.dist_eq,abs_lt]; change y-ε/2≤z ∧ z≤y+ε/2 at hJ; grind
  have hmem : I ×ˢ J ∈ 𝓝 (x,y) := prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds hby hyt)
  obtain ⟨c,hc,hc'⟩ := interval_gap ha hv uniq (show x-w<x+w by linarith)
  have hcI : c∈I := ⟨hc.1.le,hc.2.le⟩
  have hbJ : b∈J := ⟨le_rfl, hby.le.trans hyt.le⟩
  refine ⟨I ×ˢ J,hmem,hbox,⟨(c,b),⟨hcI,hbJ⟩,hc' b (hWV (hbox ⟨hcI,hbJ⟩))⟩,?_⟩
  apply frame hcI (hby.le.trans hyt.le)
  · intro v hI; apply hst'; simpa [Metric.mem_ball, Prod.dist_eq] using (hdx hI).trans_lt w3
  · intro v hI; apply hs'; simpa [Metric.mem_ball, Prod.dist_eq] using (hdx hI).trans_lt w2
  · exact fun z hz => hc' z (hWV (hbox ⟨hcI,hz⟩))
  · intro v hI a ha d hd hA hD
    exact congrArg Prod.snd (uniq ⟨hA.1,hWV (hbox ⟨hI,ha⟩)⟩ ⟨hD.2,hWV (hbox ⟨hI,hd⟩)⟩ rfl)

/-- Closed-overlap-removal on any open chart where the two open palettes cannot
both touch the same projection fiber at distinct points. -/
theorem removable_of_fiberUnique {A B V : Set (ℝ × ℝ)} (ha : IsOpen A) (hv : IsOpen V)
    (h : FiberUnique A B V) : RemovableIn V (closure A ∩ closure B) := by
  intro W hWV ho hp
  apply removal_of_neighborhoods hp
  · intro p hW
    apply mem_closure_iff.mpr
    intro Z hZ hpZ
    obtain ⟨Q, _, hQ, ⟨q,hq,hq'⟩, _⟩ :=
      frame_around ha hv h (inter_subset_left.trans hWV : W∩Z ⊆ V) (ho.inter hZ) ⟨hW,hpZ⟩
    exact ⟨q, (hQ hq).2, (hQ hq).1, hq'⟩
  · intro p hW
    obtain ⟨Q,hQ,hWQ,-,hP⟩ := frame_around ha hv h hWV ho hW
    exact ⟨Q,hQ,_,fun q h => ⟨hWQ h.1,h.2⟩,hP,Subset.rfl⟩

/-- The result in arbitrary rotated coordinates. -/
theorem removable_of_coordinates {X : Type*} [TopologicalSpace X] (e : X ≃ₜ ℝ×ℝ)
    {A B V : Set X} (ha : IsOpen A) (hv : IsOpen V)
    (h : ∀ ⦃p q : X⦄, p ∈ closure A ∩ V → q ∈ closure B ∩ V → (e p).1 = (e q).1 → p=q) :
    RemovableIn V (closure A ∩ closure B) := by
  have h' : FiberUnique (e '' A) (e '' B) (e '' V) := by
    intro p q hp hq he
    rw [← e.image_closure] at hp hq
    rcases hp.1 with ⟨p', ha', rfl⟩
    rcases hq.1 with ⟨q', hb', rfl⟩
    exact congrArg e (h ⟨ha', (e.injective.mem_set_image.mp hp.2)⟩ ⟨hb', (e.injective.mem_set_image.mp hq.2)⟩ he)
  intro W hWV ho hp
  apply e.isPreconnected_image.mp
  rw [Set.image_sdiff e.injective, Set.image_inter e.injective, e.image_closure, e.image_closure]
  exact removable_of_fiberUnique (e.isOpenMap _ ha) (e.isOpenMap _ hv) h' _ (image_mono hWV)
    (e.isOpenMap _ ho) (e.isPreconnected_image.mpr hp)

end HNCones
#print axioms HNCones.removable_of_coordinates
