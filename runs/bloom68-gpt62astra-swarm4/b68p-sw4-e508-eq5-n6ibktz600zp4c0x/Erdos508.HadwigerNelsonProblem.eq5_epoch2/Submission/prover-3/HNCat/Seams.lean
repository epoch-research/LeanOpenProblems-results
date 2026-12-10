import Submission.HNCat.Base

/-!
# The square obstruction for connected pair seams

We work dually to winding-number localization. An integer transition `w i j` on a
pair of supports should be the difference of two vertex potentials. Forests permit
such potentials. On a square, potentials which exist locally exist globally: paste
them across a rectangular grid, shifting by one integer along each connected join.
The initial transitions are pinned on the four sides so as to forbid global potentials.
-/
namespace HNCat.Seams

open Set Filter Topology TopologicalSpace
open scoped unitInterval

abbrev Square := I × I

section Pasting
variable {X ι : Type*} [TopologicalSpace X] [LinearOrder ι]

/-- Only increasing pairs are used; no convention on reversed edge values is required. -/
structure LiftsOn (F : ι → Set X) (w : ι → ι → X → ℤ) (S : Set X) (p : ι → X → ℤ) : Prop where
  cont : ∀ i, ContinuousOn (p i) (S ∩ F i)
  diff : ∀ x ∈ S, ∀ i j, i < j → x ∈ F i → x ∈ F j → p i x - p j x = w i j x

variable {F : ι → Set X} {w : ι → ι → X → ℤ} {s t : Set X} {p q : ι → X → ℤ}

lemma LiftsOn.mono (hp : LiftsOn F w t p) (hst : s ⊆ t) : LiftsOn F w s p :=
  ⟨fun i ↦ (hp.cont i).mono (inter_subset_inter_left _ hst),
   fun x hx ↦ hp.diff x (hst hx)⟩

/-- The shift between two systems of potentials is constant on a connected overlap,
not just on each of its intersections with a support. -/
theorem constant_shift [Finite ι] (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    (hs : IsClosed s) (hconn : IsPreconnected s) (hp : LiftsOn F w s p) (hq : LiftsOn F w s q) :
    ∃ c : ℤ, ∀ x ∈ s, ∀ i, x ∈ F i → p i x - q i x = c := by
  classical
  choose d hd using cover
  let f (x : X) := p (d x) x - q (d x) x
  have he (x : X) (hx : x ∈ s) (i : ι) (hi : x ∈ F i) : p i x - q i x = f x := by
    dsimp [f]
    rcases lt_trichotomy i (d x) with h | h | h
    · have := hp.diff x hx i (d x) h hi (hd x)
      have := hq.diff x hx i (d x) h hi (hd x)
      omega
    · rw [h]
    · have := hp.diff x hx (d x) i h (hd x) hi
      have := hq.diff x hx (d x) i h (hd x) hi
      omega
  have hfc (i : ι) : ContinuousOn f (s ∩ F i) :=
    ((hp.cont i).sub (hq.cont i)).congr fun x hx ↦ (he x hx.1 i hx.2).symm
  have hfin (a : Finset ι) : ContinuousOn f (⋃ i ∈ a, s ∩ F i) := by
    induction a using Finset.induction_on with
    | empty => simp
    | insert i a _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hfc i).union_of_isClosed ih (hs.inter (hc i))
        (isClosed_biUnion_finset fun j _ ↦ hs.inter (hc j))
  let := Fintype.ofFinite ι
  have hset : (⋃ i ∈ (Finset.univ : Finset ι), s ∩ F i) = s := by
    ext x; simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨d x, h, hd x⟩⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · simp
  exact ⟨f y, fun x hx i hi ↦ (he x hx i hi).trans
    (hconn.constant (hset ▸ hfin Finset.univ) hx hy)⟩

/-- Potentials paste across a preconnected intersection (also valid for an empty join). -/
theorem paste_lifts [Finite ι] (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    (hs : IsClosed s) (ht : IsClosed t) (hconn : IsPreconnected (s ∩ t))
    (hp : ∃ p, LiftsOn F w s p) (hq : ∃ q, LiftsOn F w t q) : ∃ r, LiftsOn F w (s ∪ t) r := by
  classical
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  obtain ⟨c, h⟩ := constant_shift hc cover (hs.inter ht) hconn (hp.mono inter_subset_left)
    (hq.mono inter_subset_right)
  let r i x := if x ∈ s then p i x else q i x + c
  have rs (i : ι) (x : X) (hx : x ∈ s) : r i x = p i x := by simp [r, hx]
  have rt (i : ι) (x : X) (hx : x ∈ t) (hi : x ∈ F i) : r i x = q i x + c := by
    by_cases hxs : x ∈ s
    · rw [rs i x hxs]; have := h x ⟨hxs, hx⟩ i hi; omega
    · simp [r, hxs]
  refine ⟨r, ⟨fun i ↦ ?_, ?_⟩⟩
  · rw [union_inter_distrib_right]
    exact ((hp.cont i).congr fun x hx ↦ rs i x hx.1).union_of_isClosed
      (((hq.cont i).add continuousOn_const).congr fun x hx ↦ rt i x hx.1 hx.2)
      (hs.inter (hc i)) (ht.inter (hc i))
  · rintro x (hxs | hxt) i j hij hi hj
    · rw [rs i x hxs, rs j x hxs]; exact hp.diff x hxs i j hij hi hj
    · rw [rt i x hxt hi, rt j x hxt hj]; have := hq.diff x hxt i j hij hi hj; omega

end Pasting

section Grid
variable {ι : Type*} [LinearOrder ι] [Finite ι] {F : ι → Set Square} {w : ι → ι → Square → ℤ}

private lemma paste_horizontal (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    {a b c d e : I} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : ∃ p, LiftsOn F w (Icc a b ×ˢ Icc d e) p)
    (h₂ : ∃ p, LiftsOn F w (Icc b c ×ˢ Icc d e) p) : ∃ p, LiftsOn F w (Icc a c ×ˢ Icc d e) p := by
  have h := paste_lifts (w := w) hc cover (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    (s := Icc a b ×ˢ Icc d e) (t := Icc b c ×ˢ Icc d e)
  rw [← inter_prod, Icc_inter_Icc, max_eq_right hab, min_eq_left hbc] at h
  rw [← union_prod, Icc_union_Icc_eq_Icc hab hbc] at h
  exact h (isPreconnected_Icc.prod isPreconnected_Icc) h₁ h₂

private lemma paste_vertical (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    {a b c d e : I} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : ∃ p, LiftsOn F w (Icc d e ×ˢ Icc a b) p)
    (h₂ : ∃ p, LiftsOn F w (Icc d e ×ˢ Icc b c) p) : ∃ p, LiftsOn F w (Icc d e ×ˢ Icc a c) p := by
  have h := paste_lifts (w := w) hc cover (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    (s := Icc d e ×ˢ Icc a b) (t := Icc d e ×ˢ Icc b c)
  rw [← prod_inter, Icc_inter_Icc, max_eq_right hab, min_eq_left hbc] at h
  rw [← prod_union, Icc_union_Icc_eq_Icc hab hbc] at h
  exact h (isPreconnected_Icc.prod isPreconnected_Icc) h₁ h₂

/-- Elementary descent on a square. A finite *closed* cover suffices. No regularity
of the supports (e.g. local connectedness), contours, or homology is needed. -/
theorem square_global_lifts (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    (hlocal : ∀ x : Square, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ p, LiftsOn F w U p) :
    ∃ p, LiftsOn F w univ p := by
  choose U hU hxU h using hlocal
  obtain ⟨t, ht₀, ht, ⟨N, hN⟩, hcell⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    hU (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  let box (a b c d : ℕ) := Icc (t a) (t b) ×ˢ Icc (t c) (t d)
  have cell (n m : ℕ) : ∃ p, LiftsOn F w (box n (n+1) m (m+1)) p := by
    obtain ⟨x, hx⟩ := hcell n m
    obtain ⟨p, hp⟩ := h x
    exact ⟨p,hp.mono hx⟩
  have row (m n : ℕ) : ∃ p, LiftsOn F w (box 0 n m (m+1)) p := by
    induction n with
    | zero =>
      obtain ⟨p, hp⟩ := cell 0 m
      exact ⟨p,hp.mono (prod_mono (Icc_subset_Icc_right (ht (Nat.zero_le _))) Subset.rfl)⟩
    | succ n ih => exact paste_horizontal hc cover (ht (Nat.zero_le _)) (ht (Nat.le_succ _)) ih (cell n m)
  have rect (m : ℕ) : ∃ p, LiftsOn F w (box 0 N 0 m) p := by
    induction m with
    | zero =>
      obtain ⟨p, hp⟩ := row 0 N
      exact ⟨p, hp.mono (prod_mono Subset.rfl (Icc_subset_Icc_right (ht (Nat.zero_le _))))⟩
    | succ m ih => exact paste_vertical hc cover (ht (Nat.zero_le _)) (ht (Nat.le_succ _)) ih (row m N)
  obtain ⟨p, hp⟩ := rect N
  refine ⟨p,hp.mono (fun x _ ↦ ?_)⟩
  simpa only [box, ht₀, hN N le_rfl] using show x ∈ Icc (0 : I) 1 ×ˢ Icc (0 : I) 1 from
    ⟨⟨unitInterval.nonneg', unitInterval.le_one'⟩, unitInterval.nonneg', unitInterval.le_one'⟩

end Grid

section Separation
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- A locally constant integer separates compact sets not met by any one component.
Use the Hausdorff, totally disconnected compact quotient by components. -/
theorem component_separator {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, b ∉ connectedComponent a) :
    ∃ r : X → ℤ, Continuous r ∧ (∀ a ∈ A, r a = 0) ∧ ∀ b ∈ B, r b = 1 := by
  classical
  let q : X → ConnectedComponents X := (↑)
  have hq : Continuous q := ConnectedComponents.continuous_coe
  have hAB : q '' B ⊆ (q '' A)ᶜ := by
    rintro _ ⟨b,hb,rfl⟩ ⟨a,ha,he⟩
    exact hsep a ha b hb (ConnectedComponents.coe_eq_coe'.mp he.symm)
  obtain ⟨V,hV,hBV,hVA⟩ := exists_clopen_of_closed_subset_open (hB.isCompact.image hq).isClosed
    (hA.isCompact.image hq).isClosed.isOpen_compl hAB
  refine ⟨fun x ↦ V.indicator (fun _ ↦ (1 : ℤ)) (q x),
    (hV.continuous_indicator continuous_const).comp hq, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact indicator_of_notMem (fun h ↦ hVA h (mem_image_of_mem _ ha)) _
  · exact indicator_of_mem (hBV (mem_image_of_mem _ hb)) _

/-- Ambient-set version; the separator is required continuous only on the support. -/
lemma componentIn_separator {A B S : Set X} (hc : IsClosed S) (hA : IsClosed A) (hB : IsClosed B)
    (hsep : ∀ a ∈ S ∩ A, ∀ b ∈ S ∩ B, b ∉ connectedComponentIn S a) :
    ∃ r : X → ℤ, ContinuousOn r S ∧ (∀ a ∈ S ∩ A, r a = 0) ∧ ∀ b ∈ S ∩ B, r b = 1 := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨r,hr,hra,hrb⟩ := component_separator (X := S) (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (fun a ha b hb h ↦ hsep a ⟨a.2,ha⟩ b ⟨b.2,hb⟩
      (connectedComponentIn_eq_image a.property ▸ ⟨b,h,rfl⟩))
  let g (x : X) := if hx : x ∈ S then r ⟨x,hx⟩ else 0
  have hg (x : S) : g x = r x := by simp [g, x.property]
  exact ⟨g, continuousOn_iff_continuous_domRestrict.mpr (hr.congr (fun x ↦ (hg x).symm)),
    fun a ha ↦ (hg ⟨a,ha.1⟩).trans (hra _ ha.2), fun b hb ↦ (hg ⟨b,hb.1⟩).trans (hrb _ hb.2)⟩
end Separation

namespace Square

def sideX (a : I) : Set Square := {a} ×ˢ univ
def sideY (a : I) : Set Square := univ ×ˢ {a}
def rim : Set Square := (sideX 0 ∪ sideX 1) ∪ (sideY 0 ∪ sideY 1)

@[simp] lemma mem_sideX {a : I} {x : Square} : x ∈ sideX a ↔ x.1 = a := by simp [sideX]
@[simp] lemma mem_sideY {a : I} {x : Square} : x ∈ sideY a ↔ x.2 = a := by simp [sideY]
lemma closed_sideX (a : I) : IsClosed (sideX a) := isClosed_singleton.prod isClosed_univ
lemma closed_sideY (a : I) : IsClosed (sideY a) := isClosed_univ.prod isClosed_singleton
lemma closed_rim : IsClosed rim :=
  ((closed_sideX 0).union (closed_sideX 1)).union ((closed_sideY 0).union (closed_sideY 1))
lemma preconnected_sideX (a : I) : IsPreconnected (sideX a) := isPreconnected_singleton.prod isPreconnected_univ
lemma preconnected_sideY (a : I) : IsPreconnected (sideY a) := isPreconnected_univ.prod isPreconnected_singleton
end Square
open Square

section Frame
variable {ι : Type*} [LinearOrder ι] {F : ι → Set Square} {w v : ι → ι → Square → ℤ}

/-- Transition data with an incompatible pinning around the boundary. On three sides
the prescribed potentials are zero; on the top the left and right endpoint pins differ. -/
structure Frame (F : ι → Set Square) (w : ι → ι → Square → ℤ) (r : ι → Square → ℤ) : Prop where
  left : LiftsOn F w (sideX 0) (fun _ _ ↦ 0)
  right : LiftsOn F w (sideX 1) (fun _ _ ↦ 0)
  bottom : LiftsOn F w (sideY 0) (fun _ _ ↦ 0)
  top : LiftsOn F w (sideY 1) r
  lo : ∀ i, ((0,1) : Square) ∈ F i → r i (0,1) = 0
  hi : ∀ i, ((1,1) : Square) ∈ F i → r i (1,1) = 1

/-- The outer pinning depends only on seam values on the rim. -/
lemma Frame.congr {r : ι → Square → ℤ} (hf : Frame F w r)
    (h : ∀ i j x, x ∈ rim → x ∈ F i ∩ F j → w i j x = v i j x) : Frame F v r := by
  have H (s : Set Square) (hs : s ⊆ rim) {p} (hp : LiftsOn F w s p) : LiftsOn F v s p :=
    ⟨hp.cont, fun x hx i j hij hi hj ↦ (hp.diff x hx i j hij hi hj).trans (h i j x (hs hx) ⟨hi,hj⟩)⟩
  exact ⟨H _ (fun _ h ↦ Or.inl (Or.inl h)) hf.left, H _ (fun _ h ↦ Or.inl (Or.inr h)) hf.right,
    H _ (fun _ h ↦ Or.inr (Or.inl h)) hf.bottom, H _ (fun _ h ↦ Or.inr (Or.inr h)) hf.top, hf.lo, hf.hi⟩

lemma Frame.no_global [Finite ι] {r : ι → Square → ℤ} (hf : Frame F w r)
    (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i) {p} (hp : LiftsOn F w univ p) : False := by
  have H (s : Set Square) (hs : IsClosed s) (hs' : IsPreconnected s) {q} (hq : LiftsOn F w s q) :=
    constant_shift hc cover hs hs' (hp.mono (subset_univ _)) hq
  obtain ⟨l,hl⟩ := H _ (closed_sideX _) (preconnected_sideX _) hf.left
  obtain ⟨r',hr⟩ := H _ (closed_sideX _) (preconnected_sideX _) hf.right
  obtain ⟨b,hb⟩ := H _ (closed_sideY _) (preconnected_sideY _) hf.bottom
  obtain ⟨t,ht⟩ := H _ (closed_sideY _) (preconnected_sideY _) hf.top
  choose d hd using cover
  have h₁ := hl (0,0) (by simp) _ (hd _)
  have h₂ := hb (0,0) (by simp) _ (hd _)
  have h₃ := hb (1,0) (by simp) _ (hd _)
  have h₄ := hr (1,0) (by simp) _ (hd _)
  have h₅ := hl (0,1) (by simp) _ (hd _)
  have h₆ := ht (0,1) (by simp) _ (hd _)
  have h₇ := hr (1,1) (by simp) _ (hd _)
  have h₈ := ht (1,1) (by simp) _ (hd _)
  rw [hf.lo _ (hd _)] at h₆
  rw [hf.hi _ (hd _)] at h₈
  omega

/-- This weaker, scale-free form of the diameter assumption is enough. -/
def NoSpan (F : ι → Set Square) : Prop := ∀ i, (∀ a ∈ F i ∩ sideX 0, ∀ b ∈ F i ∩ sideX 1,
    b ∉ connectedComponentIn (F i) a) ∧ (∀ a ∈ F i ∩ sideY 0, ∀ b ∈ F i ∩ sideY 1,
    b ∉ connectedComponentIn (F i) a)

/-- Construct the obstruction directly on the original supports, without splitting into
small blocks. Horizontal and vertical component separators give the initial transitions. -/
theorem exists_frame (hc : ∀ i, IsClosed (F i)) (hs : NoSpan F) :
    ∃ w r, (∀ i j, ContinuousOn (w i j) (F i ∩ F j)) ∧ Frame F w r := by
  choose r hrc hr₀ hr₁ using fun i ↦ componentIn_separator (hc i) (closed_sideX _) (closed_sideX _) (hs i).1
  choose u huc hu₀ hu₁ using fun i ↦ componentIn_separator (hc i) (closed_sideY _) (closed_sideY _) (hs i).2
  let w (i j : ι) (x : Square) := u i x * u j x * (r i x - r j x)
  refine ⟨w,r,fun i j ↦ (((huc i).mono inter_subset_left).mul ((huc j).mono inter_subset_right)).mul
    (((hrc i).mono inter_subset_left).sub ((hrc j).mono inter_subset_right)), ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact ⟨fun _ ↦ continuousOn_const, fun x hx i j _ hi hj ↦ by simp [w, hr₀ i x ⟨hi,hx⟩, hr₀ j x ⟨hj,hx⟩]⟩
  · exact ⟨fun _ ↦ continuousOn_const, fun x hx i j _ hi hj ↦ by simp [w, hr₁ i x ⟨hi,hx⟩, hr₁ j x ⟨hj,hx⟩]⟩
  · exact ⟨fun _ ↦ continuousOn_const, fun x hx i j _ hi _ ↦ by simp [w, hu₀ i x ⟨hi,hx⟩]⟩
  · exact ⟨fun i ↦ (hrc i).mono inter_subset_right, fun x hx i j _ hi hj ↦ by simp [w, hu₁ i x ⟨hi,hx⟩, hu₁ j x ⟨hj,hx⟩]⟩
  · exact fun i hi ↦ hr₀ i _ ⟨hi,by simp⟩
  · exact fun i hi ↦ hr₁ i _ ⟨hi,by simp⟩

end Frame

section Forest
open SimpleGraph
variable {ι : Type*} [LinearOrder ι] [Finite ι]

/-- Integrate arbitrary integer edge values on a finite forest. Each edge is a bridge:
the indicator of one of the two shores gives a potential with exactly that one jump. -/
theorem forest_potential {G : SimpleGraph ι} (hG : G.IsAcyclic) (w : ι → ι → ℤ) :
    ∃ p : ι → ℤ, ∀ i j, i < j → G.Adj i j → p i - p j = w i j := by
  classical
  let E := {e : ι × ι // e.1 < e.2 ∧ G.Adj e.1 e.2}
  let := Fintype.ofFinite E
  let cut (e : E) := G.deleteEdges {s(e.1.1,e.1.2)}
  let term (e : E) (i : ι) : ℤ := if (cut e).Reachable e.1.1 i then w e.1.1 e.1.2 else 0
  refine ⟨fun i ↦ ∑ e, term e i, fun i j hij he ↦ ?_⟩
  let a : E := ⟨(i,j),hij,he⟩
  have hbridge : ¬ (cut a).Reachable i j := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG he)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp [term, a, show ¬ (G.deleteEdges {s(i,j)}).Reachable i j from hbridge, cut]
  · intro e _ hne
    have hadj : (cut e).Adj i j := by
      apply deleteEdges_adj.mpr ⟨he,?_⟩
      intro h
      rcases Sym2.eq_iff.mp (mem_singleton_iff.mp h) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact hne (Subtype.ext (Prod.ext h₁.symm h₂.symm))
      · have := e.property.1; order
    have iff : (cut e).Reachable e.1.1 i ↔ (cut e).Reachable e.1.1 j :=
      ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    simp [term, iff]
  · simp
end Forest

section Patches
variable {X ι : Type*} [TopologicalSpace X]

/-- Choose local solutions on a profinite space. No compatibility on overlaps has to
be assumed: a disjoint clopen refinement supplies the locally constant choice. -/
theorem profinite_selection [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ g : X → ι, IsLocallyConstant g ∧ ∀ x, x ∈ U (g x) := by
  classical
  obtain ⟨n,W,hW,hc,hd⟩ := (IsOpenCover.of_sets hU (eq_univ_iff_forall.mpr fun x ↦
    mem_iUnion.mpr (hcov x))).exists_finite_nonempty_disjoint_clopen_cover
  choose a ha using fun j ↦ (hW j).2
  choose d hx using fun x : X ↦ mem_iUnion.mp (hc (mem_univ x))
  refine ⟨fun x ↦ a (d x), (IsLocallyConstant.iff_exists_open _).mpr (fun x ↦ ?_), fun x ↦ ha _ (hx x)⟩
  refine ⟨W (d x), (W _).isClopen.isOpen, hx x, fun y hy ↦ congrArg a ?_⟩
  by_contra hn
  exact disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hn)) (hx y) hy

/-- Adjust transition values at finitely many specified sites of a closed seam,
without changing its boundary pins. Only sites at which a change is needed must have
singleton components. The clopen corrections are made on *this seam alone*. -/
theorem interpolate_seam [CompactSpace X] [T2Space X] {S B C : Set X}
    (hS : IsClosed S) (hB : IsClosed B) (hC : C.Finite) (f u : X → ℤ) (hf : ContinuousOn f S)
    (h : ∀ x ∈ C ∩ S, f x ≠ u x → x ∉ B ∧ (connectedComponentIn S x).Subsingleton) :
    ∃ v : X → ℤ, ContinuousOn v S ∧ EqOn v f (B ∩ S) ∧ EqOn v u (C ∩ S) := by
  classical
  let D := {x | x ∈ C ∩ S ∧ f x ≠ u x}
  have hD : D.Finite := hC.subset fun _ hx ↦ hx.1.1
  let := hD.fintype
  have sep (d : D) : ∃ r : X → ℤ, ContinuousOn r S ∧ r d = 1 ∧
      (∀ x ∈ (B ∪ (C \ {d.val})) ∩ S, r x = 0) := by
    obtain ⟨hdb,hsing⟩ := h _ d.2.1 d.2.2
    have hs : ∀ a ∈ S ∩ (B ∪ (C \ {d.val})), ∀ b ∈ S ∩ {d.val}, b ∉ connectedComponentIn S a := by
      intro a ha b hb hab
      obtain rfl : b = d.val := hb.2
      have he : a = d.val := hsing ((connectedComponentIn_eq hab) ▸ mem_connectedComponentIn ha.1)
        (mem_connectedComponentIn d.2.1.2)
      subst a
      exact ha.2.elim hdb (fun h ↦ h.2 rfl)
    obtain ⟨r,hr,h₀,h₁⟩ := componentIn_separator hS (hB.union hC.sdiff.isClosed) isClosed_singleton hs
    exact ⟨r,hr,h₁ _ ⟨d.2.1.2,rfl⟩, fun x hx ↦ h₀ x ⟨hx.2,hx.1⟩⟩
  choose r hr h₁ h₀ using sep
  let v (x : X) := f x + ∑ d : D, r d x * (u d - f d)
  refine ⟨v,hf.add (continuousOn_finsetSum _ (fun d _ ↦ (hr d).mul continuousOn_const)), ?_, ?_⟩
  · intro x hx
    simp [v, fun d ↦ h₀ d x ⟨Or.inl hx.1,hx.2⟩]
  · intro x hx
    by_cases he : f x = u x
    · have hrx (d : D) : r d x = 0 := h₀ d x ⟨Or.inr ⟨hx.1,fun (hd : x = d.val) ↦
          d.2.2 (hd ▸ he)⟩, hx.2⟩
      simp [v, hrx, he]
    · let a : D := ⟨x,hx,he⟩
      have hrx (d : D) (hne : d ≠ a) : r d x = 0 := h₀ d x ⟨Or.inr ⟨hx.1, fun h ↦
          hne (Subtype.ext (show x = d.val from h).symm)⟩,hx.2⟩
      change f x + ∑ d : D, r d x * (u d - f d) = u x
      rw [Finset.sum_eq_single a (fun d _ h ↦ by simp [hrx d h]) (by simp)]
      simp [show r a x = 1 from h₁ a, a]
end Patches


section Fill
variable {X ι : Type*} [TopologicalSpace X] [LinearOrder ι] [Finite ι]

/-- A constant vector meeting just the edge constraints that are present at `x`. -/
def Fits (E : ι → ι → Set X) (w : ι → ι → X → ℤ) (x : X) (p : ι → ℤ) : Prop :=
  ∀ i j, i < j → x ∈ E i j → p i - p j = w i j x

lemma isOpen_fits {E : ι → ι → Set X} {w : ι → ι → X → ℤ} (hE : ∀ i j, IsClosed (E i j))
    (hw : ∀ i j, ContinuousOn (w i j) (E i j)) (p : ι → ℤ) : IsOpen {x | Fits E w x p} := by
  simp only [Fits, ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ ?_
  have he : {x | x ∈ E i j → p i - p j = w i j x} = (E i j ∩ w i j ⁻¹' {p i - p j}ᶜ)ᶜ := by
    ext x; simp [eq_comm]
  rw [he]; exact ((hw i j).preimage_isClosed_of_isClosed (hE i j) (isClosed_discrete _)).isOpen_compl

/-- Extend protected transition data to all seams across a zero-dimensional exceptional
set. Off `T` all constraints must already be protected. On `T` we choose potentials by
a clopen partition. This step does not require `T` to be countable or discrete. -/
theorem fill_transitions [T2Space X] [CompactSpace X] {T : Set X} {F : ι → Set X}
    {E : ι → ι → Set X} {w : ι → ι → X → ℤ} (hT : IsClosed T) (htd : IsTotallyDisconnected T)
    (hc : ∀ i, IsClosed (F i)) (hE : ∀ i j, IsClosed (E i j))
    (hle : ∀ i j, E i j ⊆ F i ∩ F j) (hge : ∀ i j, (F i ∩ F j) \ T ⊆ E i j)
    (hw : ∀ i j, ContinuousOn (w i j) (F i ∩ F j)) (hfit : ∀ x, ∃ p, Fits E w x p) :
    ∃ v, (∀ i j, EqOn (v i j) (w i j) (E i j)) ∧
      ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ p, LiftsOn F v U p := by
  classical
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  let : TotallyDisconnectedSpace T := totallyDisconnectedSpace_subtype_iff.mpr htd
  let U (p : ι → ℤ) := {x : T | Fits E w x.val p}
  have hU p : IsOpen (U p) := (isOpen_fits hE (fun i j ↦ (hw i j).mono (hle i j)) p).preimage continuous_subtype_val
  obtain ⟨g,hg,hfits⟩ := profinite_selection hU (fun x ↦ hfit x)
  let a (x : X) := if hx : x ∈ T then g ⟨x,hx⟩ else fun _ ↦ 0
  have ha (x : T) : a x.val = g x := by simp [a,x.property]
  have hac (i : ι) : ContinuousOn (fun x ↦ a x i) T := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((continuous_apply i).comp hg.continuous).congr (fun x ↦ (congrFun (ha x) i).symm)
  let v i j x := if i < j ∧ x ∈ T then a x i - a x j else w i j x
  have hv (i j : ι) : EqOn (v i j) (w i j) (E i j) := by
    intro x hx; dsimp [v]; split_ifs with h
    · rw [ha (⟨x,h.2⟩ : T)]; exact hfits ⟨x,h.2⟩ i j h.1 hx
    · rfl
  have hvc (i j : ι) : ContinuousOn (v i j) (F i ∩ F j) := by
    by_cases hij : i < j
    · have hf : ContinuousOn (v i j) (T ∩ (F i ∩ F j)) :=
        ((hac i).sub (hac j)).mono (show T ∩ (F i ∩ F j) ⊆ T from inter_subset_left)
          |>.congr (fun x hx ↦ by simp [v,hij,hx.1])
      have he : ContinuousOn (v i j) (E i j) := ((hw i j).mono (hle i j)).congr (hv i j)
      apply (hf.union_of_isClosed he (hT.inter ((hc i).inter (hc j))) (hE i j)).mono
      intro x hx; by_cases h : x ∈ T
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr (hge i j ⟨hx,h⟩)
    · simpa [v, hij] using hw i j
  have hfull (x : X) : ∃ p, Fits (fun i j ↦ F i ∩ F j) v x p := by
    by_cases hx : x ∈ T
    · exact ⟨a x,fun i j hij _ ↦ by simp [v,hij,hx]⟩
    · obtain ⟨p,hp⟩ := hfit x
      exact ⟨p,fun i j hij h ↦ by simpa [v,hx] using hp i j hij (hge i j ⟨h,hx⟩)⟩
  refine ⟨v,hv, fun x ↦ ?_⟩
  obtain ⟨p,hp⟩ := hfull x
  exact ⟨_,isOpen_fits (fun i j ↦ (hc i).inter (hc j)) hvc p,hp, fun i _ ↦ p i,
    fun _ ↦ continuousOn_const, fun y hy i j hij hi hj ↦ hy i j hij ⟨hi,hj⟩⟩
end Fill

section Main
variable {ι : Type*} [LinearOrder ι]

/-- Keep just those candidate edges whose pair seam has a non-singleton component
through `x`. The component of a point outside the seam is empty and does not qualify. -/
def seamGraph {X : Type*} [TopologicalSpace X] (F : ι → Set X) (G : SimpleGraph ι) (x : X) : SimpleGraph ι where
  Adj i j := G.Adj i j ∧ ¬ (connectedComponentIn (F i ∩ F j) x).Subsingleton
  symm := ⟨fun i j h ↦ ⟨h.1.symm, inter_comm (F i) (F j) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

omit [LinearOrder ι] in
lemma seamGraph_le {X : Type*} [TopologicalSpace X] (F : ι → Set X) (G : SimpleGraph ι) (x : X) :
    seamGraph F G x ≤ G := fun _ _ h ↦ h.1

variable {F : ι → Set Square}

lemma Frame.rim_potential {w : ι → ι → Square → ℤ} {r} (hf : Frame F w r) {x : Square} (hx : x ∈ rim) :
    ∃ p, Fits (fun i j ↦ F i ∩ F j) w x p := by
  have H (s : Set Square) {a} (ha : LiftsOn F w s a) (h : x ∈ s) : ∃ p, Fits (fun i j ↦ F i ∩ F j) w x p :=
    ⟨fun i ↦ a i x, fun i j hij he ↦ ha.diff x h i j hij he.1 he.2⟩
  rcases hx with (h | h) | (h | h)
  · exact H _ hf.left h
  · exact H _ hf.right h
  · exact H _ hf.bottom h
  · exact H _ hf.top h

/-- Topological core. `G` can be an upper bound on the relative links; in particular it
can be the pullback of links computed in the whole plane, even at the square boundary.
Only finiteness of the cyclic centers in this window is needed. -/
theorem exists_seam_cycle [Finite ι] (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i) (hs : NoSpan F)
    {T : Set Square} (hT : IsClosed T) (htd : IsTotallyDisconnected T) (G : Square → SimpleGraph ι)
    (hlink : ∀ x i j, i < j → x ∈ closure ((F i ∩ F j) \ T) → (G x).Adj i j)
    (hfin : {x | ¬(G x).IsAcyclic}.Finite) : ∃ x, x ∉ rim ∧ ¬(seamGraph F (G x) x).IsAcyclic := by
  classical
  by_contra! hforest
  obtain ⟨w,r,hw,hframe⟩ := exists_frame hc hs
  let S i j := F i ∩ F j
  have hcS i j : IsClosed (S i j) := (hc i).inter (hc j)
  let P i j := closure (S i j \ T)
  have hPS i j : P i j ⊆ S i j := closure_minimal sdiff_subset (hcS i j)
  let E i j := P i j ∪ (rim ∩ S i j)
  have hE i j : IsClosed (E i j) := isClosed_closure.union (closed_rim.inter (hcS i j))
  have hES i j : E i j ⊆ S i j := union_subset (hPS i j) inter_subset_right
  have hq (x : Square) : ∃ q : ι → ℤ, ∀ i j, i < j → x ∈ S i j →
      (x ∈ rim ∨ (seamGraph F (G x) x).Adj i j) → q i - q j = w i j x := by
    by_cases h : x ∈ rim
    · obtain ⟨p,hp⟩ := hframe.rim_potential h
      exact ⟨p,fun i j hij h' _ ↦ hp i j hij h'⟩
    · obtain ⟨p,hp⟩ := forest_potential (hforest x h) (fun i j ↦ w i j x)
      exact ⟨p,fun i j hij _ h' ↦ hp i j hij (h'.resolve_left h)⟩
  choose q hq using hq
  let C i j := {x | ¬(G x).IsAcyclic ∧ (G x).Adj i j ∧ i < j}
  have repair (i j : ι) : ∃ v : Square → ℤ, ContinuousOn v (S i j) ∧ EqOn v (w i j) (rim ∩ S i j) ∧
      EqOn v (fun x ↦ q x i - q x j) (C i j ∩ S i j) := by
    apply interpolate_seam (hcS i j) closed_rim (hfin.subset fun x hx ↦ hx.1) _ _ (hw i j)
    intro x hx hne
    have h := hq x i j hx.1.2.2 hx.2
    exact ⟨fun h' ↦ hne (h (Or.inl h')).symm, not_not.mp (fun hn ↦ hne (h (Or.inr ⟨hx.1.2.1,hn⟩)).symm)⟩
  choose v hv hvr hvc using repair
  have hframe' : Frame F v r := hframe.congr (fun i j _ h hx ↦ (hvr i j ⟨h,hx⟩).symm)
  have hfit (x : Square) : ∃ p, Fits E v x p := by
    by_cases h : x ∈ rim
    · obtain ⟨p,hp⟩ := hframe'.rim_potential h
      exact ⟨p,fun i j hij hx ↦ hp i j hij (hES i j hx)⟩
    have hl (i j : ι) (hij : i < j) (hx : x ∈ E i j) : (G x).Adj i j :=
      hlink x i j hij (hx.resolve_right fun hr ↦ h hr.1)
    by_cases ha : (G x).IsAcyclic
    · obtain ⟨p,hp⟩ := forest_potential ha (fun i j ↦ v i j x)
      exact ⟨p,fun i j hij hx ↦ hp i j hij (hl i j hij hx)⟩
    · exact ⟨q x, fun i j hij hx ↦ (hvc i j ⟨⟨ha, hl i j hij hx, hij⟩, hES i j hx⟩).symm⟩
  obtain ⟨v',hv',hlocal⟩ := fill_transitions hT htd hc hE hES (fun _ _ _ hx ↦ Or.inl (subset_closure hx)) hv hfit
  obtain ⟨p,hp⟩ := square_global_lifts hc cover hlocal
  exact (hframe'.congr (fun i j _ h hx ↦ (hv' i j (Or.inr ⟨h,hx⟩)).symm)).no_global hc cover hp

end Main

section Triangles
open SimpleGraph
variable {ι X : Type*}

/-- No simple cycles except triangles (not an induced-cycle condition). -/
def TriangleOnly (G : SimpleGraph ι) : Prop := ∀ ⦃a⦄ (p : G.Walk a a), p.IsCycle → p.length = 3

/-- For five vertices the geometric exclusions of C4 and C5 as *subgraphs* suffice. -/
theorem triangleOnly_of_no_C4_C5 (G : SimpleGraph Digit) (h₄ : (cycleGraph 4).Free G)
    (h₅ : (cycleGraph 5).Free G) : TriangleOnly G := by
  intro a p hp
  have hu := hp.isPath_tail.length_lt
  have hc : Fintype.card Digit = 5 := Fintype.card_fin _
  rw [hc] at hu
  have ht := p.length_tail_add_one hp.not_nil
  have hl := hp.three_le_length
  have hn₄ (h : p.length = 4) := h₄ ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a,p,hp,h⟩)
  have hn₅ (h : p.length = 5) := h₅ ((cycleGraph_isContained_iff (by decide : 2 < 5)).mpr ⟨a,p,hp,h⟩)
  have hor : p.length = 3 ∨ p.length = 4 ∨ p.length = 5 := by omega
  exact hor.resolve_right (fun h ↦ h.elim hn₄ hn₅)

lemma TriangleOnly.triangle_of_cyclic_subgraph {G H : SimpleGraph ι} (ht : TriangleOnly G) (hle : H ≤ G)
    (h : ¬H.IsAcyclic) : ∃ i j k, H.Adj i j ∧ H.Adj j k ∧ H.Adj k i := by
  classical
  simp only [IsAcyclic, not_forall, not_not] at h
  obtain ⟨a,p,hp⟩ := h
  have hlen := ht (p.map (.ofLE hle)) (hp.map (f := .ofLE hle) Function.injective_id)
  rw [Walk.length_map] at hlen
  have h₀ := p.adj_getVert_succ (i := 0) (by omega)
  have h₁ := p.adj_getVert_succ (i := 1) (by omega)
  have h₂ := p.adj_getVert_succ (i := 2) (by omega)
  have he : p.getVert 3 = a := hlen ▸ p.getVert_length
  exact ⟨a,p.getVert 1,p.getVert 2,by simpa using h₀,h₁,by simpa [he] using h₂⟩

def centers (G : X → SimpleGraph ι) (i j k : ι) : Set X := {x | (G x).Adj i j ∧ (G x).Adj j k ∧ (G x).Adj k i}

/-- Isolated centers of each fixed triangle type suffice. Closedness of each edge
locus is important here: discreteness alone would not imply finiteness on compact sets. -/
theorem finite_cyclic_centers [TopologicalSpace X] [CompactSpace X] [Finite ι] (G : X → SimpleGraph ι)
    (hedge : ∀ i j, IsClosed {x | (G x).Adj i j}) (ht : ∀ x, TriangleOnly (G x))
    (hisol : ∀ i j k, IsDiscrete (centers G i j k)) : {x | ¬(G x).IsAcyclic}.Finite := by
  have hf i j k : (centers G i j k).Finite :=
    ((hedge i j).inter ((hedge j k).inter (hedge k i))).isCompact.finite (hisol i j k)
  apply (finite_iUnion (fun i ↦ finite_iUnion (fun j ↦ finite_iUnion (hf i j)))).subset
  intro x hx
  obtain ⟨i,j,k,h⟩ := (ht x).triangle_of_cyclic_subgraph le_rfl hx
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨k,h⟩⟩⟩

/-- Triangle conclusion on a compact square. The three edges are actual link edges
and all three components are nontrivial at the *same interior point*. -/
theorem exists_triangle_seams_square [LinearOrder ι] [Finite ι] {F : ι → Set Square}
    (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i) (hs : NoSpan F)
    {T : Set Square} (hT : IsClosed T) (htd : IsTotallyDisconnected T) (G : Square → SimpleGraph ι)
    (hlink : ∀ x i j, i < j → x ∈ closure ((F i ∩ F j) \ T) → (G x).Adj i j)
    (hedge : ∀ i j, IsClosed {x | (G x).Adj i j}) (ht : ∀ x, TriangleOnly (G x))
    (hisol : ∀ i j k, IsDiscrete (centers G i j k)) :
    ∃ x, x ∉ rim ∧ ∃ i j k, (seamGraph F (G x) x).Adj i j ∧ (seamGraph F (G x) x).Adj j k ∧
      (seamGraph F (G x) x).Adj k i := by
  obtain ⟨x,hx,hn⟩ := exists_seam_cycle hc cover hs hT htd G hlink (finite_cyclic_centers G hedge ht hisol)
  exact ⟨x,hx,(ht x).triangle_of_cyclic_subgraph (seamGraph_le ..) hn⟩
end Triangles

/-! ## Adapter to the closed lists of `HNCat.Base` -/
section Window

/-- Parametrization of the compact window `[-4,4]²` by the unit square. -/
noncomputable def window (x : Square) : ℂ := ⟨8 * (x.1 : ℝ) - 4, 8 * (x.2 : ℝ) - 4⟩

lemma continuous_window : Continuous window := by
  unfold window
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

lemma injective_window : Function.Injective window := by
  intro a b h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  dsimp [window] at hr hi
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

private theorem noSpan_of_window_dist {ι : Type*} {F : ι → Set Square}
    (hd : ∀ i a, a ∈ F i → ∀ b ∈ connectedComponentIn (F i) a, dist (window b) (window a) ≤ 1) : NoSpan F := by
  intro i
  constructor
  · intro a ha b hb hab
    have h := (Complex.re_le_norm (window b - window a)).trans (dist_eq_norm (window b) (window a) ▸ hd i a ha.1 b hab)
    norm_num [Complex.sub_re, window, mem_sideX.mp ha.2, mem_sideX.mp hb.2] at h
  · intro a ha b hb hab
    have h := (Complex.im_le_norm (window b - window a)).trans (dist_eq_norm (window b) (window a) ▸ hd i a ha.1 b hab)
    norm_num [Complex.sub_im, window, mem_sideY.mp ha.2, mem_sideY.mp hb.2] at h

/-- Component size in the plane implies no opposite-side span in the square. The input
is a pairwise distance bound, to avoid `Metric.diam`'s value `0` for unbounded sets. -/
theorem noSpan_window {ι : Type*} {F : ι → Set ℂ} (hsmall : ∀ i (s : Set ℂ), IsPreconnected s →
    s ⊆ F i → ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ 1) : NoSpan (fun i ↦ window ⁻¹' F i) := by
  apply noSpan_of_window_dist
  intro i a ha b hb
  exact hsmall i (window '' connectedComponentIn (window ⁻¹' F i) a)
    (isPreconnected_connectedComponentIn.image _ continuous_window.continuousOn)
    ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _))
    _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ (mem_connectedComponentIn ha))

/-- Diameter need only be controlled on components *in the window*, in the physical
side-eight metric. Here `Metric.diam` is sound because all images are bounded. -/
theorem noSpan_window_of_diam {ι : Type*} {F : ι → Set Square}
    (hd : ∀ i x, Metric.diam (window '' connectedComponentIn (F i) x) ≤ 1) : NoSpan F := by
  apply noSpan_of_window_dist
  intro i a ha b hb
  have hB := (isCompact_range continuous_window).isBounded.subset
    (image_subset_range window (connectedComponentIn (F i) a))
  exact (Metric.dist_le_diam_of_mem hB (mem_image_of_mem _ hb)
    (mem_image_of_mem _ (mem_connectedComponentIn ha))).trans (hd i a)

/-- Intrinsic pair link of a closed cover in a window. Take `T` to be the set of
points lying in at least three supports; coincident pairs in `T` alone are not edges. -/
def pureGraph {ι X : Type*} [TopologicalSpace X] (F : ι → Set X) (T : Set X) (x : X) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ x ∈ closure ((F i ∩ F j) \ T)
  symm := ⟨fun i j h ↦ ⟨h.1.symm, inter_comm (F i) (F j) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Bare closed-cover version, with no coloring or whole-plane hypotheses. In
particular the triple set and center isolation can both be relative to the square. -/
theorem closed_cover_seam_triangle {ι : Type*} [LinearOrder ι] [Finite ι] {F : ι → Set Square}
    (hc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    (hd : ∀ i x, Metric.diam (window '' connectedComponentIn (F i) x) ≤ 1)
    {T : Set Square} (hT : IsClosed T) (htd : IsTotallyDisconnected T)
    (ht : ∀ x, TriangleOnly (pureGraph F T x)) (hisol : ∀ i j k, IsDiscrete (centers (pureGraph F T) i j k)) :
    ∃ x ∉ rim, ∃ i j k, (seamGraph F (pureGraph F T x) x).Adj i j ∧
      (seamGraph F (pureGraph F T x) x).Adj j k ∧ (seamGraph F (pureGraph F T x) x).Adj k i := by
  apply exists_triangle_seams_square hc cover (noSpan_window_of_diam hd) hT htd (pureGraph F T)
    (fun _ _ _ hij h ↦ ⟨hij.ne,h⟩) _ ht hisol
  intro i j; by_cases h : i = j <;> simp [pureGraph,h]

/-- The link computed in the whole plane, not by declaring a pair that co-occurs
inside a larger list to be an edge. -/
def linkGraph (M : OpenModel) (z : ℂ) : SimpleGraph Digit where
  Adj := Link M z
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by simpa only [pair_comm j i] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma closed_link_edge (M : OpenModel) (i j : Digit) : IsClosed {z | (linkGraph M z).Adj i j} := by
  by_cases hij : i = j
  · simp [linkGraph, hij]
  · simp [linkGraph, Link, hij]

private lemma pair_off_triple {M : OpenModel} {i j : Digit} {z : ℂ} (hij : i ≠ j)
    (hi : z ∈ supp M i) (hj : z ∈ supp M j) (h : z ∉ triple M) : allowed M z = {i,j} := by
  ext k
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hk
    by_contra! hn
    exact h ⟨i,j,k,hij,hn.1.symm,hn.2.symm,hi,hj,hk⟩
  · rintro (rfl | rfl) <;> assumption

/-- A pair-seam component in the square maps into the corresponding component in the
compact plane window. In particular, nontriviality survives passage to that window. -/
lemma nontrivial_window_component {s : Set ℂ} {x : Square}
    (h : (connectedComponentIn (window ⁻¹' s) x).Nontrivial) :
    (connectedComponentIn (s ∩ range window) (window x)).Nontrivial := by
  have hx : x ∈ window ⁻¹' s := by
    by_contra hn; exact h.ne_empty (connectedComponentIn_eq_empty hn)
  apply (h.image injective_window).mono
  exact (continuous_window.continuousOn.image_connectedComponentIn_subset hx).trans
    (connectedComponentIn_mono _ (fun _ ⟨a,ha,e⟩ ↦ e ▸ ⟨ha,mem_range_self a⟩))

/-- A link edge with a nondegenerate component of the compact-window seam through `z`. -/
def StrongLink (M : OpenModel) (K : Set ℂ) (z : ℂ) (i j : Digit) : Prop :=
  Link M z i j ∧ (connectedComponentIn ((supp M i ∩ supp M j) ∩ K) z).Nontrivial

lemma StrongLink.mono {M : OpenModel} {K K' : Set ℂ} {z : ℂ} {i j : Digit}
    (h : StrongLink M K z i j) (hle : K ⊆ K') : StrongLink M K' z i j :=
  ⟨h.1,h.2.mono (connectedComponentIn_mono _ (inter_subset_inter_right _ hle))⟩

lemma StrongLink.ambient_component {M : OpenModel} {K : Set ℂ} {z : ℂ} {i j : Digit}
    (h : StrongLink M K z i j) : (connectedComponentIn (supp M i ∩ supp M j) z).Nontrivial :=
  h.2.mono (connectedComponentIn_mono z inter_subset_left)

/-- Actual points of the *same component* approach the center. This is stronger
than merely approaching by points of the two supports or by varying components. -/
lemma StrongLink.approach {M : OpenModel} {K : Set ℂ} {z : ℂ} {i j : Digit} (h : StrongLink M K z i j) :
    ∃ u : ℕ → ℂ, (∀ n, u n ∈ connectedComponentIn ((supp M i ∩ supp M j) ∩ K) z ∧ u n ≠ z) ∧
      Tendsto u atTop (𝓝 z) := by
  have hz : z ∈ (supp M i ∩ supp M j) ∩ K := by
    by_contra hn; exact h.2.ne_empty (connectedComponentIn_eq_empty hn)
  have ha := isPreconnected_connectedComponentIn.preperfect_of_nontrivial h.2 z (mem_connectedComponentIn hz)
  exact mem_closure_iff_seq_limit.mp (mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp ha))

/-- The BP topology implication, in `OpenModel` notation. `hsmall` and `hT` are the
size and triple-locus inputs of `BasicGeom`. The two remaining hypotheses are the
geometric link exclusions and the isolation of each fixed triangle type. -/
theorem exists_triangle_seams (M : OpenModel)
    (hsmall : ∀ i (s : Set ℂ), IsPreconnected s → s ⊆ supp M i → ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ 1)
    (hT : IsClosed (triple M) ∧ IsTotallyDisconnected (triple M))
    (ht : ∀ z, TriangleOnly (linkGraph M z)) (hisol : ∀ i j k, IsDiscrete (centers (linkGraph M) i j k)) :
    ∃ z ∈ window '' rimᶜ, ∃ i j k, StrongLink M (range window) z i j ∧
      StrongLink M (range window) z j k ∧ StrongLink M (range window) z k i := by
  let F (i : Digit) := window ⁻¹' supp M i
  let T := window ⁻¹' triple M
  let G (x : Square) := linkGraph M (window x)
  have hc i : IsClosed (F i) := isClosed_closure.preimage continuous_window
  have cover x : ∃ i, x ∈ F i := ⟨_,M.in_support (window x)⟩
  have htd : IsTotallyDisconnected T := isTotallyDisconnected_of_image continuous_window.continuousOn
    injective_window (fun s hs ↦ hT.2 s (hs.trans (image_preimage_subset _ _)))
  have hl (x : Square) (i j : Digit) (hij : i < j) (hx : x ∈ closure ((F i ∩ F j) \ T)) :
      (G x).Adj i j := by
    refine ⟨hij.ne, closure_mono ?_ (mem_closure_image continuous_window.continuousAt hx)⟩
    rintro _ ⟨a,ha,rfl⟩; exact pair_off_triple hij.ne ha.1.1 ha.1.2 ha.2
  obtain ⟨x,hx,i,j,k,h₁,h₂,h₃⟩ := exists_triangle_seams_square hc cover (noSpan_window hsmall)
    (hT.1.preimage continuous_window) htd G hl (fun i j ↦ (closed_link_edge M i j).preimage continuous_window)
    (fun x ↦ ht (window x)) (fun i j k ↦ (hisol i j k).preimage continuous_window.continuousOn injective_window)
  have H {a b : Digit} (h : (seamGraph F (G x) x).Adj a b) : StrongLink M (range window) (window x) a b :=
    ⟨h.1,nontrivial_window_component (not_subsingleton_iff.mp h.2)⟩
  exact ⟨window x,⟨x,hx,rfl⟩,i,j,k,H h₁,H h₂,H h₃⟩
end Window

end HNCat.Seams
