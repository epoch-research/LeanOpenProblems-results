import Submission.SplitApexRichColour

/-! # Reference-vertex averaging and the actual bad endpoint relation -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Rich
open Finset SimpleGraph OrientedTheta RootedPacking

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The reference vertex is position one, not a chosen endpoint or a host colour. -/
def referencePaths (F : ℕ → ℕ) (a : ℕ) (w : V) : Finset (Path G (a+1)) :=
  univ.filter (fun p => Bad G F (a+1) p ∧ p ⟨1,by omega⟩ = w)

def referencePairs (F : ℕ → ℕ) (a : ℕ) (w : V) : Finset (V × V) :=
  (referencePaths G F a w).image (fun p => (p.first,p.last))

@[simp] theorem mem_referencePaths (F : ℕ → ℕ) (a : ℕ) (w : V) (p : Path G (a+1)) :
    p ∈ referencePaths G F a w ↔ Bad G F (a+1) p ∧ p ⟨1,by omega⟩ = w := by
  simp [referencePaths]

/-- A fixed pair and reference position have at most `F a` candidates. -/
theorem reference_pair_card_le (F : ℕ → ℕ) (hF : F 1 = 1)
    (a : ℕ) (ha : 0 < a) (w : V) (e : V × V) :
    ((referencePaths G F a w).filter (fun p => (p.first,p.last) = e)).card ≤ F a := by
  let C := (referencePaths G F a w).filter (fun p => (p.first,p.last) = e)
  have hc : ∀ p ∈ C, p.first = e.1 ∧ p.last = e.2 ∧ Admissible G F (a+1) p := by
    intro p hp
    have hh := mem_filter.mp hp
    exact ⟨congrArg Prod.fst hh.2,congrArg Prod.snd hh.2,
      ((mem_referencePaths G _ _ _ _).mp hh.1).1.1⟩
  have hw : C.filter (fun p => p ⟨1,by omega⟩ = w) = C := by
    ext p
    simp only [mem_filter]
    exact and_iff_left_of_imp (fun hp => ((mem_referencePaths G _ _ _ _).mp (mem_filter.mp hp).1).2)
  have hh := fixed_role_product_bound G F (by omega) (a+1) 1 (by omega) (by omega) C e.1 e.2 w hc
  rw [hw,hF,one_mul, Nat.add_sub_cancel] at hh
  exact hh

theorem reference_paths_le_pairs (F : ℕ → ℕ) (hF : F 1 = 1)
    (a : ℕ) (ha : 0 < a) (w : V) :
    (referencePaths G F a w).card ≤ (referencePairs G F a w).card * F a := by
  apply card_le_mul_fibres (referencePaths G F a w) (referencePairs G F a w)
    (fun p : Path G (a+1) => (p.first,p.last)) (F a)
    (fun p hp => mem_image.mpr ⟨p,hp,rfl⟩)
  intro e _
  convert reference_pair_card_le G F hF a ha w e using 1
  congr 1
  ext p
  simp only [mem_filter]

/-- Every reference pair has two distinct endpoints avoiding `w`. -/
theorem reference_pair_properties (F : ℕ → ℕ) (a : ℕ) (ha : 0 < a) (w : V)
    (e : V × V) (he : e ∈ referencePairs G F a w) :
    e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w ∧ G.Adj w e.1 ∧
      ∃ p : Path G (a+1), Bad G F (a+1) p ∧ p.first = e.1 ∧ p.last = e.2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨hbad,hw⟩ := (mem_referencePaths G _ _ _ _).mp hp
  refine ⟨p.first_ne_last (by omega),?_,?_,?_,p,hbad,rfl,rfl⟩
  · intro he
    have hh := congrArg Fin.val (p.injective (he.trans hw.symm))
    change 0 = 1 at hh
    omega
  · intro he
    have hh := congrArg Fin.val (p.injective (he.trans hw.symm))
    change a+1 = 1 at hh
    omega
  · rw [←hw]
    exact (p.toHom.map_rel (show (pathGraph (a+2)).Adj 0 ⟨1,by omega⟩ by
      rw [pathGraph_adj]; exact Or.inl rfl)).symm

/-- The two reference domains have the sharp rooted sizes used by peeling. -/
theorem reference_domains (F : ℕ → ℕ) (a Δ : ℕ) (hmax : ∀ v, G.degree v ≤ Δ) (w : V) :
    ((referencePairs G F a w).image Prod.fst).card ≤ Δ ∧
      ((referencePairs G F a w).image Prod.snd).card ≤ Δ^a := by
  constructor
  · apply (card_le_card (show (referencePairs G F a w).image Prod.fst ⊆ G.neighborFinset w from ?_)).trans
      ((G.card_neighborFinset_eq_degree w).le.trans (hmax w))
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have hw := ((mem_referencePaths G _ _ _ _).mp hp).2
    apply (G.mem_neighborFinset _ _).mpr
    rw [←hw]
    exact (p.toHom.map_rel (show (pathGraph (a+2)).Adj 0 ⟨1,by omega⟩ by
      rw [pathGraph_adj]; exact Or.inl rfl)).symm
  · have hs : (referencePairs G F a w).image Prod.snd ⊆ (starting G a w).image Path.last := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      have hw := ((mem_referencePaths G _ _ _ _).mp hp).2
      refine mem_image.mpr ⟨p.subpath a 1 (by omega),?_,?_⟩
      · simpa only [mem_starting,Path.subpath_first] using hw
      · change p ⟨1+a,by omega⟩ = p (Fin.last (a+1))
        apply congrArg p
        apply Fin.ext
        simp [Nat.add_comm]
    exact (card_le_card hs).trans ((card_image_le).trans (starting_card_le G Δ hmax a w))

/-- The positive-size guards are explicit. A single actual reference vertex
carries the required endpoint mass; neither connectedness nor a host orientation
is used. -/
theorem reference_vertex_many_pairs [Nonempty V] (F : ℕ → ℕ) (hF : F 1 = 1)
    (a T d : ℕ) (ha : 0 < a) (hT : 0 < T)
    (hlarge : Fintype.card V*d^(a+1) ≤
      T*(univ.filter (Bad G F (a+1))).card) :
    ∃ w : V, d^(a+1) ≤ T*F a*(referencePairs G F a w).card := by
  let score (w : V) : ℝ := (referencePaths G F a w).card
  have hsum : (∑ w, score w) = ((univ.filter (Bad G F (a+1))).card : ℝ) := by
    have hh := sum_fibre_card (C := univ.filter (Bad G F (a+1)))
      (J := (univ : Finset V)) (fun p => p ⟨1,by omega⟩) (fun _ _ => mem_univ _)
    have hf (w : V) : ((univ.filter (Bad G F (a+1))).filter
        (fun p => p ⟨1,by omega⟩ = w)) = referencePaths G F a w := by
      ext p
      simp only [mem_filter,mem_univ,true_and,mem_referencePaths]
    simp_rw [hf] at hh
    dsimp only [score]
    exact_mod_cast hh
  obtain ⟨w,hw⟩ := exists_ge_average score
  refine ⟨w,?_⟩
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  change (∑ v, score v)/(Fintype.card V : ℝ) ≤ score w at hw
  rw [hsum] at hw
  have hw' := (div_le_iff₀ hn).mp hw
  have hlargeR : (Fintype.card V : ℝ)*(d:ℝ)^(a+1) ≤
      T*(univ.filter (Bad G F (a+1))).card := by exact_mod_cast hlarge
  have hbound : (d:ℝ)^(a+1) ≤ T*score w := by
    have ht0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hw' ht0]
  have hpairs : score w ≤ (referencePairs G F a w).card*F a := by
    dsimp only [score]
    exact_mod_cast reference_paths_le_pairs G F hF a ha w
  have hh : (d:ℝ)^(a+1) ≤ T*F a*(referencePairs G F a w).card := by
    nlinarith [mul_le_mul_of_nonneg_left hpairs (Nat.cast_nonneg T : (0:ℝ) ≤ T)]
  exact_mod_cast hh

/-- A forbidden reference vertex meets at most one whole interior. The
surviving candidates are chosen before the uniform role colouring. -/
theorem packing_avoid_reference {a L : ℕ} (p : Fin (L+2) → Path G (a+1))
    (x y w : V) (hx : x ≠ w) (hy : y ≠ w)
    (he : ∀ i, (p i).first = x ∧ (p i).last = y)
    (hd : Pairwise (fun i k => Disjoint (p i).interior (p k).interior)) :
    ∃ f : Fin L ↪ Fin (L+2), ∀ i, w ∉ (p (f i)).support := by
  let bad := univ.filter (fun i : Fin (L+2) => w ∈ (p i).support)
  have hb : bad.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    by_contra hik
    have hmem (l : Fin (L+2)) (hl : l ∈ bad) : w ∈ (p l).interior := by
      apply (Path.mem_interior _ _).mpr
      refine ⟨(Path.mem_support _ _).mp (mem_filter.mp hl).2,?_,?_⟩
      · rw [(he l).1]; exact hx.symm
      · rw [(he l).2]; exact hy.symm
    exact Finset.disjoint_left.mp (hd hik) (hmem i hi) (hmem k hk)
  let good := univ.filter (fun i : Fin (L+2) => w ∉ (p i).support)
  have hg : L ≤ good.card := by
    have hh := card_filter_add_card_filter_not (s := (univ : Finset (Fin (L+2))))
      (fun i => w ∈ (p i).support)
    change bad.card+good.card = univ.card at hh
    rw [card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin L) (β := good) (by simpa only [Fintype.card_fin,Fintype.card_coe] using hg)
  refine ⟨f.trans (Function.Embedding.subtype _),?_⟩
  intro i
  exact (mem_filter.mp (f i).property).2

/-- Every reference pair has its fixed admissible packing outside the same `w`. -/
theorem reference_pair_packing (F : ℕ → ℕ) (hF : F 1 = 1)
    (a L : ℕ) (ha : 0 < a)
    (hlarge : a^2*(L+1)*previousProduct F (a+1) ≤ F (a+1))
    (w : V) (e : V × V) (he : e ∈ referencePairs G F a w) :
    ∃ p : Fin L → Path G (a+1),
      (∀ i, (p i).first = e.1 ∧ (p i).last = e.2 ∧
        Admissible G F (a+1) (p i) ∧ w ∉ (p i).support) ∧
      Pairwise (fun i k => Disjoint (p i).interior (p k).interior) := by
  obtain ⟨hxy,hx,hy,_,r,hr,hr0,hr1⟩ := reference_pair_properties G F a ha w e he
  obtain ⟨p,hp⟩ := bad_pair_has_fixed_packing G F (by omega) a (L+2) ha r hr
    (by simpa only [show L+2-1 = L+1 by omega] using hlarge)
  let q := fun i => (p i).val
  have hqe (i) : (q i).first = e.1 ∧ (q i).last = e.2 := by
    obtain ⟨h0,h1,_⟩ := (mem_admFibre G _ _ _ _ _).mp (p i).property
    exact ⟨h0.trans hr0,h1.trans hr1⟩
  have hqd : Pairwise (fun i k => Disjoint (q i).interior (q k).interior) := by
    intro i k hik
    exact Finset.disjoint_coe.mp (hp hik)
  obtain ⟨f,hf⟩ := packing_avoid_reference G q e.1 e.2 w hx hy hqe hqd
  refine ⟨fun i => q (f i),?_,?_⟩
  · intro i
    refine ⟨(hqe _).1,(hqe _).2,?_,hf i⟩
    exact ((mem_admFibre G _ _ _ _ _).mp (p (f i)).property).2.2
  · intro i k hik
    exact hqd (fun hh => hik (f.injective hh))

end Erdos571.SplitApex.Rich
