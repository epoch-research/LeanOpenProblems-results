import Submission.EG184.Approx184Integration

/-! # Cut splitting at the local CFS scale
Splitting a block of order `m` along a deficient cut deletes fewer than
`16 m^(8/9) min(a,b)` edges. A constant times the potential `m^(17/9)` pays
this loss and the two child potentials: the smaller shore has order at most
`m/2`. Thus no global `log n` is needed. -/
open SimpleGraph
open scoped Classical

namespace EG184Work.CFS
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def lost (S : Finset V) (P : Finset (Finset V)) :=
  G.edgeFinset.filter fun e ↦ Internal S e ∧ ∀ T ∈ P, ¬ Internal T e

private theorem internal_pair {V : Type*} {X : Finset V} {x y : V} :
    Internal X s(x,y) ↔ x ∈ X ∧ y ∈ X :=
  ⟨fun h ↦ ⟨h x (Sym2.mem_mk_left ..), h y (Sym2.mem_mk_right ..)⟩,
    fun h _z hz ↦ (Sym2.mem_iff.mp hz).elim (fun e ↦ e ▸ h.1) (fun e ↦ e ▸ h.2)⟩

/-- Arithmetic of one deficient cut, symmetric in the two shores. -/
private theorem cut_charge {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a+b=n) :
    64*(a^(8/9:ℝ)*a) + 64*(b^(8/9:ℝ)*b) + 16*n^(8/9:ℝ)*min a b ≤ 64*(n^(8/9:ℝ)*n) := by
  have coeff : (4/3:ℝ) ≤ (2:ℝ)^(8/9:ℝ) := calc
    _ ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg 2]
    _ ≤ _ := by rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
  have one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=n) (hle : x ≤ y) :
      64*(x^(8/9:ℝ)*x) + 64*(y^(8/9:ℝ)*y) + 16*n^(8/9:ℝ)*x ≤ 64*(n^(8/9:ℝ)*n) := by
    have h1 := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0:ℝ)≤2) hx) (by linarith : 2*x ≤ n)
        (by norm_num : (0:ℝ)≤8/9)
    rw [Real.mul_rpow (by norm_num) hx] at h1
    have h2 := (mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg hx _)).trans h1
    have h3 := Real.rpow_le_rpow hy (by linarith : y ≤ n) (by norm_num : (0:ℝ)≤8/9)
    nlinarith [mul_le_mul_of_nonneg_right h2 hx, mul_le_mul_of_nonneg_right h3 hy,
      congrArg (fun z ↦ n^(8/9:ℝ) * z) hs]
  rcases le_total a b with h | h
  · simpa [min_eq_left h] using one ha hb hn h
  · simpa only [min_eq_right h, add_comm (64*(a^(8/9:ℝ)*a))] using one hb ha (by linarith) h

private abbrev leftSide (S : Finset V) (X : Finset (S : Set V)) : Finset V :=
  X.map (Function.Embedding.subtype (· ∈ S))

omit [Fintype V] in
private theorem mem_side (S : Finset V) (X : Finset (S : Set V)) (z : (S : Set V)) :
    z.val ∈ leftSide S X ↔ z ∈ X := by
  constructor
  · intro h; obtain ⟨a,ha,he⟩ := Finset.mem_map.mp h
    exact (show a=z from Subtype.ext he) ▸ ha
  · exact fun h ↦ Finset.mem_map.mpr ⟨z,h,rfl⟩

/-- Accounting identity in inequality form. In the crossing case orient the
undirected edge from `X` to `Xᶜ` before charging it to the cut. -/
private theorem lost_split (S : Finset V) (X : Finset (S : Set V)) (P Q : Finset (Finset V)) :
    (lost G S (P ∪ Q)).card ≤ (lost G (leftSide S X) P).card + (lost G (leftSide S Xᶜ) Q).card +
      (Rel.interedges (G.induce (S : Set V)).Adj X Xᶜ).card := by
  classical
  let cut := Rel.interedges (G.induce (S : Set V)).Adj X Xᶜ
  let edge (z : ↥(S : Set V) × ↥(S : Set V)) := s(z.1.val,z.2.val)
  have sub : lost G S (P ∪ Q) ⊆ lost G (leftSide S X) P ∪ lost G (leftSide S Xᶜ) Q ∪ cut.image edge := by
    intro e he
    obtain ⟨heG, hS, hmiss⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | h x y =>
    obtain ⟨hx,hy⟩ := internal_pair.mp hS
    let x' : (S : Set V) := ⟨x,hx⟩
    let y' : (S : Set V) := ⟨y,hy⟩
    have hadj : (G.induce (S : Set V)).Adj x' y' := (show G.Adj x y from mem_edgeFinset.mp heG)
    by_cases hX : x' ∈ X <;> by_cases hY : y' ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG,
        internal_pair.mpr ⟨(mem_side S X x').mpr hX, (mem_side S X y').mpr hY⟩,
        fun T hT ↦ hmiss T (Finset.mem_union_left _ hT)⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x',y'),
        Rel.mk_mem_interedges_iff.mpr ⟨hX, Finset.mem_compl.mpr hY, hadj⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y',x'),
        Rel.mk_mem_interedges_iff.mpr ⟨hY, Finset.mem_compl.mpr hX, hadj.symm⟩, Sym2.eq_swap⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heG,
        internal_pair.mpr ⟨(mem_side S Xᶜ x').mpr (Finset.mem_compl.mpr hX),
          (mem_side S Xᶜ y').mpr (Finset.mem_compl.mpr hY)⟩, fun T hT ↦ hmiss T (Finset.mem_union_right _ hT)⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add
    (Finset.card_union_le ..) Finset.card_image_le))

private abbrev Good (S : Finset V) : Prop :=
  CutExpansion (G.induce (S : Set V)) (16*(S.card:ℝ)^(8/9:ℝ))

/-- Relative version on a set of ambient labels, so recursion never requires
identifying nested subtypes of vertices. -/
private theorem split_set (S : Finset V) : ∃ P : Finset (Finset V),
    (∀ T ∈ P, T ⊆ S ∧ Good G T) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
    (∑ T ∈ P, T.card) ≤ S.card ∧ ((lost G S P).card : ℝ) ≤ 64*((S.card:ℝ)^(8/9:ℝ) * S.card) := by
  classical
  by_cases hs : Good G S
  · refine ⟨{S}, by simpa using And.intro (Finset.Subset.rfl (s := S)) hs, by simp, by simp, ?_⟩
    have hz : lost G S {S} = ∅ := by ext e; simp [lost]
    rw [hz]; simp; positivity
  · change ¬∀ X : Finset (S : Set V), _ at hs
    push Not at hs
    obtain ⟨X,hX⟩ := hs
    let A := leftSide S X
    let B := leftSide S Xᶜ
    have ha : A.card = X.card := Finset.card_map ..
    have hb : B.card = Xᶜ.card := Finset.card_map ..
    have htotal : A.card+B.card=S.card := by
      rw [ha, hb, Finset.card_add_card_compl]; exact Fintype.card_coe _
    have hcut : ((Rel.interedges (G.induce (S:Set V)).Adj X Xᶜ).card : ℝ) <
        16*(S.card:ℝ)^(8/9:ℝ)*(min A.card B.card : ℕ) := by
      simp only [ha, hb, Finset.card_compl]
      simp only [Finset.card_compl] at hX
      convert hX using 1 <;> congr!
    have hpos : 0 < min A.card B.card := by
      by_contra! hn
      rw [show min A.card B.card = 0 by omega] at hcut; norm_num at hcut
      exact (Nat.cast_nonneg _).not_gt hcut
    have halt : A.card < S.card := by omega
    have hblt : B.card < S.card := by omega
    have subA : A ⊆ S := by rintro _ he; obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp he; exact v.prop
    have subB : B ⊆ S := by rintro _ he; obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp he; exact v.prop
    have hdis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      let v' : (S : Set V) := ⟨v,subA hv⟩
      exact (Finset.mem_compl.mp ((mem_side S Xᶜ v').mp hv')) ((mem_side S X v').mp hv)
    obtain ⟨P,hP,hdP,hmP,hlP⟩ := split_set A
    obtain ⟨Q,hQ,hdQ,hmQ,hlQ⟩ := split_set B
    refine ⟨P∪Q, ?_, ?_, ?_, ?_⟩
    · intro T hT; rcases Finset.mem_union.mp hT with h | h
      · exact ⟨(hP T h).1.trans subA, (hP T h).2⟩
      · exact ⟨(hQ T h).1.trans subB, (hQ T h).2⟩
    · rw [Finset.coe_union]; apply hdP.union hdQ
      intro T hT R hR _; exact hdis.mono (hP T hT).1 (hQ R hR).1
    · have heq := Finset.sum_union_inter (f := fun X : Finset V ↦ X.card) (s₁ := P) (s₂ := Q)
      omega
    · have hcross := lost_split G S X P Q
      have hcross' : ((lost G S (P∪Q)).card : ℝ) ≤ (lost G A P).card + (lost G B Q).card +
          ((Rel.interedges (G.induce (S:Set V)).Adj X Xᶜ).card : ℝ) := by exact_mod_cast hcross
      have hcalc := cut_charge (Nat.cast_nonneg (α := ℝ) A.card) (Nat.cast_nonneg (α := ℝ) B.card)
        (by exact_mod_cast htotal : (A.card:ℝ)+B.card=S.card)
      rw [Nat.cast_min] at hcut
      exact hcross'.trans ((add_le_add (add_le_add hlP hlQ) hcut.le).trans hcalc)
termination_by S.card

/-- Actual partition at the local threshold. The global edge loss is at most
`64 n^(17/9)`, also for `n=0`. -/
theorem cfs_split : CutSplit 16 (17/9) := by
  classical
  refine ⟨64, fun {V} inst G ↦ ?_⟩
  obtain ⟨P,hP,hsep,hmass,hlost⟩ := split_set G Finset.univ
  let idx := P.equivFin.symm
  let S (i : Fin P.card) := (idx i).val
  have hs (i) : S i ∈ P := (idx i).prop
  have pair : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    hsep (hs i) (hs j) (fun eq ↦ hij (idx.injective (Subtype.ext eq)))
  have hm : ∑ i, (S i).card ≤ Fintype.card V := calc
    _ = ∑ T ∈ P, T.card := (idx.sum_comp (fun T : P ↦ T.val.card)).trans (Finset.sum_coe_sort ..)
    _ ≤ _ := by simpa using hmass
  refine ⟨P.card, S, pair, hm, ?_, fun i ↦ (hP _ (hs i)).2⟩
  have sub : (G \ blockUnion G S).edgeFinset ⊆ lost G Finset.univ P := by
    intro e he
    have hh := mem_edgeFinset.mp he
    rw [edgeSet_sdiff] at hh
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hh.1, fun _ _ ↦ Finset.mem_univ _, ?_⟩
    intro T hT hTI
    let i := P.equivFin ⟨T,hT⟩
    have eq : S i = T := by simp [S,idx,i]
    apply hh.2
    rw [blockUnion, edgeSet_iSup]; apply Set.mem_iUnion.mpr ⟨i, ?_⟩
    induction e using Sym2.ind with | h x y =>
    obtain ⟨hx,hy⟩ := internal_pair.mp hTI
    exact (map_adj ..).mpr ⟨⟨x,eq ▸ hx⟩, ⟨y,eq ▸ hy⟩, (show G.Adj x y from hh.1), rfl, rfl⟩
  have hcard := (Nat.cast_le.mpr (Finset.card_le_card sub) :
    ((G \ blockUnion G S).edgeFinset.card:ℝ) ≤ (lost G Finset.univ P).card).trans hlost
  simpa only [Finset.card_univ, show (17/9:ℝ) = 8/9+1 by norm_num,
    Real.rpow_add_one' (Nat.cast_nonneg _) (by norm_num : (8/9:ℝ)+1 ≠ 0), Nat.cast_ofNat] using hcard

end EG184Work.CFS
