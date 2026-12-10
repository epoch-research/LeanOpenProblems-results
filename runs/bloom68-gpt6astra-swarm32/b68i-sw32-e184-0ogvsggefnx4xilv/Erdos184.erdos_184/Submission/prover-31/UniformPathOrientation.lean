import Submission.UniformCycleLift

/-!
# Orienting stored path tokens without changing their footprints

A stored token is an unordered auxiliary edge but has a chosen original path
orientation. Reversing that path exchanges its terminals, preserves simplicity,
its full original edge footprint and all internal labels. These lemmas let a
selected auxiliary cycle orient its tokens coherently before applying
`UniformCycleLift.exists_cycle_of_labels`.
-/

namespace UniformCycleLift

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {l : ℕ}

/-- The footprint of one path token (with either orientation). -/
def tokenEdges (p : Fin (l + 1) → V) : Set (Sym2 V) :=
  Set.range (fun j : Fin l => s(p j.castSucc, p j.succ))

/-- The interior of one path token, excluding both terminals. -/
def tokenInterior (p : Fin (l + 1) → V) : Set V :=
  {x | ∃ j : Fin (l + 1), 0 < j.val ∧ j.val < l ∧ p j = x}

/-- Reverse a path's finite vertex sequence. -/
def reverseToken (p : Fin (l + 1) → V) : Fin (l + 1) → V := p ∘ Fin.rev

@[simp] theorem reverseToken_zero (p : Fin (l + 1) → V) :
    reverseToken p 0 = p (Fin.last l) := by simp [reverseToken]

@[simp] theorem reverseToken_last (p : Fin (l + 1) → V) :
    reverseToken p (Fin.last l) = p 0 := by simp [reverseToken]

@[simp] theorem reverseToken_reverseToken (p : Fin (l + 1) → V) :
    reverseToken (reverseToken p) = p := by ext j; simp [reverseToken]

theorem reverseToken_injective {p : Fin (l + 1) → V}
    (hp : Function.Injective p) : Function.Injective (reverseToken p) :=
  hp.comp Fin.rev_injective

theorem reverseToken_adj {p : Fin (l + 1) → V}
    (hp : ∀ j : Fin l, G.Adj (p j.castSucc) (p j.succ)) :
    ∀ j : Fin l, G.Adj (reverseToken p j.castSucc) (reverseToken p j.succ) := by
  intro j
  simpa only [reverseToken, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    using (hp j.rev).symm

@[simp] theorem tokenEdges_reverseToken (p : Fin (l + 1) → V) :
    tokenEdges (reverseToken p) = tokenEdges p := by
  ext e
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    simpa only [reverseToken, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ,
      Sym2.eq_swap] using hj
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    simpa only [reverseToken, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ,
      Fin.rev_rev, Sym2.eq_swap] using hj

@[simp] theorem tokenInterior_reverseToken (p : Fin (l + 1) → V) :
    tokenInterior (reverseToken p) = tokenInterior p := by
  ext x
  constructor
  · rintro ⟨j, hj0, hjl, hj⟩
    refine ⟨j.rev, ?_, ?_, hj⟩ <;> simp only [Fin.val_rev] <;> omega
  · rintro ⟨j, hj0, hjl, hj⟩
    refine ⟨j.rev, ?_, ?_, ?_⟩
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
    · simpa only [reverseToken, Function.comp_apply, Fin.rev_rev] using hj

/-- Traverse an unordered token from prescribed endpoint `a` to endpoint `b`.
The resulting path is the old path or its reversal; its edge and label footprints
are exactly unchanged. -/
theorem exists_oriented_token {a b : V} (p : Fin (l + 1) → V)
    (hkey : s(p 0, p (Fin.last l)) = s(a, b))
    (hpath : Function.Injective p)
    (hadj : ∀ j : Fin l, G.Adj (p j.castSucc) (p j.succ)) :
    ∃ q : Fin (l + 1) → V,
      q 0 = a ∧ q (Fin.last l) = b ∧ Function.Injective q ∧
      (∀ j : Fin l, G.Adj (q j.castSucc) (q j.succ)) ∧
      tokenEdges q = tokenEdges p ∧ tokenInterior q = tokenInterior p := by
  rcases Sym2.eq_iff.mp hkey with h | h
  · exact ⟨p, h.1, h.2, hpath, hadj, rfl, rfl⟩
  · refine ⟨reverseToken p, ?_, ?_, reverseToken_injective hpath,
      reverseToken_adj hadj, tokenEdges_reverseToken p, tokenInterior_reverseToken p⟩
    · simpa using h.2
    · simpa using h.1

/-- Family and single-token footprints use the same definition. -/
@[simp] theorem pathEdges_eq_tokenEdges {n : ℕ} (p : Fin n → Fin (l + 1) → V)
    (i : Fin n) : pathEdges p i = tokenEdges (p i) := rfl

@[simp] theorem pathInterior_eq_tokenInterior {n : ℕ} (p : Fin n → Fin (l + 1) → V)
    (i : Fin n) : pathInterior p i = tokenInterior (p i) := rfl

open scoped Classical in
/-- The finite original-edge footprint of a single token. -/
noncomputable def tokenEdgeFinset (p : Fin (l + 1) → V) : Finset (Sym2 V) :=
  Finset.univ.image (fun j : Fin l => s(p j.castSucc, p j.succ))

open scoped Classical in
@[simp] theorem coe_tokenEdgeFinset (p : Fin (l + 1) → V) :
    (tokenEdgeFinset p : Set (Sym2 V)) = tokenEdges p := by
  ext e
  simp [tokenEdgeFinset, tokenEdges]

open scoped Classical in
theorem tokenEdgeFinset_card_le (p : Fin (l + 1) → V) :
    (tokenEdgeFinset p).card ≤ l := by
  classical
  simpa only [tokenEdgeFinset, Finset.card_univ, Fintype.card_fin] using
    Finset.card_image_le (s := Finset.univ) (f := fun j : Fin l => s(p j.castSucc, p j.succ))

/-- Distinct successive edges of a simple path are distinct unordered edges. -/
theorem token_edges_injective {p : Fin (l + 1) → V} (hp : Function.Injective p) :
    Function.Injective (fun j : Fin l => s(p j.castSucc, p j.succ)) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact Fin.castSucc_injective l (hp h.1)
  · have h₁ := congrArg Fin.val (hp h.1)
    have h₂ := congrArg Fin.val (hp h.2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

open scoped Classical in
@[simp] theorem tokenEdgeFinset_card {p : Fin (l + 1) → V} (hp : Function.Injective p) :
    (tokenEdgeFinset p).card = l := by
  rw [tokenEdgeFinset, Finset.card_image_of_injective _ (token_edges_injective hp)]
  simp

open scoped Classical in
/-- A finite label set containing exactly the internal vertices. -/
noncomputable def tokenInteriorFinset (p : Fin (l + 1) → V) : Finset V :=
  (Finset.Ioo (0 : Fin (l + 1)) (Fin.last l)).image p

open scoped Classical in
@[simp] theorem coe_tokenInteriorFinset (p : Fin (l + 1) → V) :
    (tokenInteriorFinset p : Set V) = tokenInterior p := by
  ext x
  simp only [tokenInteriorFinset, Finset.mem_coe, Finset.mem_image, Finset.mem_Ioo,
    tokenInterior, Set.mem_ofPred_eq, Fin.lt_def, Fin.val_zero, Fin.val_last, and_assoc]

open scoped Classical in
theorem tokenInteriorFinset_card_le (p : Fin (l + 1) → V) :
    (tokenInteriorFinset p).card ≤ l - 1 := by
  have h := Finset.card_image_le (s := Finset.Ioo (0 : Fin (l + 1)) (Fin.last l)) (f := p)
  simpa only [tokenInteriorFinset, Fin.card_Ioo, Fin.val_zero, Fin.val_last, Nat.sub_zero] using h

open scoped Classical in
@[simp] theorem tokenInteriorFinset_card {p : Fin (l + 1) → V} (hp : Function.Injective p) :
    (tokenInteriorFinset p).card = l - 1 := by
  rw [tokenInteriorFinset, Finset.card_image_of_injective _ hp]
  simp [Fin.card_Ioo]

open scoped Classical in
/-- Direct graph-engine API: tokens are stored with unordered endpoint keys and
arbitrary original path orientations. A selected auxiliary cycle determines
coherent orientations without changing any original-edge footprint or label. -/
theorem exists_cycle_of_unordered_tokens [Fintype V] {T : Type*} {n : ℕ}
    (hn : 3 ≤ n) (hl : 0 < l) (e : Fin n → T) (terminal : Fin n → V)
    (p : T → Fin (l + 1) → V) (labels : T → Set V)
    (hterm : Function.Injective terminal)
    (hkey : ∀ i, s(p (e i) 0, p (e i) (Fin.last l)) =
      s(terminal i, terminal (finRotate n i)))
    (hpath : ∀ i, Function.Injective (p (e i)))
    (hadj : ∀ i (j : Fin l), G.Adj (p (e i) j.castSucc) (p (e i) j.succ))
    (hlabels : ∀ i, tokenInterior (p (e i)) ⊆ labels (e i))
    (hdisj : Pairwise (fun i j => Disjoint (labels (e i)) (labels (e j))))
    (havoid : ∀ i j, terminal j ∉ labels (e i)) :
    ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = ⋃ i, tokenEdges (p (e i)) ∧ H.coe.edgeFinset.card = n * l := by
  classical
  have ho := fun i => exists_oriented_token (p (e i)) (hkey i) (hpath i) (hadj i)
  choose q hzero hlast hsimple hadj' hedges hinterior using ho
  have hstart : Function.Injective (fun i => q i 0) := by
    intro i j hij
    apply hterm
    simpa only [hzero] using hij
  have hclose : ∀ i, q i (Fin.last l) = q (finRotate n i) 0 := by
    intro i
    rw [hlast, hzero]
  have hlab : ∀ i, pathInterior q i ⊆ labels (e i) := by
    intro i
    rw [pathInterior_eq_tokenInterior, hinterior]
    exact hlabels i
  have hav : ∀ i j, q j 0 ∉ labels (e i) := by simpa only [hzero] using havoid
  obtain ⟨H, hH, he, hc⟩ := exists_cycle_of_labels hn hl q (labels ∘ e)
    hsimple hstart hclose hadj' hlab hdisj hav
  refine ⟨H, hH, ?_, hc⟩
  simpa only [pathEdges_eq_tokenEdges, hedges] using he

open scoped Classical in
/-- The unordered-token lifting API with a finite `biUnion` edge ledger. -/
theorem exists_cycle_of_unordered_tokens_finset [Fintype V] {T : Type*} {n : ℕ}
    (hn : 3 ≤ n) (hl : 0 < l) (e : Fin n → T) (terminal : Fin n → V)
    (p : T → Fin (l + 1) → V) (labels : T → Set V)
    (hterm : Function.Injective terminal)
    (hkey : ∀ i, s(p (e i) 0, p (e i) (Fin.last l)) =
      s(terminal i, terminal (finRotate n i)))
    (hpath : ∀ i, Function.Injective (p (e i)))
    (hadj : ∀ i (j : Fin l), G.Adj (p (e i) j.castSucc) (p (e i) j.succ))
    (hlabels : ∀ i, tokenInterior (p (e i)) ⊆ labels (e i))
    (hdisj : Pairwise (fun i j => Disjoint (labels (e i)) (labels (e j))))
    (havoid : ∀ i j, terminal j ∉ labels (e i)) :
    ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = (Finset.univ.biUnion (fun i => tokenEdgeFinset (p (e i))) : Set (Sym2 V)) ∧
      H.coe.edgeFinset.card = n * l := by
  obtain ⟨H, hH, he, hc⟩ := exists_cycle_of_unordered_tokens hn hl e terminal p labels
    hterm hkey hpath hadj hlabels hdisj havoid
  exact ⟨H, hH, by simpa only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
    Set.iUnion_true, coe_tokenEdgeFinset] using he, hc⟩

end UniformCycleLift
