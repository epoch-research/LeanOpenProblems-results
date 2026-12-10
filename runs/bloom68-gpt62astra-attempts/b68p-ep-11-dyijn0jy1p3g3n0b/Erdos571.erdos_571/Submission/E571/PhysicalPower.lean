import Submission.E571.PhysicalCore

/-! # Finite labels and clean powers of the actual physical tree

The private labels are exactly the cell centers and the bond interiors.
`finPower_isContained_of_fullAmple` needs only `(t-1)` private tuples' worth
of avoidance, since each new row is already injective on its own roots.
-/

noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper

theorem Ample.mono_threshold {P R V : Type*} {T : SimpleGraph P} {pos : R → P}
    {G : SimpleGraph V} {v : R → V} {m n : ℕ} (h : Ample T pos G n v) (hm : m ≤ n) :
    Ample T pos G m v := fun s hs => h s (hs.trans hm)

namespace PhysicalPacking

/-- Make one choice per index, with pairwise disjoint footprints, also missing
`reserved`. The condition is on the largest ban sent to a *single* choice. -/
theorem select_fresh {I C V : Type*} [Fintype I] (ok : I → C → Prop) (foot : C → Finset V)
    (reserved : Finset V) {L A : ℕ} (size : ∀ c, (foot c).card ≤ L)
    (budget : reserved.card + (Fintype.card I - 1) * L ≤ A)
    (pick : ∀ i (s : Finset V), s.card ≤ A → ∃ c, ok i c ∧ Disjoint (foot c) s) :
    ∃ f : I → C, (∀ i, ok i (f i) ∧ Disjoint (foot (f i)) reserved) ∧
      Pairwise fun i j => Disjoint (foot (f i)) (foot (f j)) := by
  classical
  have build (s : Finset I) : ∃ f : I → C,
      (∀ i ∈ s, ok i (f i) ∧ Disjoint (foot (f i)) reserved) ∧
      (s : Set I).PairwiseDisjoint (fun i => foot (f i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i => (pick i ∅ (by simp)).choose, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,hd⟩ := ih
      let used := s.biUnion (fun j => foot (f j))
      have hs := (insert i s).card_le_univ
      rw [Finset.card_insert_of_notMem hi] at hs
      have hu : used.card ≤ (Fintype.card I - 1) * L :=
        (card_biUnion_le_card_mul s _ L (fun j _ => size (f j))).trans (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨c,hc,ha⟩ := pick i (reserved ∪ used) ((card_union_le ..).trans ((Nat.add_le_add_left hu _).trans budget))
      obtain ⟨hr,hu'⟩ := disjoint_union_right.mp ha
      let g (j : I) := if j = i then c else f j
      have hg {j : I} (hj : j ∈ s) : g j = f j := if_neg (show j ≠ i from fun e => hi (e ▸ hj))
      refine ⟨g, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [g, if_true] using And.intro hc hr
        · simpa only [hg hj] using hf j hj
      · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi]
        refine ⟨fun a ha b hb hn => ?_, fun j hj => ?_⟩
        · change Disjoint (foot (g a)) (foot (g b)); rw [hg ha, hg hb]; exact hd ha hb hn
        · simp only [g, if_pos rfl, if_neg (show j ≠ i from fun e => hi (e ▸ hj))]
          exact disjoint_of_subset_right (fun _ hn => mem_biUnion.mpr ⟨j,hj,hn⟩) hu'
  obtain ⟨f,hf,hd⟩ := build univ
  exact ⟨f,fun i => hf i (mem_univ _),fun i j hn => hd (mem_univ i) (mem_univ j) hn⟩

end PhysicalPacking

namespace Kernel
open Trees
variable (K : Kernel) {k : ℕ}

/-- Cell centers (not their short roots), and the interior of each long bond. -/
abbrev Private (k : ℕ) := {x // K.IsCell x} ⊕ K.D.edgeSet × PathTools.Cut k

def privatePos (k : ℕ) : K.Private k → K.Role k
  | .inl c => K.center k c
  | .inr (e,j) => K.middle k e j

@[simp] theorem privatePos_cell (k : ℕ) (c : {x // K.IsCell x}) :
    K.privatePos k (.inl c) = K.center k c := rfl
@[simp] theorem privatePos_middle (k : ℕ) (e : K.D.edgeSet) (j : PathTools.Cut k) :
    K.privatePos k (.inr (e,j)) = K.middle k e j := rfl

/-- Split *all* roles into roots and privates. No arbitrary choices in this split. -/
def roleEquiv (k : ℕ) : K.A ⊕ K.Private k ≃ K.Role k where
  toFun := Sum.elim (K.anchor k) (K.privatePos k)
  invFun
    | .inl x => if h : K.IsCell x then .inr (.inl ⟨x,h⟩) else .inl x
    | .inr (.inl c) => .inl c.val
    | .inr (.inr p) => .inr (.inr p)
  left_inv := by
    rintro (x | c | ⟨e,j⟩)
    · by_cases hx : K.IsCell x <;> simp [anchor, hx]
    · simp [c.prop]
    · rfl
  right_inv := by
    rintro (x | c | ⟨e,j⟩)
    · by_cases hx : K.IsCell x <;> simp [hx]
    · exact K.anchor_cell k c
    · rfl

@[simp] theorem roleEquiv_inl (k : ℕ) (x : K.A) : K.roleEquiv k (.inl x) = K.anchor k x := rfl
@[simp] theorem roleEquiv_inr (k : ℕ) (p : K.Private k) : K.roleEquiv k (.inr p) = K.privatePos k p := rfl

theorem privatePos_injective (k : ℕ) : Injective (K.privatePos k) :=
  (K.roleEquiv k).injective.comp Sum.inr_injective

@[simp] theorem anchor_ne_privatePos (k : ℕ) (x : K.A) (p : K.Private k) : K.anchor k x ≠ K.privatePos k p :=
  (K.roleEquiv k).injective.ne Sum.inl_ne_inr

@[simp] theorem privatePos_notMem_range_anchor (k : ℕ) (p : K.Private k) : K.privatePos k p ∉ Set.range (K.anchor k) :=
  fun ⟨x,hx⟩ => K.anchor_ne_privatePos k x p hx

theorem exists_private_of_notMem_range_anchor {r : K.Role k} (h : r ∉ Set.range (K.anchor k)) :
    ∃ p, K.privatePos k p = r := by
  obtain ⟨x | p,he⟩ := (K.roleEquiv k).surjective r
  · exact (h ⟨x,he⟩).elim
  · exact ⟨p,he⟩

theorem card_private (hk : 0 < k) : Nat.card (K.Private k) = K.physicalEdges k - K.bonds := by
  have h := (Nat.card_congr (K.roleEquiv k)).trans (K.card_role hk)
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := K.A), card_nodes] at h; omega

/-- Number just the roots, or just the privates, never mixing the two sorts. -/
def rootIndex : K.A ≃ Fin (K.bonds+1) := Fintype.equivFinOfCardEq K.card_nodes

def privateIndex (hk : 0 < k) : K.Private k ≃ Fin (K.physicalEdges k - K.bonds) :=
  Finite.equivFinOfCardEq (K.card_private hk)

def labelEquiv (hk : 0 < k) : Fin (K.bonds+1) ⊕ Fin (K.physicalEdges k - K.bonds) ≃ K.Role k :=
  (K.rootIndex.symm.sumCongr (K.privateIndex hk).symm).trans (K.roleEquiv k)

@[simp] theorem labelEquiv_inl (hk : 0 < k) (r : Fin (K.bonds+1)) :
    K.labelEquiv hk (.inl r) = K.anchor k (K.rootIndex.symm r) := rfl
@[simp] theorem labelEquiv_inr (hk : 0 < k) (p : Fin (K.physicalEdges k - K.bonds)) :
    K.labelEquiv hk (.inr p) = K.privatePos k ((K.privateIndex hk).symm p) := rfl

/-- The counted finite rooted graph, not a graph having merely the same counts. -/
def rootedPhys (hk : 2 ≤ k) : RootedGraph (Fin (K.bonds+1)) (Fin (K.physicalEdges k - K.bonds)) where
  graph := (K.phys k).comap (K.labelEquiv (by omega : 0 < k))
  roots_independent r s := K.anchor_independent hk _ _

def rootedPhysIso (hk : 2 ≤ k) : (K.rootedPhys hk).graph ≃g K.phys k where
  toEquiv := K.labelEquiv (by omega)
  map_rel_iff' := Iff.rfl

@[simp] theorem rootedPhysIso_apply (hk : 2 ≤ k) (v) :
    K.rootedPhysIso hk v = K.labelEquiv (by omega : 0 < k) v := rfl

theorem rootedPhys_isTree (hk : 2 ≤ k) : (K.rootedPhys hk).graph.IsTree :=
  (K.rootedPhysIso hk).isTree_iff.mpr (K.phys_isTree (by omega))

@[simp] theorem rootedPhys_card_edges (hk : 2 ≤ k) : Nat.card (K.rootedPhys hk).graph.edgeSet = K.physicalEdges k :=
  (Nat.card_congr (K.rootedPhysIso hk).mapEdgeSet).trans (K.phys_card_edges (by omega))

variable {V : Type*} {G : SimpleGraph V} {t N : ℕ} {v : K.A → V}

/-- Assemble physical copies sharing exactly their anchors. The root injection
is explicit, so this works even at `t=0`. Only cross-row *private* collisions
need to be ruled out: a row's own `Copy` already separates it from every root. -/
theorem finPower_isContained_of_copies (hk : 2 ≤ k) (hv : Injective v)
    (f : Fin t → (K.phys k).Copy G) (roots : ∀ i x, f i (K.anchor k x) = v x)
    (apart : ∀ i j, i ≠ j → ∀ p q, f i (K.privatePos k p) ≠ f j (K.privatePos k q)) :
    ((K.rootedPhys hk).finPower t).IsContained G := by
  let T := K.rootedPhys hk
  let R := fun r => v (K.rootIndex.symm r)
  let P := fun i p => f i (K.privatePos k ((K.privateIndex (by omega : 0 < k)).symm p))
  apply ((T.finPowerIso t).symm.isContained).trans
  apply (T.power_isContained_iff G t).mpr
  refine ⟨R,P,Sum.elim_injective.mpr ⟨hv.comp K.rootIndex.symm.injective, ?_, ?_⟩, ?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ he
    obtain rfl : i = j := by by_contra hn; exact apart i j hn _ _ he
    exact Prod.ext rfl ((K.privateIndex _).symm.injective ((K.privatePos_injective k) ((f i).injective he)))
  · rintro r ⟨i,p⟩ he
    exact K.anchor_ne_privatePos k _ _ ((f i).injective ((roots i _).trans he))
  · intro i a b hab
    have row (a) : Sum.elim R (P i) a = f i (K.rootedPhysIso hk a) := by
      cases a with
      | inl r => exact (roots i _).symm
      | inr p => rfl
    rw [row,row]; exact (f i).toHom.map_adj ((K.rootedPhysIso hk).map_rel_iff.mpr hab)

theorem FullAmple.mono_threshold {M : ℕ} (h : K.FullAmple k G N v) (hm : M ≤ N) : K.FullAmple k G M v :=
  Ample.mono_threshold h hm

theorem fullAmple_injective (h : K.FullAmple k G N v) : Injective v := by
  obtain ⟨f,hf,_⟩ := h ∅ (by simp)
  exact fun x y he => K.anchor_injective k (f.injective ((hf x).trans (he.trans (hf y).symm)))

/-- A budget for `t` disjoint petals. Each earlier row costs exactly its number
of private labels, not the order of the host. -/
def powerBudget (k t : ℕ) : ℕ := (t-1) * (K.physicalEdges k - K.bonds)

theorem finPower_isContained_of_fullAmple (hk : 2 ≤ k) (hN : K.powerBudget k t ≤ N)
    (h : K.FullAmple k G N v) : ((K.rootedPhys hk).finPower t).IsContained G := by
  classical
  let foot (c : (K.phys k).Copy G) := univ.image (fun p => c (K.privatePos k p))
  let ok (_ : Fin t) (c : (K.phys k).Copy G) := ∀ x, c (K.anchor k x) = v x
  have budget : (∅ : Finset V).card + (Fintype.card (Fin t)-1)*(K.physicalEdges k-K.bonds) ≤ N := by
    simpa only [powerBudget, card_empty, Fintype.card_fin, Nat.zero_add] using hN
  obtain ⟨f,hf,hd⟩ := PhysicalPacking.select_fresh ok foot ∅ (L := K.physicalEdges k - K.bonds)
    (fun c => card_image_le.trans (by rw [card_univ, ← Nat.card_eq_fintype_card, K.card_private (by omega)])) budget (by
      intro i s hs
      obtain ⟨c,hr,ha⟩ := h s hs
      refine ⟨c,hr,disjoint_left.mpr ?_⟩
      intro w hw; obtain ⟨p,_,rfl⟩ := mem_image.mp hw
      exact ha _ (K.privatePos_notMem_range_anchor k p))
  refine K.finPower_isContained_of_copies hk (K.fullAmple_injective h) f (fun i => (hf i).1) ?_
  intro i j hij p q he
  exact disjoint_left.mp (hd hij) (mem_image_of_mem _ (mem_univ p)) (he ▸ mem_image_of_mem _ (mem_univ q))

theorem finPower_isContained_of_exists_fullAmple (hk : 2 ≤ k) (hN : K.powerBudget k t ≤ N)
    (h : ∃ v, K.FullAmple k G N v) : ((K.rootedPhys hk).finPower t).IsContained G :=
  h.elim fun _ hv => K.finPower_isContained_of_fullAmple hk hN hv

theorem not_fullAmple_of_free (hk : 2 ≤ k) (hN : K.powerBudget k t ≤ N)
    (hf : ((K.rootedPhys hk).finPower t).Free G) (v : K.A → V) : ¬K.FullAmple k G N v :=
  fun h => hf (K.finPower_isContained_of_fullAmple hk hN h)

theorem no_fullAmple_of_free (hk : 2 ≤ k) (hN : K.powerBudget k t ≤ N)
    (hf : ((K.rootedPhys hk).finPower t).Free G) : ¬ ∃ v, K.FullAmple k G N v :=
  fun h => hf (K.finPower_isContained_of_exists_fullAmple hk hN h)

end Kernel
end Erdos571.Upper
