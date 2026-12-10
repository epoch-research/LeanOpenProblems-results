import FormalConjecturesUtil

/-! Counts of tuple walks and of walks with prescribed intermediate vertices. -/

open SimpleGraph Finset
open scoped Classical
namespace Lac713.WalkTuples
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type*} (G : SimpleGraph V)

abbrev Tuple (V : Type*) (l : ℕ) := Fin (l+1) → V

def IsWalk {l : ℕ} (w : Tuple V l) : Prop :=
  ∀ i : Fin l, G.Adj (w i.castSucc) (w i.succ)

/-- Reconstruct the mathlib walk represented by an indexed tuple. -/
noncomputable def realize {l : ℕ} (w : Tuple V l) (hw : IsWalk G w) : G.Walk (w 0) (w (Fin.last l)) := by
  have hn : List.ofFn w ≠ [] := List.ne_nil_of_length_pos (by simp)
  have hc : (List.ofFn w).IsChain G.Adj := List.isChain_ofFn.mpr (fun i hi => hw ⟨i,by omega⟩)
  exact (Walk.ofSupport (List.ofFn w) hn hc).copy (List.head_ofFn hn) (List.getLast_ofFn_succ w)

@[simp] theorem realize_support {l : ℕ} (w : Tuple V l) (hw : IsWalk G w) :
    (realize G w hw).support = List.ofFn w := by simp only [realize, Walk.support_copy, Walk.support_ofSupport]

@[simp] theorem realize_length {l : ℕ} (w : Tuple V l) (hw : IsWalk G w) :
    (realize G w hw).length = l := by simp only [realize, Walk.length_copy, Walk.length_ofSupport, List.length_ofFn, Nat.add_sub_cancel]

@[simp] theorem realize_getVert {l : ℕ} (w : Tuple V l) (hw : IsWalk G w) (i : Fin (l+1)) :
    (realize G w hw).getVert i.val = w i := by
  rw [Walk.getVert_eq_support_getElem (realize G w hw) (by rw [realize_length]; omega)]
  simp only [realize_support, List.getElem_ofFn]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- All length-`l` walks from `a` to `b`, represented by their full tuple of vertices. -/
noncomputable def walks (l : ℕ) (a b : V) : Finset (Tuple V l) :=
  univ.filter (fun w => IsWalk G w ∧ w 0 = a ∧ w (Fin.last l) = b)

@[simp] theorem mem_walks {l : ℕ} {w : Tuple V l} {a b : V} :
    w ∈ walks G l a b ↔ IsWalk G w ∧ w 0 = a ∧ w (Fin.last l) = b := by simp [walks]

/-- The tuple model and the usual inductive walk model with fixed length. -/
noncomputable def walkEquiv (l : ℕ) (a b : V) : walks G l a b ≃ {p : G.Walk a b // p.length = l} where
  toFun w := ⟨(realize G w.val ((mem_walks G).mp w.property).1).copy
    ((mem_walks G).mp w.property).2.1 ((mem_walks G).mp w.property).2.2,by simp [Walk.length_copy]⟩
  invFun p := ⟨fun i => p.val.getVert i.val,(mem_walks G).mpr ⟨
    fun i => p.val.adj_getVert_succ (i := i.val) (by rw [p.property]; exact i.isLt),
    p.val.getVert_zero,p.val.getVert_of_length_le p.property.le⟩⟩
  left_inv w := by apply Subtype.ext; funext i; simp
  right_inv p := by
    apply Subtype.ext
    have len_eq (h : IsWalk G (fun i : Fin (l+1) => p.val.getVert i.val)) :
        (realize G _ h).length = l := realize_length G _ h
    apply Walk.ext_getVert_le_length (by simp only [Walk.length_copy,len_eq,p.property])
    intro i hi
    have hil : i < l+1 := by simpa only [Walk.length_copy,len_eq,Nat.lt_succ_iff] using hi
    simp only [Walk.getVert_copy]
    exact realize_getVert G (fun i : Fin (l+1) => p.val.getVert i.val) _ ⟨i,hil⟩

theorem card_walks_eq (l : ℕ) (a b : V) : (walks G l a b).card = (G.adjMatrix ℕ ^ l) a b := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, ← Fintype.card_coe]
  exact Fintype.card_congr (walkEquiv G l a b)

/-- Prefix and suffix of lengths `j,r`, retaining the cutting vertex in both. -/
def left {j r : ℕ} (w : Tuple V (j+r)) : Tuple V j :=
  fun i => w ⟨i.val,by have := i.isLt; omega⟩

def right {j r : ℕ} (w : Tuple V (j+r)) : Tuple V r :=
  fun i => w ⟨j+i.val,by have := i.isLt; omega⟩

theorem split_injective {j r : ℕ} : Function.Injective
    (fun w : Tuple V (j+r) => (left (j := j) (r := r) w, right (j := j) (r := r) w)) := by
  intro f g h
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  funext i
  by_cases hi : i.val ≤ j
  · exact congrFun hl ⟨i.val, by omega⟩
  · have heq := congrFun hr ⟨i.val-j, by have := i.isLt; omega⟩
    have hidx : (⟨j+(i.val-j), by have := i.isLt; omega⟩ : Fin (j+r+1)) = i := Fin.ext (by dsimp; omega)
    simpa only [right,hidx] using heq

/-- Generic splitting upper bound, for any family of tuples restricted to specified
families in the prefix and suffix. -/
theorem card_split_le {j r : ℕ} (S : Finset (Tuple V (j+r))) (A : Finset (Tuple V j))
    (B : Finset (Tuple V r)) (h : ∀ w ∈ S, left w ∈ A ∧ right w ∈ B) : S.card ≤ A.card * B.card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn (fun w => (left w,right w))
    (fun w hw => Finset.mem_product.mpr (h w hw)) split_injective.injOn

@[simp] theorem isWalk_left {j r : ℕ} {w : Tuple V (j+r)} (h : IsWalk G w) :
    IsWalk G (left (j := j) w) := fun i => h ⟨i.val,by have := i.isLt; omega⟩

@[simp] theorem isWalk_right {j r : ℕ} {w : Tuple V (j+r)} (h : IsWalk G w) :
    IsWalk G (right (j := j) w) := by
  intro i
  convert h ⟨j+i.val,by have := i.isLt; omega⟩ using 2 <;> congr 1

/-- Cutting a pinned walk gives two walks with prescribed endpoints. -/
theorem card_walks_pin_le (j r : ℕ) (a z b : V) :
    ((walks G (j+r) a b).filter (fun w => w ⟨j,by omega⟩ = z)).card ≤
    (G.adjMatrix ℕ ^ j) a z * (G.adjMatrix ℕ ^ r) z b := by
  rw [← card_walks_eq, ← card_walks_eq]
  apply card_split_le
  rintro w hw
  obtain ⟨hw,hz⟩ := Finset.mem_filter.mp hw
  obtain ⟨hw,ha,hb⟩ := (mem_walks G).mp hw
  refine ⟨(mem_walks G).mpr ⟨isWalk_left G hw,ha,hz⟩, (mem_walks G).mpr ⟨isWalk_right G hw,?_,?_⟩⟩
  · simpa only [right,Fin.val_zero,Nat.add_zero] using hz
  · exact hb

/-- Finite union bound over a pinned vertex set. -/
theorem card_walks_pinSet_le (j r : ℕ) (a b : V) (Z : Finset V) :
    ((walks G (j+r) a b).filter (fun w => w ⟨j,by omega⟩ ∈ Z)).card ≤
    ∑ z ∈ Z, (G.adjMatrix ℕ ^ j) a z * (G.adjMatrix ℕ ^ r) z b := by
  let piece := fun z : V => (walks G (j+r) a b).filter (fun w => w ⟨j,by omega⟩ = z)
  have hs : (walks G (j+r) a b).filter (fun w => w ⟨j,by omega⟩ ∈ Z) ⊆ Z.biUnion piece := by
    intro w hw
    obtain ⟨hw,hz⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_biUnion.mpr ⟨_,hz,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
  exact (Finset.card_le_card hs).trans <| (Finset.card_biUnion_le).trans <| Finset.sum_le_sum (fun z _ => card_walks_pin_le G j r a z b)

/-- The row sums of the powers count walks from a fixed starting vertex. -/
theorem row_sum_le (D l : ℕ) (hD : ∀ x, G.degree x ≤ D) (a : V) :
    ∑ b, (G.adjMatrix ℕ ^ l) a b ≤ D^l := by
  induction l generalizing a with
  | zero => simp [Matrix.one_apply]
  | succ l ih =>
    simp only [pow_succ', SimpleGraph.adjMatrix_mul_apply]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun y (_ : y ∈ G.neighborFinset a) => ih y)).trans (by
      simpa using Nat.mul_le_mul_right (D^l) (hD a))

noncomputable def fromWalks (l : ℕ) (a : V) : Finset (Tuple V l) := univ.biUnion (walks G l a)
noncomputable def toWalks (l : ℕ) (b : V) : Finset (Tuple V l) := univ.biUnion (fun a => walks G l a b)

@[simp] theorem mem_fromWalks {l : ℕ} {a : V} {w : Tuple V l} :
    w ∈ fromWalks G l a ↔ IsWalk G w ∧ w 0 = a := by simp [fromWalks, and_comm]

@[simp] theorem mem_toWalks {l : ℕ} {b : V} {w : Tuple V l} :
    w ∈ toWalks G l b ↔ IsWalk G w ∧ w (Fin.last l) = b := by simp [toWalks, and_left_comm]

theorem card_fromWalks_le (D l : ℕ) (hD : ∀ x, G.degree x ≤ D) (a : V) :
    (fromWalks G l a).card ≤ D^l :=
  Finset.card_biUnion_le.trans (by simpa only [card_walks_eq] using row_sum_le G D l hD a)

theorem card_toWalks_le (D l : ℕ) (hD : ∀ x, G.degree x ≤ D) (b : V) :
    (toWalks G l b).card ≤ D^l := by
  refine Finset.card_biUnion_le.trans ?_
  simp only [card_walks_eq]
  simpa only [(G.isSymm_adjMatrix (α := ℕ) |>.pow l).apply b] using row_sum_le G D l hD b

/-- Tuples in the interval `[j,j+t]`, including both endpoints. -/
def middle {j t r : ℕ} (w : Tuple V (j+t+r)) : Tuple V t := right (j := j) (left (r := r) w)

/-- Supposing the middle interval is fixed, stripping it out retains enough information
to bound the number of extensions by the product of the family sizes of the two flanks. -/
theorem card_flanks_le {j t r : ℕ} (m : Tuple V t) (S : Finset (Tuple V (j+t+r)))
    (A : Finset (Tuple V j)) (B : Finset (Tuple V r))
    (hs : ∀ w ∈ S, middle (j := j) (t := t) w = m ∧ left (r := t) (left w) ∈ A ∧ right w ∈ B) :
    S.card ≤ A.card * B.card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun w : Tuple V (j+t+r) => (left (r := t) (left w),right w))
  · exact fun w hw => Finset.mem_product.mpr (hs w hw).2
  · intro w hw v hv heq
    apply split_injective (j := j+t) (r := r)
    apply Prod.ext
    · apply split_injective (j := j) (r := t)
      apply Prod.ext
      · have h₁ := congrArg Prod.fst heq; exact h₁
      · exact (hs w hw).1.trans (hs v hv).1.symm
    · have h₂ := congrArg Prod.snd heq; exact h₂

/-- Fixed intermediate segment, with no requirements at global endpoints. -/
theorem card_segment_single_le {j t r : ℕ} (m : Tuple V t) (S : Finset (Tuple V (j+t+r)))
    (D : ℕ) (hD : ∀ x, G.degree x ≤ D) (hs : ∀ w ∈ S, IsWalk G w ∧ middle w = m) :
    S.card ≤ D^(j+r) := by
  rw [pow_add]
  refine (card_flanks_le m S (toWalks G j (m 0)) (fromWalks G r (m (Fin.last t))) ?_).trans
    (Nat.mul_le_mul (card_toWalks_le G D j hD _) (card_fromWalks_le G D r hD _))
  intro w hw
  obtain ⟨hwalk,hm⟩ := hs w hw
  have he0 := congrFun hm 0
  have he1 := congrFun hm (Fin.last t)
  refine ⟨hm,(mem_toWalks G).mpr ⟨isWalk_left G (isWalk_left G hwalk),?_⟩,
    (mem_fromWalks G).mpr ⟨isWalk_right G hwalk,?_⟩⟩
  · simpa only [middle,left,right,Fin.val_zero,Fin.val_last,Nat.add_zero] using he0
  · simpa only [middle,left,right,Fin.val_zero,Fin.val_last,Nat.add_zero] using he1

/-- Any family of `j+t+r`-step walks with prescribed `t`-step middle segment drawn
from `C` has size at most `C.card * D^(j+r)`. -/
theorem card_segment_le {j t r : ℕ} (S : Finset (Tuple V (j+t+r))) (C : Finset (Tuple V t))
    (D : ℕ) (hD : ∀ x, G.degree x ≤ D) (hs : ∀ w ∈ S, IsWalk G w ∧ middle w ∈ C) :
    S.card ≤ C.card * D^(j+r) := by
  rw [Nat.mul_comm]
  apply Finset.card_le_mul_card_image_of_maps_to (fun w hw => (hs w hw).2)
  intro m _
  exact card_segment_single_le G m _ D hD (fun w hw => ⟨(hs w (Finset.mem_filter.mp hw).1).1,(Finset.mem_filter.mp hw).2⟩)

/-- Prescribing both a middle segment and the global endpoints gives a sharper bound. -/
theorem card_segment_fixed_ends_le {j t r : ℕ} (m : Tuple V t) (a b : V)
    (S : Finset (Tuple V (j+t+r)))
    (hs : ∀ w ∈ S, w ∈ walks G (j+t+r) a b ∧ middle w = m) :
    S.card ≤ (G.adjMatrix ℕ ^ j) a (m 0) * (G.adjMatrix ℕ ^ r) (m (Fin.last t)) b := by
  rw [← card_walks_eq, ← card_walks_eq]
  apply card_flanks_le m
  intro w hw
  obtain ⟨hw,hm⟩ := hs w hw
  obtain ⟨hwalk,ha,hb⟩ := (mem_walks G).mp hw
  refine ⟨hm,(mem_walks G).mpr ⟨isWalk_left G (isWalk_left G hwalk),ha,?_⟩,
    (mem_walks G).mpr ⟨isWalk_right G hwalk,?_,hb⟩⟩
  · simpa only [middle,left,right,Fin.val_zero,Fin.val_last,Nat.add_zero] using congrFun hm 0
  · simpa only [middle,left,right,Fin.val_zero,Fin.val_last,Nat.add_zero] using congrFun hm (Fin.last t)

/-- All tuple walks of length `l`, with no endpoint condition. -/
noncomputable def allWalks (l : ℕ) : Finset (Tuple V l) := univ.filter (IsWalk G)
@[simp] theorem mem_allWalks {l : ℕ} {w : Tuple V l} : w ∈ allWalks G l ↔ IsWalk G w := by simp [allWalks]

theorem entry_succ_le (D l : ℕ) (hD : ∀ x, G.degree x ≤ D) (a b : V) :
    (G.adjMatrix ℕ ^ (l+1)) a b ≤ D^l := by
  rw [pow_succ,SimpleGraph.mul_adjMatrix_apply]
  exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (row_sum_le G D l hD a)

/-- Three prescribed positions, two of them the global endpoints and one genuinely internal. -/
theorem card_walks_pinInterior_le (j r D : ℕ) (hD : ∀ x, G.degree x ≤ D) (a z b : V) :
    ((walks G (j+1+(r+1)) a b).filter (fun w => w ⟨j+1,by omega⟩ = z)).card ≤ D^(j+r) := by
  rw [pow_add]
  exact (card_walks_pin_le G (j+1) (r+1) a z b).trans (Nat.mul_le_mul
    (entry_succ_le G D j hD a z) (entry_succ_le G D r hD z b))

/-- Number of extensions of a prescribed consecutive triple (right endpoint is `i+2`). -/
theorem card_triple_le (L i : ℕ) (hi : i+2 ≤ L) (D : ℕ) (hD : ∀ x, G.degree x ≤ D) (a u b : V) :
    ((allWalks G L).filter (fun w => w ⟨i,by omega⟩ = a ∧ w ⟨i+1,by omega⟩ = u ∧
      w ⟨i+2,by omega⟩ = b)).card ≤ D^(L-2) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i+2+r-2 = i+r by omega]
  apply card_segment_single_le G (j := i) (r := r) (![a,u,b] : Tuple V 2) _ D hD
  intro w hw
  obtain ⟨hw,wa,wu,wb⟩ := Finset.mem_filter.mp hw
  refine ⟨(mem_allWalks G).mp hw,?_⟩
  funext s
  fin_cases s
  · simpa [middle,left,right] using wa
  · exact wu
  · exact wb

/-- A whole turn constraint, expressed by sets of admissible centers `C a b`. -/
theorem card_turnFamily_le (L i : ℕ) (hi : i+2 ≤ L) (D : ℕ) (hD : ∀ x, G.degree x ≤ D)
    (C : V → V → Finset V) (S : Finset (Tuple V L))
    (hs : ∀ w ∈ S, IsWalk G w ∧ w ⟨i+1,by omega⟩ ∈ C (w ⟨i,by omega⟩) (w ⟨i+2,by omega⟩)) :
    S.card ≤ (∑ a, ∑ b, (C a b).card) * D^(L-2) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  let P : Finset (Tuple V 2) := univ.filter (fun m => m 1 ∈ C (m 0) (m 2))
  have hm : ∀ w ∈ S, IsWalk G w ∧ middle (j := i) (r := r) w ∈ P := by
    intro w hw
    exact ⟨(hs w hw).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs w hw).2⟩⟩
  have hp : P.card ≤ ∑ a, ∑ b, (C a b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := univ) (f := fun m : Tuple V 2 => m 0) (fun _ _ => mem_univ _)]
    apply Finset.sum_le_sum
    intro a _
    rw [Finset.card_eq_sum_card_fiberwise (t := univ) (f := fun m : Tuple V 2 => m 2) (fun _ _ => mem_univ _)]
    apply Finset.sum_le_sum
    intro b _
    apply Finset.card_le_card_of_injOn (fun m : Tuple V 2 => m 1)
    · intro m hm
      obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hm
      have hh := (Finset.mem_filter.mp hm).2
      change m 1 ∈ C a b
      simpa only [ha,hb] using hh
    · intro m hm n hn h
      obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hm
      obtain ⟨hn,hb'⟩ := Finset.mem_filter.mp hn
      have ha := (Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm
      have he := hb.trans hb'.symm
      funext s
      fin_cases s
      · exact ha
      · exact h
      · exact he
  rw [show i+2+r-2 = i+r by omega]
  exact (card_segment_le G S P D hD hm).trans (Nat.mul_le_mul_right _ hp)

/-- Over all endpoint pairs, matrix-walk mass equals tuple cardinality with the same
constraint at the two ends. -/
theorem sum_entries_eq_card (l : ℕ) (R : V → V → Prop) [DecidableRel R] :
    ∑ a, ∑ b, (if R a b then (G.adjMatrix ℕ ^ l) a b else 0) =
      ((allWalks G l).filter (fun w => R (w 0) (w (Fin.last l)))).card := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (t := univ) (f := fun m : Tuple V l => m 0) (fun _ _ => mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.card_eq_sum_card_fiberwise (t := univ) (f := fun m : Tuple V l => m (Fin.last l)) (fun _ _ => mem_univ _)]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : R a b
  · rw [if_pos hab,← card_walks_eq]
    congr 1
    ext w
    simp only [Finset.mem_filter,mem_allWalks,mem_walks]
    grind
  · rw [if_neg hab,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    simp only [Finset.mem_filter,mem_allWalks] at hw
    grind

/-- Across all endpoints, the number of walks with equality between a specified pair
of distinct positions is `O(n*D^(L-1))`. -/
theorem card_collision_le (L i j : ℕ) (hij : i < j) (hj : j ≤ L) (D : ℕ) (hD : ∀ x, G.degree x ≤ D) :
    ((allWalks G L).filter (fun w => w ⟨i,by omega⟩ = w ⟨j,by omega⟩)).card ≤
    Fintype.card V * D^(L-1) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  rw [show i+1+t=i+(t+1) by omega] at ht
  subst j
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  let C : Finset (Tuple V (t+1)) := univ.biUnion (fun a => walks G (t+1) a a)
  have hc : C.card ≤ Fintype.card V * D^t := by
    refine Finset.card_biUnion_le.trans ?_
    simpa only [card_walks_eq,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
      (Finset.sum_le_sum (s := univ) (fun a _ => entry_succ_le G D t hD a a))
  have hs : ∀ w ∈ (allWalks G (i+(t+1)+r)).filter (fun w => w ⟨i,by omega⟩ = w ⟨i+(t+1),by omega⟩),
      IsWalk G w ∧ middle (j := i) (r := r) w ∈ C := by
    intro w hw
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    have ho := (mem_allWalks G).mp hw
    refine ⟨ho,Finset.mem_biUnion.mpr ⟨w ⟨i,by omega⟩,Finset.mem_univ _,(mem_walks G).mpr ⟨
      isWalk_right G (isWalk_left G ho),?_,he.symm⟩⟩⟩
    simp [middle,left,right]
  exact (card_segment_le G _ C D hD hs).trans ((Nat.mul_le_mul_right _ hc).trans_eq (by
    rw [Nat.mul_assoc,← pow_add]; congr 2; omega))

/-- The arbitrary length/index version of the three prescribed positions bound. -/
theorem card_walks_pinInterior_le' (L i : ℕ) (h0 : 0 < i) (hi : i < L) (D : ℕ)
    (hD : ∀ x, G.degree x ≤ D) (a z b : V) :
    ((walks G L a b).filter (fun w => w ⟨i,by omega⟩ = z)).card ≤ D^(L-2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt h0)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  rw [show j+1+1+r = j+1+(r+1) by omega] at hr
  subst L
  exact (card_walks_pinInterior_le G j r D hD a z b).trans_eq (by congr 1; omega)

end Lac713.WalkTuples
