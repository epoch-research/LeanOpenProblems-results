import Submission.KeyProfile
import Submission.StreamKeyEq
import Submission.WindowCounts

/-! # Descriptor of actual near rows of the selector graph

Outside a shared middle band `[L,U)`, a target is recorded exactly; inside the
band we record only labeled pair profiles of its individual digits. This
profile determines every weighted observation of raw pairs between any two
epochs whose active bands contain `[L,U)`.
-/

namespace Erdos66.Stream.Profiles

open Finset Erdos66.KeyProfile
open scoped Classical
noncomputable section

private lemma map_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

private lemma shiftDigit (B : ℕ → ℕ) (x j : ℕ) :
    atDigit (fun i ↦ B (i+1)) (x / B 0) j = atDigit B x (j+1) := WindowCounts.atDigit_tail ..

private lemma shiftPlace (B : ℕ → ℕ) (j : ℕ) :
    place B (j+1) = B 0 * place (fun i ↦ B (i+1)) j := WindowCounts.place_tail ..

private lemma key_range_aux (v : ℕ→Slot) (x n : ℕ) :
    let V := (List.range n).map v
    let B := fun j ↦ (v j).radix
    keyL V x = ((List.range n).map (fun j ↦ (v j).labelL (atDigit B x j)),x/place B n) := by
  dsimp only
  induction n generalizing x v with
  | zero => simp [keyL, place]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, keyL, ih]
    have sd := shiftDigit (fun j ↦ (v j).radix) x
    have sp := shiftPlace (fun j ↦ (v j).radix) n
    simp only [List.map_cons,List.map_map,Function.comp_def, Nat.div_div_eq_div_mul,sp,sd]
    simp [atDigit, place]

private lemma valid_range_aux (v : ℕ→Slot) (x n : ℕ) :
    validL ((List.range n).map v) x ↔ ∀ j<n, atDigit (fun i ↦ (v i).radix) x j ∈ (v j).left := by
  induction n generalizing x v with
  | zero => simp [validL]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, validL, ih]
    constructor
    · rintro ⟨h0,hh⟩ j hj
      cases j with
      | zero => simpa [atDigit,place] using h0
      | succ j => simpa only [Function.comp_apply, shiftDigit (fun j ↦ (v j).radix) x] using hh j (by omega)
    · intro h
      refine ⟨by simpa [atDigit,place] using h 0 (by omega), ?_⟩
      intro j hj
      simpa only [Function.comp_apply, shiftDigit (fun j ↦ (v j).radix) x] using h (j+1) (by omega)

/-- Universal data needed to form valid digit slots for a stream. -/
structure Law (C : Configuration) : Prop where
  pos : ∀ j, 0 < C.B j
  bounded : ∀ j a, a ∈ C.S j → a < C.B j

/-- Up to `L` use the raw digit; subsequently use the shared digit mask and color. -/
def digitSlot {C : Configuration} (h : Law C) (L j : ℕ) : Slot where
  radix := C.B j
  radix_pos := h.pos j
  left := if j<L then range (C.B j) else C.S j
  right := if j<L then range (C.B j) else C.S j
  left_lt := fun a ha => by split at ha <;> first | exact mem_range.mp ha | exact h.bounded _ _ ha
  right_lt := fun a ha => by split at ha <;> first | exact mem_range.mp ha | exact h.bounded _ _ ha
  labelL := if j<L then id else C.color j
  labelR := if j<L then id else C.color j

def slots {C : Configuration} (h : Law C) (L U : ℕ) : List Slot :=
  (List.range U).map (digitSlot h L)

private lemma key_eq_aux (v : List Slot) (h : ∀ s ∈ v, s.labelR = s.labelL) (x : ℕ) :
    keyR v x = keyL v x := by
  induction v generalizing x with
  | nil => rfl
  | cons s v ih =>
    have eh := ih (fun _ hz ↦ h _ (by simp [hz])) (x/s.radix)
    simp only [keyR,keyL,h s (by simp),eh]

private lemma valid_eq_aux (v : List Slot) (h : ∀ s ∈ v, s.right = s.left) (x : ℕ) :
    validR v x ↔ validL v x := by
  induction v generalizing x with
  | nil => rfl
  | cons s v ih =>
    have eh := ih (fun _ hz ↦ h _ (by simp [hz])) (x/s.radix)
    simp only [validR,validL,h s (by simp),eh]

lemma keyR_slots {C : Configuration} (h : Law C) (L U x : ℕ) :
    keyR (slots h L U) x = keyL (slots h L U) x := by
  apply key_eq_aux
  intro s hs
  obtain ⟨j,-,rfl⟩ := List.mem_map.mp hs
  rfl

lemma validL_slots {C : Configuration} (h : Law C) (L U x : ℕ) :
    validL (slots h L U) x ↔ ∀ j ∈ Ico L U, atDigit C.B x j ∈ C.S j := by
  rw [slots, valid_range_aux]
  constructor
  · intro H j hj
    simpa only [digitSlot,if_neg (not_lt_of_ge (mem_Ico.mp hj).1)] using H j (mem_Ico.mp hj).2
  · intro H j hj
    dsimp only [digitSlot]
    split
    · exact mem_range.mpr (Nat.mod_lt _ (h.pos j))
    · exact H j (mem_Ico.mpr ⟨by omega,hj⟩)

lemma validR_slots {C : Configuration} (h : Law C) (L U x : ℕ) :
    validR (slots h L U) x ↔ validL (slots h L U) x := by
  apply valid_eq_aux
  intro s hs
  obtain ⟨j,-,rfl⟩ := List.mem_map.mp hs
  rfl

private lemma obs_const {C : Configuration} (h : Law C) {i L U x y : ℕ}
    (hL : C.lo i ≤ L) (hLU : L ≤ U) (hU : U ≤ C.hi i) (hi : C.hi i ≤ i)
    (hx : validL (slots h L U) x) (hy : validL (slots h L U) y)
    (eq : keyL (slots h L U) x = keyL (slots h L U) y) :
    C.key i x = C.key i y ∧ (C.accept i x ↔ C.accept i y) := by
  rw [slots, key_range_aux, key_range_aux] at eq
  have hs := congrArg Prod.snd eq
  have hc := List.map_inj_left.mp (congrArg Prod.fst eq)
  refine C.key_eq_and_accept_iff_of_shared h.pos hL hLU hU hi hs (fun j hj ↦ ?_) (fun j hj ↦ ?_) ((validL_slots ..).1 hx) ((validL_slots ..).1 hy)
  · simpa only [digitSlot,if_pos hj,id_eq] using hc j (List.mem_range.mpr (by omega))
  · simpa only [digitSlot,if_neg (not_lt_of_ge (mem_Ico.mp hj).1)] using hc j (List.mem_range.mpr (mem_Ico.mp hj).2)

private def rep (ss : List Slot) (k : KeyProfile.Key) : ℕ :=
  if H : ∃ x, validL ss x ∧ keyL ss x=k then H.choose else 0

private lemma rep_spec {ss : List Slot} {x : ℕ} (hx : validL ss x) :
    validL ss (rep ss (keyL ss x)) ∧ keyL ss (rep ss (keyL ss x)) = keyL ss x := by
  let H : ∃ z, validL ss z ∧ keyL ss z = keyL ss x := ⟨x,hx,rfl⟩
  simpa [rep,dif_pos H] using H.choose_spec

private lemma obs_eq {W : Type*} [AddCommMonoid W] {C : Configuration} (h : Law C) (i j L U n : ℕ)
    (hL : C.lo i ≤ L ∧ C.lo j ≤ L) (hLU : L ≤ U)
    (hU : U ≤ C.hi i ∧ U ≤ C.hi j) (hi : C.hi i ≤ i ∧ C.hi j ≤ j)
    (F : Stream.Key → Stream.Key → W) :
    let ss := slots h L U
    (∑ q ∈ C.rawPairs i j n, F (C.key i q.1) (C.key j q.2)) = keySum ss n 0 (fun k l ↦
      let x := rep ss k; let y := rep ss l
      if C.accept i x ∧ C.accept j y then F (C.key i x) (C.key j y) else 0) := by
  dsimp only
  rw [keySum_eq_antidiagonal,Configuration.rawPairs,Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  rw [validR_slots,keyR_slots]
  by_cases hvalid : validL (slots h L U) q.1 ∧ validL (slots h L U) q.2
  · rw [if_pos hvalid]
    have hr := rep_spec hvalid.1
    have ht := rep_spec hvalid.2
    have x := obs_const h hL.1 hLU hU.1 hi.1 hr.1 hvalid.1 hr.2
    have y := obs_const h hL.2 hLU hU.2 hi.2 ht.1 hvalid.2 ht.2
    simp only [x.1,y.1,x.2,y.2]
  · rw [if_neg hvalid, if_neg]
    intro H
    exact hvalid ⟨(validL_slots ..).2 (C.shared_mask_of_accept hL.1 hU.1 H.1),
      (validL_slots ..).2 (C.shared_mask_of_accept hL.2 hU.2 H.2)⟩

/-- A fixed descriptor for `[L,U)` controls exact observations of every pair of
epochs covering these digit positions. -/
theorem row_eq_of_describe_eq {W : Type*} [AddCommMonoid W] {C : Configuration} (h : Law C)
    {i j L U n n' : ℕ} (hL : C.lo i ≤ L ∧ C.lo j ≤ L) (hLU : L ≤ U)
    (hU : U ≤ C.hi i ∧ U ≤ C.hi j) (hi : C.hi i ≤ i ∧ C.hi j ≤ j)
    (eq : describe (slots h L U) n = describe (slots h L U) n') (F : Stream.Key → Stream.Key → W) :
    (∑ q ∈ C.rawPairs i j n, F (C.key i q.1) (C.key j q.2)) =
    (∑ q ∈ C.rawPairs i j n', F (C.key i q.1) (C.key j q.2)) := by
  rw [obs_eq h i j L U n hL hLU hU hi F, obs_eq h i j L U n' hL hLU hU hi F]
  exact keySum_congr _ eq (by decide) _

/-- Cyclic pair-count bound and resulting code cardinality for one shared digit. -/
def CyclicBound (C : Configuration) (g : ℕ→ℕ) : Prop :=
  ∀ j t : ℕ, (((C.S j ×ˢ C.S j).filter fun q ↦ (q.1+q.2)%C.B j=t%C.B j).card) ≤ g j

def slotCost (C : Configuration) (g : ℕ→ℕ) (j : ℕ) : ℕ :=
  (1+2*((C.S j).image (C.color j)).card^2)^(2*g j)

lemma digit_prof_cost {C : Configuration} (h : Law C) {g : ℕ→ℕ} (hg : CyclicBound C g)
    {L j : ℕ} (hj : L ≤ j) : (digitSlot h L j).profSet.card ≤ slotCost C g j := by
  let s := digitSlot h L j
  have hl : s.left = C.S j := if_neg (not_lt.mpr hj)
  have hr : s.right = C.S j := if_neg (not_lt.mpr hj)
  have hf : s.labelL = C.color j := if_neg (not_lt.mpr hj)
  have hk : s.labelR = C.color j := if_neg (not_lt.mpr hj)
  have hh (d c : ℕ) : (s.low d c).card ≤ g j := by
    by_cases hh : (s.low d c).Nonempty
    · obtain ⟨a,ha⟩ := hh
      have ham := (s.mem_low.mp ha).2.2
      apply (Finset.card_le_card ?_).trans (hg j (a.1+a.2))
      intro v hv
      obtain ⟨hv1,hv2,hv3⟩ := s.mem_low.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl ▸ hv1,hr ▸ hv2⟩,
        Nat.ModEq.add_right_cancel' c (hv3.trans ham.symm)⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp hh]
  calc
    _ ≤ _ := s.profSet_card_sparse (g j) fun d _ c _ ↦ hh d c
    _ = _ := by rw [hl,hr,hf,hk]; unfold slotCost; ring_nf

def rowSpace {C : Configuration} (h : Law C) (L U top : ℕ) :=
  space (slots h L U) (top / place C.B U + 1)

lemma slots_prod {C : Configuration} (h : Law C) (L U : ℕ) :
    RadixProd (slots h L U) = place C.B U := by
  unfold RadixProd slots place; rw [List.map_map]; exact map_prod C.B U

lemma describe_mem_rowSpace {C : Configuration} (h : Law C) {L U top n : ℕ} (hn : n ≤ top) :
    describe (slots h L U) n ∈ rowSpace h L U top := by
  apply describe_mem
  rw [slots_prod]
  exact hn.trans_lt (Nat.lt_mul_div_succ top (WindowCounts.place_pos h.pos U))

def rowBound (C : Configuration) (g : ℕ→ℕ) (L U top : ℕ) : ℕ :=
  (top / place C.B U + 1) * place C.B L * ∏ j ∈ Ico L U, slotCost C g j

theorem card_rowSpace {C : Configuration} (h : Law C) {g : ℕ→ℕ} (hg : CyclicBound C g)
    (L U top : ℕ) (hLU : L ≤ U) : (rowSpace h L U top).card ≤ rowBound C g L U top := by
  unfold rowBound rowSpace
  rw [card_space, mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [slots, List.map_map, map_prod, Function.comp_def]
  rw [← prod_range_mul_prod_Ico (fun j ↦ (digitSlot h L j).profSet.card) hLU]
  apply Nat.mul_le_mul
  · exact prod_le_prod' fun j _ ↦ (digitSlot h L j).profSet_card_le
  · exact prod_le_prod' fun j hj ↦ digit_prof_cost h hg (mem_Ico.mp hj).1

/-- The shared window for a pair of stages. -/
def lowCut (C : Configuration) (ij : ℕ×ℕ) := max (C.lo ij.1) (C.lo ij.2)
def highCut (C : Configuration) (ij : ℕ×ℕ) := min (C.hi ij.1) (C.hi ij.2)

abbrev RowProfile {C : Configuration} (h : Law C) (ij : ℕ×ℕ) :=
  Profile (slots h (lowCut C ij) (highCut C ij))

/-- A net covering all row families in a finite set of stage pairs. -/
def net {C : Configuration} (h : Law C) (I : Finset (ℕ×ℕ)) (top : ℕ) :
    Finset ((ij : I) → RowProfile h ij.1) :=
  Fintype.piFinset fun ij ↦ rowSpace h (lowCut C ij.1) (highCut C ij.1) top

def code {C : Configuration} (h : Law C) (I : Finset (ℕ×ℕ)) (n : ℕ) (ij : I) : RowProfile h ij.1 :=
  describe (slots h (lowCut C ij.1) (highCut C ij.1)) n

lemma code_mem_net {C : Configuration} (h : Law C) (I : Finset (ℕ×ℕ)) {n top : ℕ} (hn : n ≤ top) :
    code h I n ∈ net h I top := Fintype.mem_piFinset.mpr fun _ ↦ describe_mem_rowSpace h hn

theorem card_net {C : Configuration} (h : Law C) {g : ℕ→ℕ} (hg : CyclicBound C g)
    (I : Finset (ℕ×ℕ)) (top : ℕ) (hLU : ∀ ij∈I, lowCut C ij ≤ highCut C ij) :
    (net h I top).card ≤ ∏ ij ∈ I, rowBound C g (lowCut C ij) (highCut C ij) top := by
  rw [← Finset.prod_coe_sort, net, Fintype.card_piFinset]
  exact prod_le_prod' fun ij _ ↦ card_rowSpace h hg _ _ _ (hLU ij.val ij.prop)

/-- All keyed row observations descend to one joint profile. In particular the number
of copies of an unordered edge support in a row is such an observation. -/
theorem row_eq_of_code_eq {W : Type*} [AddCommMonoid W] {C : Configuration} (h : Law C)
    {I : Finset (ℕ×ℕ)} {n n' : ℕ} (eq : code h I n = code h I n') {ij : ℕ×ℕ} (hi : ij∈I)
    (hLU : lowCut C ij ≤ highCut C ij)
    (hi' : C.hi ij.1 ≤ ij.1 ∧ C.hi ij.2 ≤ ij.2) (F : Stream.Key → Stream.Key → W) :
    (∑ q ∈ C.rawPairs ij.1 ij.2 n, F (C.key ij.1 q.1) (C.key ij.2 q.2)) =
    (∑ q ∈ C.rawPairs ij.1 ij.2 n', F (C.key ij.1 q.1) (C.key ij.2 q.2)) := by
  apply row_eq_of_describe_eq h (L := lowCut C ij) (U := highCut C ij)
    ⟨le_max_left .., le_max_right ..⟩ hLU ⟨min_le_left .., min_le_right ..⟩ hi'
  exact congrFun eq ⟨ij,hi⟩

end
end Erdos66.Stream.Profiles
