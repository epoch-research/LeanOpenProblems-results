import Submission.SplitApexPathContract

/-!
# Clean open paths and GLOBAL fixed-apex multiplicities

The full path has `n+3` edges, including both unit arms. Its connector has
`n+1` edges. Cleanliness tests every positive window of length at most `n+1`
in the ORIGINAL host. No monotonicity of the supplied thresholds is assumed.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Open
open SimpleGraph Finset OrientedTheta
variable {W : Type*} [Fintype W] (G : SimpleGraph W)

/-- All short windows, including those through either unit arm, are good. -/
def Clean (F : ℕ → ℕ) (n : ℕ) (p : Path G (n+3)) : Prop :=
  ∀ k, 0 < k → k ≤ n+1 → ∀ r (hr : r+k ≤ n+3),
    Good G F k (p.subpath k r hr)

def cleanPaths (F : ℕ → ℕ) (n : ℕ) : Finset (Path G (n+3)) :=
  univ.filter (Clean G F n)

def apexPaths (F : ℕ → ℕ) (n : ℕ) (z w : W) : Finset (Path G (n+3)) :=
  (cleanPaths G F n).filter (fun p => p.first = z ∧ p.last = w)

@[simp] theorem mem_cleanPaths (F : ℕ → ℕ) (n : ℕ) (p : Path G (n+3)) :
    p ∈ cleanPaths G F n ↔ Clean G F n p := by simp [cleanPaths]

@[simp] theorem mem_apexPaths (F : ℕ → ℕ) (n : ℕ) (z w : W) (p : Path G (n+3)) :
    p ∈ apexPaths G F n z w ↔ Clean G F n p ∧ p.first = z ∧ p.last = w := by
  simp [apexPaths]

variable {G}

def connector {n : ℕ} (p : Path G (n+3)) : Path G (n+1) :=
  p.subpath (n+1) 1 (by omega)

abbrev left {n : ℕ} (p : Path G (n+3)) : W := (connector p).first
abbrev right {n : ℕ} (p : Path G (n+3)) : W := (connector p).last

def middle {n : ℕ} (p : Path G (n+3)) : Finset W := (connector p).interior

@[simp] theorem left_eq {n : ℕ} (p : Path G (n+3)) :
    left p = p ⟨1,by omega⟩ := rfl

@[simp] theorem right_eq {n : ℕ} (p : Path G (n+3)) :
    right p = p ⟨n+2,by omega⟩ := by
  simp only [right,connector,Path.subpath_last]
  congr 1
  apply Fin.ext
  dsimp
  omega

@[simp] theorem connector_inner {n : ℕ} (p : Path G (n+3)) (i : Fin n) :
    connector p (Path.inner n i) = p ⟨i.val+2,by have := i.isLt; omega⟩ := by
  simp only [connector,Path.subpath_apply,Path.inner]
  congr 1
  apply Fin.ext
  dsimp
  omega

@[simp] theorem middle_card {n : ℕ} (p : Path G (n+3)) : (middle p).card = n := by
  simp [middle,Path.card_interior _ (by omega : 0 < n+1)]

theorem middle_eq_image {n : ℕ} (p : Path G (n+3)) :
    middle p = univ.image (fun i : Fin n => p ⟨i.val+2,by have := i.isLt; omega⟩) := by
  simp only [middle,Path.interior_eq_image,connector_inner]

theorem left_arm {n : ℕ} (p : Path G (n+3)) : G.Adj p.first (left p) := by
  exact p.toHom.map_rel (show (pathGraph (n+4)).Adj 0 ⟨1,by omega⟩ by
    rw [pathGraph_adj]; exact Or.inl rfl)

theorem right_arm {n : ℕ} (p : Path G (n+3)) : G.Adj p.last (right p) := by
  rw [right_eq]
  exact (p.toHom.map_rel (show (pathGraph (n+4)).Adj ⟨n+2,by omega⟩ (Fin.last (n+3)) by
    rw [pathGraph_adj]; exact Or.inl rfl)).symm

theorem middle_ne_first {n : ℕ} (p : Path G (n+3)) {v : W} (hv : v ∈ middle p) :
    v ≠ p.first := by
  rw [middle_eq_image] at hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  intro h
  have := congrArg Fin.val (p.injective h)
  change i.val+2 = 0 at this
  omega

theorem middle_ne_last {n : ℕ} (p : Path G (n+3)) {v : W} (hv : v ∈ middle p) :
    v ≠ p.last := by
  rw [middle_eq_image] at hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  intro h
  have := congrArg Fin.val (p.injective h)
  change i.val+2 = n+3 at this
  have := i.isLt
  omega

/-- Endpoints plus the entire connector determine the full open path. -/
theorem connector_injOn {n : ℕ} (C : Finset (Path G (n+3))) (z w : W)
    (hc : ∀ p ∈ C, p.first = z ∧ p.last = w) :
    Set.InjOn (fun p : Path G (n+3) => connector p) (C : Set _) := by
  intro p hp q hq he
  apply Copy.ext
  intro i
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    exact (hc p hp).1.trans (hc q hq).1.symm
  by_cases h1 : i.val = n+3
  · have hi : i = Fin.last (n+3) := Fin.ext h1
    subst i
    exact (hc p hp).2.trans (hc q hq).2.symm
  · have hlt : i.val-1 < n+2 := by have := i.isLt; omega
    have hh := congrArg (fun r : Path G (n+1) => r ⟨i.val-1,hlt⟩) he
    have hi : 1+(i.val-1) = i.val := by omega
    simpa only [connector,Path.subpath_apply,hi] using hh

variable (G)

/-- Ordered branch-pair multiplicity in ANY fixed-apex clean subfamily. -/
theorem branch_pair_bound (F : ℕ → ℕ) (hF : 1 ≤ F 1) (n : ℕ)
    (C : Finset (Path G (n+3))) (z w : W)
    (hc : ∀ p ∈ C, Clean G F n p ∧ p.first = z ∧ p.last = w) (x y : W) :
    (C.filter (fun p => left p = x ∧ right p = y)).card ≤ F (n+1) := by
  let D := C.filter (fun p => left p = x ∧ right p = y)
  apply (card_le_card_of_injOn connector (s := D) (t := goodFibre G F (n+1) x y) ?_ ?_).trans
    (goodFibre_card_le G F hF _ (by omega) x y)
  · intro p hp
    obtain ⟨hpC,hpx,hpy⟩ := mem_filter.mp hp
    exact (mem_goodFibre G F _ x y _).mpr
      ⟨hpx,hpy,(hc p hpC).1 (n+1) (by omega) le_rfl 1 (by omega)⟩
  · exact connector_injOn D z w (fun p hp => (hc p (mem_filter.mp hp).1).2)

/-- Both pieces at a connector middle have GOOD lengths. The bound is global
in the fixed-apex family, not just over paths with a fixed branch endpoint. -/
theorem fixed_middle_position_bound (F : ℕ → ℕ) (hF : 1 ≤ F 1) (n : ℕ)
    (C : Finset (Path G (n+3))) (z w : W)
    (hc : ∀ p ∈ C, Clean G F n p ∧ p.first = z ∧ p.last = w)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n+1) (v : W) :
    (C.filter (fun p => p ⟨k,by omega⟩ = v)).card ≤ F k * F (n+3-k) := by
  let A := goodFibre G F k z v
  let B := goodFibre G F (n+3-k) v w
  let D := C.filter (fun p => p ⟨k,by omega⟩ = v)
  let f (p : Path G (n+3)) := (p.subpath k 0 (by omega),p.subpath (n+3-k) k (by omega))
  have hm : Set.MapsTo f (D : Set _) ((A.product B) : Set _) := by
    intro p hp
    obtain ⟨hpC,hpv⟩ := mem_filter.mp hp
    obtain ⟨hpc,hp0,hp1⟩ := hc p hpC
    apply mem_product.mpr
    dsimp only [f]
    constructor
    · apply (mem_goodFibre G F _ _ _ _).mpr
      refine ⟨?_,?_,hpc k (by omega) hkn 0 (by omega)⟩
      · simpa only [Path.subpath_first,Nat.zero_add,Path.first,Fin.mk_zero] using hp0
      · simpa only [Path.subpath_last,Nat.zero_add] using hpv
    · apply (mem_goodFibre G F _ _ _ _).mpr
      refine ⟨?_,?_,hpc (n+3-k) (by omega) (by omega) k (by omega)⟩
      · simpa only [Path.subpath_first] using hpv
      · have he : k+(n+3-k) = n+3 := by omega
        simpa only [Path.last,Path.subpath_apply,Fin.val_last,he,Fin.last] using hp1
  calc
    D.card ≤ (A ×ˢ B).card := card_le_card_of_injOn f hm (Path.split_injective k (by omega)).injOn
    _ = A.card*B.card := card_product A B
    _ ≤ F k * F (n+3-k) := Nat.mul_le_mul
      (goodFibre_card_le G F hF k (by omega) z v)
      (goodFibre_card_le G F hF _ (by omega) v w)

/-- The sum over ALL possible connector-middle positions; zero when `n=0`. -/
def middleBound (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin n, F (i.val+2)*F (n+3-(i.val+2))

/-- Global physical-resource multiplicity, including unequal positions. -/
theorem middle_bound (F : ℕ → ℕ) (hF : 1 ≤ F 1) (n : ℕ)
    (C : Finset (Path G (n+3))) (z w : W)
    (hc : ∀ p ∈ C, Clean G F n p ∧ p.first = z ∧ p.last = w) (v : W) :
    (C.filter (fun p => v ∈ middle p)).card ≤ middleBound F n := by
  let E (i : Fin n) := C.filter (fun p => p ⟨i.val+2,by have := i.isLt; omega⟩ = v)
  have hcover : C.filter (fun p => v ∈ middle p) ⊆ univ.biUnion E := by
    intro p hp
    obtain ⟨hpC,hpv⟩ := mem_filter.mp hp
    rw [middle_eq_image] at hpv
    obtain ⟨i,_,hi⟩ := mem_image.mp hpv
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hpC,hi⟩⟩
  calc
    _ ≤ (univ.biUnion E).card := card_le_card hcover
    _ ≤ ∑ i : Fin n, (E i).card := card_biUnion_le
    _ ≤ middleBound F n := sum_le_sum (fun i _ =>
      fixed_middle_position_bound G F hF n C z w hc (i.val+2) (by omega)
        (by have := i.isLt; omega) v)

/-- Closed conflict-neighborhood cap (duplicates plus whole-middle conflicts). -/
def conflictBound (F : ℕ → ℕ) (n : ℕ) : ℕ := F (n+1)+n*middleBound F n

end Erdos571.SplitApex.Open
