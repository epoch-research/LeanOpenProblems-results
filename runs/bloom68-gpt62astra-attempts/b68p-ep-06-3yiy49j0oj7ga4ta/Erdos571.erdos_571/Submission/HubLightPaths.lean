import Submission.HubHeavyPaths
import Submission.HubLightPacking

/-! Counting and thinning links with two fixed hubs. The only short-path
estimate used is the light fiber bound and heredity. -/
namespace Hub.Light
open Finset Function
variable {V : Type} {m : ℕ}

abbrev Full (V : Type) (m : ℕ) := Seq V (m+3)

/-- Remove the two hub vertices, keeping both branch endpoints. -/
def center (p : Full V m) : Seq V (m+1) := fun i => p i.succ.castSucc

def hubs (p : Full V m) : V × V := (p 0, p (Fin.last _))
def branches (p : Full V m) : V × V := (center p 0, center p (Fin.last _))
noncomputable def interior (p : Full V m) : Finset V := open Classical in univ.image (mid (center p))

private theorem center_eq_slice (p : Full V m) : center p = slice p 1 (m+1) (by omega) := by
  funext i
  apply congrArg p
  apply Fin.ext
  simp [Nat.add_comm]

/-- In a box with fixed hubs and fixed ordered branches the full sequence is
specified by its central light path. -/
theorem branches_card {F : Family V} (hh : Hered F) {L : ℕ} (hb : Bounded F (m+2) L)
    (P : Finset (Full V m)) (h t : V × V)
    (hP : ∀ p ∈ P, p ∈ F (m+3) ∧ hubs p = h ∧ branches p = t) : P.card ≤ L := by
  classical
  apply le_trans _ (hb (m+1) (by omega) (by omega) t.1 t.2)
  apply card_le_card_of_injOn center
  · intro p hp
    obtain ⟨hf,_,ht⟩ := hP p hp
    exact Heavy.mem_fiber.mpr ⟨center_eq_slice p ▸ hh _ _ hf 1 (m+1) (by omega),
      congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  · intro p hp q hq he
    have hh' := (hP p hp).2.1.trans (hP q hq).2.1.symm
    funext i
    by_cases hz : i.val = 0
    · rw [show i = 0 from Fin.ext hz]; exact congrArg Prod.fst hh'
    by_cases hl : i.val = m+3
    · rw [show i = Fin.last _ from Fin.ext hl]; exact congrArg Prod.snd hh'
    let j : Fin (m+2) := ⟨i.val-1, by omega⟩
    have hj : j.succ.castSucc = i := Fin.ext (by dsimp [j]; omega)
    rw [← hj]; exact congrFun he j

open scoped Classical in
/-- The load bound is global in the fixed box. At interior position `i`,
split at distance `i+2` from the first hub; both windows have length in
`[1,m+1]`. A union bound covers the `m` possible positions. -/
theorem interior_load {F : Family V} (hh : Hered F) {L : ℕ} (hb : Bounded F (m+2) L)
    (S : Finset (Full V m)) (h : V × V) (hS : ∀ p ∈ S, p ∈ F (m+3) ∧ hubs p = h) (z : V) :
    (S.filter fun p => z ∈ interior p).card ≤ m*(L*L) := by
  classical
  let W (i : Fin m) := S.filter fun p => mid (center p) i = z
  have split (i : Fin m) : (W i).card ≤ L*L := by
    apply (Heavy.split_card hh (k := i.val+2) (by omega) (W i) h.1 z h.2 ?_).trans
      (Nat.mul_le_mul (hb _ (by omega) (by omega) _ _) (hb _ (by omega) (by omega) _ _))
    intro p hp
    obtain ⟨hs, hz⟩ := mem_filter.mp hp
    obtain ⟨hf, he⟩ := hS p hs
    exact ⟨hf,congrArg Prod.fst he,hz,congrArg Prod.snd he⟩
  have sub : (S.filter fun p => z ∈ interior p) ⊆ univ.biUnion W := by
    intro p hp
    obtain ⟨hs, hi⟩ := mem_filter.mp hp
    obtain ⟨i,_,hiz⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hs,hiz⟩⟩
  exact (card_le_card sub).trans (by simpa using card_biUnion_le_card_mul univ W (L*L) (fun i _ => split i))

def packCost (m L : ℕ) := (m*(m*(L*L))+1)*L

/-- Select one path per ordered branch pair and thin the representatives
simultaneously. This also applies when `m = 0` (empty interiors). -/
theorem exists_packed {F : Family V} (hh : Hered F) {L : ℕ} (hb : Bounded F (m+2) L)
    (P : Finset (Full V m)) (h : V × V) (hP : ∀ p ∈ P, p ∈ F (m+3) ∧ hubs p = h) :
    ∃ T ⊆ P, Set.InjOn branches (T : Set (Full V m)) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint (interior p) (interior q)) ∧
      P.card ≤ T.card * packCost m L := by
  classical
  let U := P.image branches
  have cover : Set.SurjOn (branches (m := m) (V := V)) (P : Set _) (U : Set _) := by
    intro t ht
    exact mem_image.mp ht
  obtain ⟨S,hSP,hinj,him⟩ := exists_subset_injOn_image_eq_of_surjOn (f := @branches V m) (P : Set _) U cover
  have hsize : P.card ≤ S.card * L := by
    rw [← card_image_of_injOn hinj, him,
      card_eq_sum_card_fiberwise (s := P) (t := U) (f := branches) (fun p hp => mem_image_of_mem _ hp)]
    apply U.sum_le_card_nsmul
    intro t _
    apply branches_card hh hb _ h t
    intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    exact ⟨(hP p hp).1,(hP p hp).2,ht⟩
  obtain ⟨T,hTS,hdis,hcount⟩ := HubTransfer571.thin_global S interior m (m*(L*L))
    (fun p _ => card_image_le.trans (by simp))
    (interior_load hh hb S h (fun p hp => hP p (hSP hp)))
  refine ⟨T,fun p hp => hSP (hTS hp),hinj.mono hTS,hdis,?_⟩
  exact hsize.trans ((Nat.mul_le_mul_right L hcount).trans_eq (Nat.mul_assoc ..))

end Hub.Light
