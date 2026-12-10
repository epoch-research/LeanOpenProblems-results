import Submission.DenseIface

/-! # Cluster visits in a family of erased traces -/
namespace EG184
open SimpleGraph
open scoped Classical

/-- The strings of distinct clusters visited by the return paths. -/
structure RouteShape (n k : ℕ) where
  len : Fin n → ℕ
  node : (j : Fin n) → Fin (len j + 1) → Fin k
  injective : ∀ j, Function.Injective (node j)

namespace RouteShape
variable {n k : ℕ} (T : RouteShape n k)
abbrev Job := (j : Fin n) × Fin (T.len j)
abbrev Stop := (j : Fin n) × Fin (T.len j + 1)
def whereAt (z : T.Stop) : Fin k := T.node z.1 z.2

variable {V : Type*}
/-- In each visited cluster, the entering terminal is either the main path start or the end of
an arriving portal. -/
def enter (s : Fin n → V) (b : T.Job → V) (z : T.Stop) : V :=
  Fin.cases (s z.1) (fun i ↦ b ⟨z.1,i⟩) z.2
/-- The exiting terminal is either the next portal's beginning or the main path end. -/
def leave (t : Fin n → V) (a : T.Job → V) (z : T.Stop) : V :=
  Fin.lastCases (t z.1) (fun i ↦ a ⟨z.1,i⟩) z.2

lemma eq_of_where {z y : T.Stop} (h : z.1 = y.1) (h2 : T.whereAt z = T.whereAt y) : z = y := by
  rcases z with ⟨j,m⟩
  rcases y with ⟨j',m'⟩
  dsimp at h
  subst j'
  exact congrArg (Sigma.mk j) (T.injective j h2)

theorem clusterCount (i : Fin k) :
    ((Finset.univ : Finset T.Stop).filter fun z ↦ T.whereAt z = i).card ≤ n := by
  classical
  simpa using Finset.card_le_card_of_injOn (fun z:T.Stop ↦ z.1)
    (s := (Finset.univ.filter fun z ↦ T.whereAt z = i)) (t := Finset.univ)
    (by simp [Set.MapsTo]) (fun z hz y hy h ↦ T.eq_of_where h <| (Finset.mem_filter.mp hz).2.trans
      ((Finset.mem_filter.mp hy).2.symm))

lemma enter_cases (s : Fin n → V) (b : T.Job → V) (z : T.Stop) :
    T.enter s b z = s z.1 ∨ ∃ i : Fin (T.len z.1), T.enter s b z = b ⟨z.1,i⟩ := by
  rcases z with ⟨j,m⟩
  induction m using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr ⟨i,rfl⟩

lemma leave_cases (t : Fin n → V) (a : T.Job → V) (z : T.Stop) :
    T.leave t a z = t z.1 ∨ ∃ i : Fin (T.len z.1), T.leave t a z = a ⟨z.1,i⟩ := by
  rcases z with ⟨j,m⟩
  induction m using Fin.lastCases with
  | last => exact Or.inl (by simp [leave])
  | cast i => exact Or.inr ⟨i,by simp [leave]⟩

lemma enter_cl (s : Fin n → V) (b : T.Job → V) (cl : V → Fin k)
    (hs : ∀ j, cl (s j) = T.node j 0)
    (hb : ∀ z, cl (b z) = T.node z.1 z.2.succ) (z : T.Stop) :
    cl (T.enter s b z) = T.whereAt z := by
  rcases z with ⟨j,m⟩
  induction m using Fin.cases with
  | zero => exact hs j
  | succ i => exact hb ⟨_,i⟩

lemma leave_cl (t : Fin n → V) (a : T.Job → V) (cl : V → Fin k)
    (ht : ∀ j, cl (t j) = T.node j (Fin.last (T.len j)))
    (ha : ∀ z, cl (a z) = T.node z.1 z.2.castSucc) (z : T.Stop) :
    cl (T.leave t a z) = T.whereAt z := by
  rcases z with ⟨j,m⟩
  induction m using Fin.lastCases with
  | last => simpa [leave,whereAt] using ht j
  | cast i => simpa [leave,whereAt] using ha ⟨j,i⟩

/-- The load on each terminal is bounded by its old path-end load plus its load in the chosen
portal pool. For the injection, each parent path visits a given cluster at most once. -/
theorem terminal_load (s t : Fin n → V) (a b : T.Job → V) (cl : V → Fin k)
    (he : ∀ z, cl (T.enter s b z) = T.whereAt z) (hl : ∀ z, cl (T.leave t a z) = T.whereAt z)
    (x : V) :
    ((Finset.univ : Finset T.Stop).filter (fun z ↦ T.enter s b z = x ∨ T.leave t a z = x)).card ≤
      ((Finset.univ : Finset (Fin n)).filter (fun j ↦ s j = x ∨ t j = x)).card +
        ((Finset.univ : Finset T.Job).filter (fun z ↦ a z = x ∨ b z = x)).card := by
  classical
  let Z := (Finset.univ : Finset T.Stop).filter fun z ↦ T.enter s b z = x ∨ T.leave t a z = x
  let A := (Finset.univ : Finset (Fin n)).filter fun j ↦ s j = x ∨ t j = x
  let B := (Finset.univ : Finset T.Job).filter fun z ↦ a z = x ∨ b z = x
  change Z.card ≤ A.card + B.card
  let f : T.Stop → Fin n := Sigma.fst
  let g : T.Job → Fin n := Sigma.fst
  have hcl (z : T.Stop) (hz : z ∈ Z) : T.whereAt z = cl x := by
    rcases (Finset.mem_filter.mp hz).2 with e | e
    · exact (he z).symm.trans <| congrArg cl e
    · exact (hl z).symm.trans <| congrArg cl e
  calc
    _ ≤ (A ∪ B.image g).card := by
      apply Finset.card_le_card_of_injOn f
      · intro z hz
        rcases (Finset.mem_filter.mp hz).2 with e | e
        · rcases T.enter_cases s b z with e' | ⟨i,hi⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (e'.symm.trans e)⟩)
          · exact Finset.mem_union_right _ <| Finset.mem_image.mpr
              ⟨⟨_,i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (hi.symm.trans e)⟩, rfl⟩
        · rcases T.leave_cases t a z with e' | ⟨i,hi⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (e'.symm.trans e)⟩)
          · exact Finset.mem_union_right _ <| Finset.mem_image.mpr
              ⟨⟨_,i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hi.symm.trans e)⟩, rfl⟩
      · exact fun z hz y hy h ↦ T.eq_of_where h ((hcl z hz).trans (hcl y hy).symm)
    _ ≤ A.card + (B.image g).card := Finset.card_union_le ..
    _ ≤ A.card + B.card := Nat.add_le_add_left Finset.card_image_le _
end RouteShape
end EG184
