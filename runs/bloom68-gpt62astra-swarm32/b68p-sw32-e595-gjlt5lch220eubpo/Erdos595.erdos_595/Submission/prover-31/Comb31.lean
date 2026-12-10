import FormalConjecturesUtil

/-! # End-homogeneous combs in a large branching space -/
namespace Erdos595.Branching
open Set Function
universe u

/-- The state needed to select the earlier branches and their prescribed colors. -/
inductive Hist (A C : Type u) [Preorder A] : A → Type u where
  | node (a : A) (p : Iio a → C) (s : (j : Iio a) → Hist A C j.val) : Hist A C a

private def Hist.profile {A C : Type u} [Preorder A] {a : A} (q : Hist A C a) : Iio a → C :=
  match q with
  | .node _ p _ => p
private def Hist.past {A C : Type u} [Preorder A] {a : A} (q : Hist A C a) : (j : Iio a) → Hist A C j :=
  match q with
  | .node _ _ s => s

structure Split {A K : Type u} [Preorder A] [Preorder K] (x y : A → K) (a : A) : Prop where
  prior : ∀ b < a, x b = y b
  lt : x a < y a

section
variable {A C K : Type u} [Preorder A] [LinearOrder K] (c : (A → K) → (A → K) → C)
private structure Storage (A C K : Type u) [Preorder A] (a : A) where
  trunk : K
  witness : Hist A C a → (A → K)
private def Fits {a : A} (prev : (j : Iio a) → Storage A C K j) (h : Hist A C a)
    (z : A → K) : Prop :=
  ∀ j : Iio a, z j = (prev j).trunk ∧ c ((prev j).witness (h.past j)) z = h.profile j
private def Good {a : A} (prev : (j : Iio a) → Storage A C K j) (s : Storage A C K a) : Prop :=
  ∀ (h : Hist A C a) (z : A → K), z a = s.trunk → Fits c prev h z →
    Fits c prev h (s.witness h) ∧ s.witness h a < s.trunk
private theorem choose_good {a : A} (prev : (j : Iio a) → Storage A C K j)
    [Inhabited K]
    (hχ : ∀ d : K → Set (Hist A C a), ∃ l r, l < r ∧ d l = d r) :
    ∃ s : Storage A C K a, Good c prev s := by
  classical
  let D (r : K) : Set (Hist A C a) := { h | ∃ x : A → K, x a = r ∧ Fits c prev h x }
  obtain ⟨l,r,hlr,he⟩ := hχ D
  let g (h : Hist A C a) := if hp : h ∈ D l then hp.choose else default
  refine ⟨⟨r,g⟩, ?_⟩
  intro h z hz hf
  have hr : h ∈ D r := ⟨z,hz,hf⟩
  have hl : h ∈ D l := he.symm ▸ hr
  have hg : g h = hl.choose := dif_pos hl
  change Fits c prev h (g h) ∧ g h a < r
  rw [hg]
  exact ⟨hl.choose_spec.2, hl.choose_spec.1.symm ▸ hlr⟩
variable [WellFoundedLT A]
    (hχ : ∀ (i : A) (d : K → Set (Hist A C i)), ∃ l r, l < r ∧ d l = d r)
private noncomputable def storageFamily [Inhabited K] (a : A) : Storage A C K a :=
  wellFounded_lt.fix (C := fun i : A ↦ Storage A C K i)
    (fun i prev ↦ (choose_good c (fun j : Iio i ↦ prev j j.2) (hχ i)).choose) a
private theorem storage_good [Inhabited K] (a : A) :
    Good c (fun j : Iio a ↦ storageFamily c hχ j) (storageFamily c hχ a) := by
  conv =>
    arg 3
    unfold storageFamily
    rw [WellFounded.fix_eq]
  exact (choose_good c _ (hχ a)).choose_spec
private noncomputable def actual (fs : (a : A) → Storage A C K a) (a : A) : Hist A C a :=
  wellFounded_lt.fix (C := fun i : A ↦ Hist A C i) (fun i prev ↦
    Hist.node i (fun j : Iio i ↦ c ((fs j).witness (prev j j.2)) (fun k ↦ (fs k).trunk))
      (fun j ↦ prev j j.2)) a
private theorem actual_profile (fs : (a : A) → Storage A C K a) (a : A) (j : Iio a) :
    (actual c fs a).profile j = c ((fs j).witness (actual c fs j)) (fun k ↦ (fs k).trunk) := by
  unfold actual
  nth_rw 1 [WellFounded.fix_eq]
  rfl
private theorem actual_past (fs : (a : A) → Storage A C K a) (a : A) (j : Iio a) :
    (actual c fs a).past j = actual c fs j := by
  unfold actual
  nth_rw 1 [WellFounded.fix_eq]
  rfl
include hχ in
private theorem focus [Inhabited K] : ∃ (z : A → K) (x : A → A → K),
    (∀ a, Split (x a) z a) ∧ ∀ i j, i < j → c (x i) (x j) = c (x i) z := by
  classical
  let fs := storageFamily c hχ
  let z := fun k ↦ (fs k).trunk
  let x := fun k ↦ (fs k).witness (actual c fs k)
  have hf (a : A) : Fits c (fun j : Iio a ↦ fs j) (actual c fs a) z := by
    intro j
    exact ⟨rfl, by rw [actual_profile, actual_past]⟩
  have hgood (a : A) := storage_good c hχ a (actual c fs a) z rfl (hf a)
  refine ⟨z, x, fun a ↦ ⟨fun j hj ↦ ?_, (hgood a).2⟩, fun i j hij ↦ ?_⟩
  · exact ((hgood a).1 ⟨j,hj⟩).1
  · have hmatch := ((hgood j).1 ⟨i,hij⟩).2
    change c ((fs i).witness ((actual c fs j).past ⟨i,hij⟩)) (x j) = (actual c fs j).profile ⟨i,hij⟩ at hmatch
    rwa [actual_profile, actual_past] at hmatch
end

lemma Split.tooth {A K : Type u} [Preorder A] [Preorder K] {x y z : A → K} {a b : A}
    (ha : Split x z a) (hb : Split y z b) (hab : a < b) : Split x y a :=
  ⟨fun i hi ↦ (ha.prior i hi).trans (hb.prior i (hi.trans hab)).symm,
    (hb.prior a hab).symm ▸ ha.lt⟩
private structure Blob (P : Type u) where
  val : Set P
  deriving Inhabited

theorem comb (A C : Type u) [Preorder A] [WellFoundedLT A] :
    ∃ (K : Type u) (_ : LinearOrder K) (_ : Inhabited K),
      ∀ c : (A → K) → (A → K) → C, ∃ (z : A → K) (x : A → A → K),
        (∀ a, Split (x a) z a) ∧ ∀ i j, i < j → c (x i) (x j) = c (x i) z := by
  classical
  let P := Σ i : A, Hist A C i
  let K := Blob (Set P)
  obtain ⟨l, _⟩ := exists_wellFoundedLT K
  letI : LinearOrder K := l
  refine ⟨K,l,inferInstance,fun c ↦ focus c ?_⟩
  intro a d
  have hi : ¬ Injective d := by
    intro hd
    apply cantor_injective (fun x : Set (Set P) ↦ Sigma.mk a '' d (⟨x⟩ : K))
    intro x y he
    have hi : Injective (@Sigma.mk A (Hist A C) a) := fun j k ha ↦ by simpa using ha
    have hx : (⟨x⟩ : K) = ⟨y⟩ := hd (Set.image_injective.mpr hi he)
    exact congrArg Blob.val hx
  obtain ⟨x, y, he, hn⟩ := not_injective_iff.mp hi
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨x,y,h,he⟩
  · exact ⟨y,x,h,he.symm⟩
end Erdos595.Branching
