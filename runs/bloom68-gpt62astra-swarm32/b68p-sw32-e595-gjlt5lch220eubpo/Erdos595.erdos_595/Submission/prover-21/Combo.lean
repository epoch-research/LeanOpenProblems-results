import FormalConjecturesUtil

/-! # End-homogeneous branch combs -/
namespace Erdos595.Comb
open Set Function
universe u

inductive Hist (A C : Type u) [Preorder A] : A → Type u where
  | node (a : A) (p : Iio a → C) (s : (j : Iio a) → Hist A C j.val) : Hist A C a

private def Hist.profile {A C : Type u} [Preorder A] {a : A} (q : Hist A C a) : Iio a → C :=
  match q with
  | .node _ p _ => p

private def Hist.past {A C : Type u} [Preorder A] {a : A} (q : Hist A C a) : (j : Iio a) → Hist A C j :=
  match q with
  | .node _ _ s => s

structure SplitAt {A : Type u} [Preorder A] {K : A → Type u}
    (R : ∀ i, K i → K i → Prop) (x y : ∀ i, K i) (i : A) : Prop where
  eq_prior : ∀ j < i, x j = y j
  arc : R i (x i) (y i)

section Build
variable {A C : Type u} [Preorder A] {K : A → Type u}
variable (R : ∀ i, K i → K i → Prop) (c : ((i : A) → K i) → ((i : A) → K i) → C)

private structure Storage (A C : Type u) [Preorder A] (K : A → Type u) (i : A) where
  trunk : K i
  witness : Hist A C i → ((a : A) → K a)

private def Fits {a : A} (prev : (j : Iio a) → Storage A C K j) (h : Hist A C a)
    (z : (i : A) → K i) : Prop :=
  ∀ j : Iio a, z j = (prev j).trunk ∧ c ((prev j).witness (h.past j)) z = h.profile j

private def Good {a : A} (prev : (j : Iio a) → Storage A C K j) (s : Storage A C K a) : Prop :=
  ∀ (h : Hist A C a) (z : (i : A) → K i), z a = s.trunk → Fits c prev h z →
    Fits c prev h (s.witness h) ∧ R a (s.witness h a) s.trunk

private theorem choose_good {a : A} (prev : (j : Iio a) → Storage A C K j)
    [Inhabited ((i : A) → K i)]
    (hχ : ∀ d : K a → Set (Hist A C a), ∃ l r, R a l r ∧ d l = d r) :
    ∃ s : Storage A C K a, Good R c prev s := by
  classical
  let D (r : K a) : Set (Hist A C a) := { h | ∃ x : (i : A) → K i, x a = r ∧ Fits c prev h x }
  obtain ⟨l,r,hlr,he⟩ := hχ D
  let g (h : Hist A C a) := if hp : h ∈ D l then hp.choose else default
  refine ⟨⟨r,g⟩, ?_⟩
  intro h z hz hf
  have hr : h ∈ D r := ⟨z,hz,hf⟩
  have hl : h ∈ D l := he.symm ▸ hr
  have hg : g h = hl.choose := dif_pos hl
  change Fits c prev h (g h) ∧ R a (g h a) r
  rw [hg]
  exact ⟨hl.choose_spec.2, hl.choose_spec.1.symm ▸ hlr⟩
end Build

section Focus
variable {A C : Type u} [Preorder A] [WellFoundedLT A] {K : A → Type u}
    (R : ∀ i, K i → K i → Prop) (c : ((i : A) → K i) → ((i : A) → K i) → C)
    (hχ : ∀ (i : A) (d : K i → Set (Hist A C i)), ∃ l r, R i l r ∧ d l = d r)

private noncomputable def storageFamily [Inhabited ((i : A) → K i)] (a : A) : Storage A C K a :=
  wellFounded_lt.fix (C := fun i : A ↦ Storage A C K i)
    (fun i prev ↦ (choose_good R c (fun j : Iio i ↦ prev j j.2) (hχ i)).choose) a

private theorem storage_good [Inhabited ((i : A) → K i)] (a : A) :
    Good R c (fun j : Iio a ↦ storageFamily R c hχ j) (storageFamily R c hχ a) := by
  conv =>
    arg 4
    unfold storageFamily
    rw [WellFounded.fix_eq]
  exact (choose_good R c _ (hχ a)).choose_spec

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
theorem focus : ∃ (z : (i : A) → K i) (x : A → (i : A) → K i),
    (∀ a, SplitAt R (x a) z a) ∧ ∀ i j, i < j → c (x i) (x j) = c (x i) z := by
  classical
  have hn (a : A) : Nonempty (K a) := ⟨(hχ a (fun _ ↦ ∅)).choose⟩
  let : Inhabited ((i : A) → K i) := ⟨fun i ↦ (hn i).some⟩
  let fs := storageFamily R c hχ
  let z := fun k ↦ (fs k).trunk
  let x := fun k ↦ (fs k).witness (actual c fs k)
  have hf (a : A) : Fits c (fun j : Iio a ↦ fs j) (actual c fs a) z := by
    intro j
    exact ⟨rfl, by rw [actual_profile, actual_past]⟩
  have hgood (a : A) := storage_good R c hχ a (actual c fs a) z rfl (hf a)
  refine ⟨z, x, fun a ↦ ⟨fun j hj ↦ ?_, (hgood a).2⟩, fun i j hij ↦ ?_⟩
  · exact ((hgood a).1 ⟨j,hj⟩).1
  · have hmatch := ((hgood j).1 ⟨i,hij⟩).2
    change c ((fs i).witness ((actual c fs j).past ⟨i,hij⟩)) (x j) =
      (actual c fs j).profile ⟨i,hij⟩ at hmatch
    rwa [actual_profile, actual_past] at hmatch
end Focus

theorem SplitAt.tooth {A : Type u} [Preorder A] {K : A → Type u} {R : ∀ i, K i → K i → Prop}
    {x y z : ∀ i, K i} {a b : A} (ha : SplitAt R x z a) (hb : SplitAt R y z b) (hab : a < b) :
    SplitAt R x y a :=
  ⟨fun i hi ↦ (ha.eq_prior i hi).trans (hb.eq_prior i (hi.trans hab)).symm,
    (hb.eq_prior a hab).symm ▸ ha.arc⟩

private structure Blob (P : Type u) where
  val : Set P

theorem alphabet (A C : Type u) [Preorder A] [WellFoundedLT A] :
    ∃ (K : Type u) (_ : LinearOrder K),
      ∀ c : (A → K) → (A → K) → C, ∃ (z : A → K) (x : A → A → K),
        (∀ a, SplitAt (fun _ : A ↦ (· < ·) : A → K → K → Prop) (x a) z a) ∧
        ∀ i j, i < j → c (x i) (x j) = c (x i) z := by
  classical
  let P := Σ i : A, Hist A C i
  let K := Blob (Set P)
  obtain ⟨l, _⟩ := exists_wellFoundedLT K
  let : LinearOrder K := l
  refine ⟨K, l, fun c ↦ focus (K := fun _ ↦ K) (fun _ ↦ (· < ·)) c ?_⟩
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
end Erdos595.Comb
