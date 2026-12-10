import Submission.HeavyCounts
import Submission.HeavyLevel

/-! Admissible paths and the disjoint-path richness of large endpoint fibers. -/

namespace Erdos571.Heavy
open Finset

variable {V : Type*}

/-- A simple path all of whose nonempty proper windows are in the prescribed families. -/
def Admiss (g : (j : ℕ) → Finset (Seq V j)) (G : SimpleGraph V) {l : ℕ} (p : Seq V l) : Prop :=
  Follows G p ∧ Function.Injective p ∧
    ∀ o m (_hm : 0 < m) (_h : m < l) (h' : o+m ≤ l), segment p o m h' ∈ g m

open scoped Classical in
noncomputable def endFiber {l : ℕ} (P : Finset (Seq V l)) (a b : V) : Finset (Seq V l) :=
  P.filter fun p ↦ p 0 = a ∧ p (Fin.last l) = b

@[simp] theorem mem_endFiber {l : ℕ} {P : Finset (Seq V l)} {a b : V} {p : Seq V l} :
    p ∈ endFiber P a b ↔ p ∈ P ∧ p 0 = a ∧ p (Fin.last l) = b := by
  classical
  exact mem_filter

/-- Bounded endpoint multiplicity at all lengths used in the definition of admissibility. -/
def PriorCaps (g : (j : ℕ) → Finset (Seq V j)) (l B₀ : ℕ) : Prop :=
  ∀ m, 0 < m → m < l → ∀ a b : V, (endFiber (g m) a b).card ≤ B₀

private theorem segment_at {l o m : ℕ} {p : Seq V l} {h : o+m ≤ l} {t : Fin (m+1)}
    {i : Fin (l+1)} (he : o+t.val = i.val) : segment p o m h t = p i :=
  congrArg p (Fin.ext he)

open scoped Classical in
/-- Fixing both endpoints and any *internal* vertex gives two proper windows, both light. -/
theorem count_through_admiss {g : (j : ℕ) → Finset (Seq V j)} {G : SimpleGraph V}
    {l B₀ : ℕ} (hg : PriorCaps g l B₀) (P : Finset (Seq V l)) (hP : ∀ p ∈ P, Admiss g G p)
    (i : Fin (l+1)) (hi : 0 < i.val) (hi' : i.val < l) (a v b : V) :
    (P.filter fun p ↦ p 0 = a ∧ p i = v ∧ p (Fin.last l) = b).card ≤ B₀^2 := by
  classical
  let pre (p : Seq V l) := segment p 0 i.val (by omega)
  let suf (p : Seq V l) := segment p i.val (l-i.val) (by omega)
  let X := endFiber (g i.val) a v
  let Y := endFiber (g (l-i.val)) v b
  calc
    _ ≤ (X ×ˢ Y).card := by
      apply card_le_card_of_injOn (fun p ↦ (pre p, suf p))
      · intro p hp
        obtain ⟨hp, h₀, hᵢ, h₁⟩ := mem_filter.mp hp
        have hseg := (hP p hp).2.2
        refine mem_product.mpr ⟨mem_endFiber.mpr ⟨hseg _ _ hi hi' (by omega), ?_, ?_⟩,
            mem_endFiber.mpr ⟨hseg _ _ (by omega) (by omega) (by omega), ?_, ?_⟩⟩
        · exact (segment_at (h := by omega) (by simp)).trans h₀
        · exact (segment_at (h := by omega) (by simp)).trans hᵢ
        · exact (segment_at (h := by omega) (by simp)).trans hᵢ
        · exact (segment_at (h := by omega) (by simp; omega)).trans h₁
      · intro p _ q _ he
        funext t
        by_cases ht : t.val ≤ i.val
        · exact eq_at_of_segment_eq (h := by omega) (congrArg Prod.fst he) t (by omega) (by omega)
        · exact eq_at_of_segment_eq (h := by omega) (congrArg Prod.snd he) t (by omega) (by omega)
    _ = X.card * Y.card := card_product ..
    _ ≤ B₀^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hg _ hi hi' _ _) (hg _ (by omega) (by omega) _ _)

open scoped Classical in
/-- At the second position, just the suffix is needed: fixing the initial vertex determines
any extension of that suffix. -/
theorem count_second_admiss {g : (j : ℕ) → Finset (Seq V j)} {G : SimpleGraph V}
    {l B₀ : ℕ} (hl : 2 ≤ l) (hg : PriorCaps g l B₀) (P : Finset (Seq V l))
    (hP : ∀ p ∈ P, Admiss g G p) (u v y : V) :
    (P.filter fun p ↦ p 0 = u ∧ p 1 = v ∧ p (Fin.last l) = y).card ≤ B₀ := by
  classical
  have h₁ : (1 : Fin (l+1)).val = 1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  let suf (p : Seq V l) := segment p 1 (l-1) (by omega)
  apply le_trans _ (hg (l-1) (by omega) (by omega) v y)
  apply card_le_card_of_injOn suf
  · intro p hp
    obtain ⟨hp,_,hv,hy⟩ := mem_filter.mp hp
    refine mem_endFiber.mpr ⟨(hP p hp).2.2 _ _ (by omega) (by omega) (by omega), ?_, ?_⟩
    · exact (segment_at (h := by omega) h₁.symm).trans hv
    · exact (segment_at (h := by omega) (by simp; omega)).trans hy
  · intro p hp q hq he
    funext t
    by_cases ht : t.val = 0
    · rw [show t = 0 from Fin.ext ht]
      exact (mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm
    · exact eq_at_of_segment_eq (h := by omega) he t (by omega) (by omega)

/-- A finite union bound with budgets scaled before summation, so it also works when the
budget on the right is not divisible by `K`. -/
theorem scaled_cover_bound {α ι : Type*} (A : Finset α) (T : Finset ι) (W : ι → Finset α)
    {K N : ℕ} (hcover : ∀ a ∈ A, ∃ t ∈ T, a ∈ W t)
    (hcost : ∀ t ∈ T, K * (W t).card ≤ N) : K * A.card ≤ T.card * N := by
  classical
  calc
    _ ≤ K * (T.biUnion W).card :=
      Nat.mul_le_mul_left _ (card_le_card fun a ha ↦ mem_biUnion.mpr (hcover a ha))
    _ ≤ K * ∑ t ∈ T, (W t).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ t ∈ T, K * (W t).card := mul_sum ..
    _ ≤ ∑ _ ∈ T, N := sum_le_sum hcost
    _ = _ := by simp

open scoped Classical in
/-- A fiber larger than all the possible forbidden internal incidences has a path avoiding
any prescribed set of at most `C` vertices internally. -/
theorem rich_of_many_admiss {g : (j : ℕ) → Finset (Seq V j)} {G : SimpleGraph V}
    {l B₀ C : ℕ} (hg : PriorCaps g l B₀) (P : Finset (Seq V l)) (hP : ∀ p ∈ P, Admiss g G p)
    (a b : V) (hlarge : C * (l+1) * B₀^2 < (endFiber P a b).card) : Rich G l C a b := by
  classical
  intro S hS
  suffices h : ∃ p ∈ endFiber P a b,
      ∀ i : Fin (l+1), i.val ≠ 0 → i.val ≠ l → p i ∉ S by
    obtain ⟨p,hp,havoid⟩ := h
    obtain ⟨hp,h₀,h₁⟩ := mem_endFiber.mp hp
    exact ⟨p,(hP p hp).1,(hP p hp).2.1,h₀,h₁,havoid⟩
  by_contra! hnone
  let T := S ×ˢ (univ : Finset (Fin (l+1)))
  let W (t : V × Fin (l+1)) : Finset (Seq V l) :=
    if 0 < t.2.val ∧ t.2.val < l then
      P.filter fun p ↦ p 0 = a ∧ p t.2 = t.1 ∧ p (Fin.last l) = b
    else ∅
  have hh := scaled_cover_bound (endFiber P a b) T W (K := 1) (N := B₀^2) (by
    intro p hp
    obtain ⟨i,hi,hi',his⟩ := hnone p hp
    have hint : 0 < i.val ∧ i.val < l := by omega
    refine ⟨(p i,i),mem_product.mpr ⟨his,mem_univ _⟩,?_⟩
    simp only [W, if_pos hint, mem_filter]
    exact ⟨(mem_endFiber.mp hp).1,(mem_endFiber.mp hp).2.1,by trivial,(mem_endFiber.mp hp).2.2⟩) (by
    intro t _
    by_cases ht : 0 < t.2.val ∧ t.2.val < l
    · simpa only [W,if_pos ht,one_mul] using count_through_admiss hg P hP t.2 ht.1 ht.2 a t.1 b
    · simp only [W,if_neg ht,card_empty,Nat.mul_zero,Nat.zero_le])
  simp only [one_mul, T, card_product, card_univ, Fintype.card_fin] at hh
  exact hlarge.not_ge (hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)))

open scoped Classical in
noncomputable def admissiblePaths [Fintype V] (g : (j : ℕ) → Finset (Seq V j))
    (G : SimpleGraph V) (l : ℕ) : Finset (Seq V l) := univ.filter (Admiss g G)

@[simp] theorem mem_admissiblePaths [Fintype V] {g : (j : ℕ) → Finset (Seq V j)}
    {G : SimpleGraph V} {l : ℕ} {p : Seq V l} : p ∈ admissiblePaths g G l ↔ Admiss g G p := by
  classical
  simp [admissiblePaths]

open scoped Classical in
noncomputable def heavyPart {l : ℕ} (A : Finset (Seq V l)) (B : ℕ) : Finset (Seq V l) :=
  A.filter fun p ↦ B < (endFiber A (p 0) (p (Fin.last l))).card

@[simp] theorem mem_heavyPart {l : ℕ} {A : Finset (Seq V l)} {B : ℕ} {p : Seq V l} :
    p ∈ heavyPart A B ↔ p ∈ A ∧ B < (endFiber A (p 0) (p (Fin.last l))).card := by
  classical
  exact mem_filter

/-- Local counting input for the recursion in terms of admissible paths. -/
def AdmissBound (k s l B₀ K : ℕ) : Prop :=
  ∃ B₁ D₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    D₀ ≤ D → (∀ v, G.degree v ≤ D) → ∀ g : (j : ℕ) → Finset (Seq V j), PriorCaps g l B₀ →
    ¬ Nonempty (DoubleHub G k s) →
    K * (heavyPart (admissiblePaths g G l) B₁).card ≤ Fintype.card V * D^l

/-- The one-level graph-theoretic bound implies the admissible version uniformly in the
previously chosen light families. -/
theorem admissBound_of_level {k s l B₀ K : ℕ} (hl : 2 ≤ l) (h : SingleLevel k s l B₀ K) :
    AdmissBound k s l B₀ K := by
  classical
  obtain ⟨C,D₀,h⟩ := h
  refine ⟨C*(l+1)*B₀^2,D₀,?_⟩
  intro V _ G _ D h₀ hD g hg hfree
  let A := admissiblePaths g G l
  let P := heavyPart A (C*(l+1)*B₀^2)
  have ha (p) (hp : p ∈ A) : Admiss g G p := mem_admissiblePaths.mp hp
  have hp (p) (h : p ∈ P) : Admiss g G p := ha p (mem_heavyPart.mp h).1
  exact h G D h₀ hD P (fun p h ↦ ⟨(hp p h).1,(hp p h).2.1⟩)
    (count_second_admiss hl hg P hp) (fun p h ↦ rich_of_many_admiss hg A ha _ _
      (mem_heavyPart.mp h).2) hfree

end Erdos571.Heavy
