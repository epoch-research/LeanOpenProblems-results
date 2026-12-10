import Submission.Graph.UpperTransferBasic

/-! Localization and bounded-conflict selection of clean paths. -/
namespace Erdos571Proof
namespace UpperTransfer

open Function Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

def leftIndex (k : ℕ) : Fin (k + 3) := ⟨1, by omega⟩
def rightIndex (k : ℕ) : Fin (k + 3) := ⟨k + 1, by omega⟩
def innerIndex {k : ℕ} (i : Fin (k - 1)) : Fin (k + 3) :=
  ⟨i.val + 2, by have := i.isLt; omega⟩

def middle (p : Path G (k + 2)) : Path G k := p.subpath 1 k (by omega)
def ends (p : Path G (k + 2)) : V × V := (p (leftIndex k), p (rightIndex k))

def Conflict (p q : Path G (k + 2)) : Prop :=
  ends p = ends q ∨ ∃ i : Fin (k - 1), p (innerIndex i) = q (innerIndex i)

def conflictBound (k M : ℕ) : ℕ := (k - 1) * M ^ 2 + M

lemma conflict_refl (p : Path G (k + 2)) : Conflict p p := Or.inl rfl
lemma conflict_symm {p q : Path G (k + 2)} : Conflict p q → Conflict q p := by
  rintro (h | ⟨i, h⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨i, h.symm⟩

lemma path_ext_split {r a : ℕ} (ha : a ≤ r) {p q : Path G r}
    (hl : p.subpath 0 a (by omega) = q.subpath 0 a (by omega))
    (hr : p.subpath a (r - a) (by omega) = q.subpath a (r - a) (by omega)) : p = q := by
  ext i
  by_cases hi : i.val ≤ a
  · have h := congrArg (fun t : Path G a => t ⟨i.val, by omega⟩) hl
    simpa only [Path.subpath_apply, Nat.zero_add, Fin.eta] using h
  · have h := congrArg (fun t : Path G (r - a) => t ⟨i.val - a, by omega⟩) hr
    simpa only [Path.subpath_apply, Nat.add_sub_of_le (by omega : a ≤ i.val)] using h

lemma path_ext_middle {p q : Path G (k + 2)}
    (hs : p.start = q.start) (ht : p.finish = q.finish) (hm : middle p = middle q) : p = q := by
  ext i
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    simpa only [he, Path.start] using hs
  by_cases hj : i.val = k + 2
  · have he : i = Fin.last (k + 2) := Fin.ext hj
    simpa only [he, Path.finish] using ht
  · have h := congrArg (fun t : Path G k => t ⟨i.val - 1, by have := i.isLt; omega⟩) hm
    simpa only [middle, Path.subpath_apply, Nat.add_sub_of_le (by omega : 1 ≤ i.val)] using h

lemma edge_path_ext {p q : Path G 1} (hs : p.start = q.start)
    (ht : p.finish = q.finish) : p = q := by
  ext i
  fin_cases i <;> assumption

lemma shortBounded_mono {P S : Finset (Path G (k + 2))} {M : ℕ}
    (hS : S ⊆ P) (hP : ShortBounded P M) : ShortBounded S M := by
  classical
  intro len hl hk a ha x y
  exact (card_le_card (filter_subset_filter _ (image_subset_image hS))).trans (hP len hl hk a ha x y)

/-- Prefix and suffix determine a full path, and each has at most `M` choices. -/
lemma position_load {P S : Finset (Path G (k + 2))} {M : ℕ}
    (hS : S ⊆ P) (hP : ShortBounded P M) {u v : V}
    (hhubs : ∀ p ∈ S, p.start = u ∧ p.finish = v)
    (a : ℕ) (ha : 2 ≤ a) (hak : a ≤ k) (z : V) :
    (S.filter (fun p => p ⟨a, by omega⟩ = z)).card ≤ M ^ 2 := by
  classical
  let A := (P.image (fun p => p.subpath 0 a (by omega))).filter
    (fun p => p.start = u ∧ p.finish = z)
  let B := (P.image (fun p => p.subpath a (k + 2 - a) (by omega))).filter
    (fun p => p.start = z ∧ p.finish = v)
  have hA : A.card ≤ M := hP a (by omega) hak 0 (by omega) u z
  have hB : B.card ≤ M := hP (k + 2 - a) (by omega) (by omega) a (by omega) z v
  have hinj : (S.filter (fun p => p ⟨a, by omega⟩ = z)).card ≤ (A ×ˢ B).card := by
    apply card_le_card_of_injOn (fun p =>
      (p.subpath 0 a (by omega), p.subpath a (k + 2 - a) (by omega)))
    · intro p hp
      obtain ⟨hpS, hpz⟩ := mem_filter.mp hp
      obtain ⟨hs, ht⟩ := hhubs p hpS
      apply mem_product.mpr
      constructor
      · refine mem_filter.mpr ⟨mem_image_of_mem _ (hS hpS), hs, ?_⟩
        change p ⟨0 + a, _⟩ = z
        simpa only [Nat.zero_add] using hpz
      · refine mem_filter.mpr ⟨mem_image_of_mem _ (hS hpS), hpz, ?_⟩
        change p ⟨a + (k + 2 - a), _⟩ = v
        change p ⟨k + 2, _⟩ = v at ht
        simpa only [Nat.add_sub_of_le (by omega : a ≤ k + 2)] using ht
    · intro p _ q _ he
      exact path_ext_split (by omega : a ≤ k + 2) (congrArg Prod.fst he) (congrArg Prod.snd he)
  calc
    _ ≤ (A ×ˢ B).card := hinj
    _ = A.card * B.card := card_product _ _
    _ ≤ M * M := Nat.mul_le_mul hA hB
    _ = _ := (pow_two M).symm

/-- With fixed hubs, the middle subpath determines the full path. -/
lemma endpoint_load (hk : 1 ≤ k) {P S : Finset (Path G (k + 2))} {M : ℕ}
    (hS : S ⊆ P) (hP : ShortBounded P M) {u v : V}
    (hhubs : ∀ p ∈ S, p.start = u ∧ p.finish = v) (x y : V) :
    (S.filter (fun p => ends p = (x, y))).card ≤ M := by
  classical
  apply le_trans (card_le_card_of_injOn (fun p => middle p) ?_ ?_)
    (hP k hk le_rfl 1 (by omega) x y)
  · intro p hp
    obtain ⟨hpS, he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem _ (hS hpS), ?_⟩
    simpa only [middle, Path.subpath_start, Path.subpath_finish, ends, leftIndex, rightIndex,
      Nat.add_comm] using And.intro (congrArg Prod.fst he) (congrArg Prod.snd he)
  · intro p hp q hq he
    have hp' := hhubs p (mem_filter.mp hp).1
    have hq' := hhubs q (mem_filter.mp hq).1
    exact path_ext_middle (hp'.1.trans hq'.1.symm) (hp'.2.trans hq'.2.symm) he

/-- A closed conflict neighborhood has at most `(k-1) M² + M` paths. -/
lemma conflict_load (hk : 1 ≤ k) {P S : Finset (Path G (k + 2))} {M : ℕ}
    (hS : S ⊆ P) (hP : ShortBounded P M) {u v : V}
    (hhubs : ∀ p ∈ S, p.start = u ∧ p.finish = v) (p : Path G (k + 2)) :
    (S.filter (Conflict p)).card ≤ conflictBound k M := by
  classical
  let A := S.filter (fun q => ends q = ends p)
  let F := fun i : Fin (k - 1) => S.filter (fun q => q (innerIndex i) = p (innerIndex i))
  have hsub : S.filter (Conflict p) ⊆ A ∪ univ.biUnion F := by
    intro q hq
    obtain ⟨hq, he | ⟨i, hi⟩⟩ := mem_filter.mp hq
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, he.symm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hq, hi.symm⟩⟩)
  calc
    _ ≤ (A ∪ univ.biUnion F).card := card_le_card hsub
    _ ≤ A.card + (univ.biUnion F).card := card_union_le _ _
    _ ≤ M + ∑ i : Fin (k - 1), (F i).card :=
      Nat.add_le_add (endpoint_load hk hS hP hhubs (ends p).1 (ends p).2) card_biUnion_le
    _ ≤ M + ∑ _i : Fin (k - 1), M ^ 2 := Nat.add_le_add_left
      (sum_le_sum (fun i _ => position_load hS hP hhubs (i.val + 2)
        (by omega) (by have := i.isLt; omega) (p (innerIndex i)))) M
    _ = _ := by simp [conflictBound, Nat.add_comm]

/-- Retain a constant fraction, then localize at two hubs and remove conflicts.
All counting is integral, before the final real-valued density estimate. -/
theorem packed_paths [Fintype V] [Nonempty V] (hk : 1 ≤ k)
    (P : Finset (Path G (k + 2))) {M : ℕ} (hP : ShortBounded P M) :
    ∃ (f : V → Fin (k + 3)) (u v : V) (T : Finset (Path G (k + 2))),
      T ⊆ P ∧
      P.card ≤ (k + 3) ^ (k + 3) * Fintype.card V ^ 2 * conflictBound k M * T.card ∧
      (∀ p ∈ T, p.start = u ∧ p.finish = v) ∧
      (∀ p ∈ T, ∀ i, f (p i) = i) ∧
      (T : Set (Path G (k + 2))).Pairwise (fun p q => ¬ Conflict p q) := by
  classical
  obtain ⟨f, hf⟩ := choose_layers (by omega : 0 < k + 3) P
    (fun p => ⟨p.vertex, p.injective⟩)
  let S := P.filter (fun p => ∀ i, f (p i) = i)
  obtain ⟨⟨u,v⟩, huv⟩ := largest_fiber S (fun p => (p.start, p.finish))
  let R := S.filter (fun p => (p.start, p.finish) = (u, v))
  have hRP : R ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
  have hhubs : ∀ p ∈ R, p.start = u ∧ p.finish = v := by
    intro p hp
    exact Prod.mk.inj (mem_filter.mp hp).2
  obtain ⟨T, hTR, hcard, hpair⟩ := select_no_conflicts R Conflict conflict_refl conflict_symm
    (fun p _ => conflict_load hk hRP hP hhubs p)
  refine ⟨f, u, v, T, hTR.trans hRP, ?_, fun p hp => hhubs p (hTR hp), ?_, hpair⟩
  · have h1 : P.card ≤ (k + 3) ^ (k + 3) * S.card := hf
    have h2 : S.card ≤ Fintype.card V ^ 2 * R.card := by
      simpa [Fintype.card_prod, pow_two, R] using huv
    calc
      P.card ≤ (k + 3) ^ (k + 3) * (Fintype.card V ^ 2 * R.card) :=
        h1.trans (Nat.mul_le_mul_left _ h2)
      _ ≤ (k + 3) ^ (k + 3) * (Fintype.card V ^ 2 * (conflictBound k M * T.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
      _ = _ := by ring
  · intro p hp
    exact (mem_filter.mp (mem_filter.mp (hTR hp)).1).2

/-- Length-one segments have unique ordered endpoints, so cleaning is automatic. -/
lemma shortBounded_one (P : Finset (Path G (1 + 2))) : ShortBounded P 1 := by
  classical
  intro len hl hu a ha x y
  have he : len = 1 := by omega
  subst len
  apply card_le_one.mpr
  intro p hp q hq
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  exact edge_path_ext (hp'.1.trans hq'.1.symm) (hp'.2.trans hq'.2.symm)

/-- The elementary length-three reservoir, independent of the forbidden graph. -/
theorem clean_one {U : Type*} (H : SimpleGraph U) : CleanForcing H 1 := by
  classical
  intro K hK
  refine ⟨1, 6, 1 / 8, le_rfl, by norm_num, by norm_num, ?_⟩
  intro n d hd G _ hmin _ _
  refine ⟨univ, ?_, shortBounded_one _⟩
  have hc := mul_pow_sub_le_card_paths G hmin 3
  have hc' : (n : ℝ) * ((d - 3 : ℕ) : ℝ) ^ 3 ≤ Fintype.card (Path G 3) := by
    simpa only [Fintype.card_fin] using (show (Fintype.card (Fin n) : ℝ) *
      ((d - 3 : ℕ) : ℝ) ^ 3 ≤ Fintype.card (Path G 3) by exact_mod_cast hc)
  have hd' : (d : ℝ) / 2 ≤ ((d - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ d)]
    norm_num
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' 3)
    (show (0 : ℝ) ≤ n by positivity)
  simp only [Fintype.card_fin, card_univ]
  calc
    (1 / 8 : ℝ) * n * (d : ℝ) ^ 3 = n * ((d : ℝ) / 2) ^ 3 := by ring
    _ ≤ n * ((d - 3 : ℕ) : ℝ) ^ 3 := hp
    _ ≤ _ := hc'

end UpperTransfer
end Erdos571Proof
