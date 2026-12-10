import Submission.Seq

/-!
# Counting vertex sequences

Lengths count edges: a slice of length `m` specifies `m + 1` coordinates.
Splitting and the thin-cut estimates below apply to arbitrary sequences; only
counting extensions and counting paths use graph hypotheses.

* `splitAtEquiv` identifies sequences with pairs of slices agreeing at the split.
* `card_le_of_agreeOn` bounds a path family by `D ^ (n + 1 - I.card)` if its
  members agree on a nonempty set `I` of positions. `card_filter_slice_le` and
  `card_filter_first_apply_le` specialize this to a slice and a prescribed hit.
* `card_paths_lower_bound` gives `Fintype.card X * (d - n) ^ n` paths or more.
* `card_filter_fiber_apply_le_mul` bounds a fixed-coordinate part of an endpoint
  fiber by the product of two cut-fiber sizes; `card_filter_fiber_apply_le_sq`
  bounds that product by `A ^ 2` for an internal coordinate under `ThinCuts`.
-/

namespace E571.Seq

variable {X : Type} {n m : ℕ}

@[simp] theorem mem_paths [Fintype X] {G : SimpleGraph X} {p : Seq X n} :
    p ∈ paths G n ↔ path G p := by classical simp [paths]

@[simp] theorem mem_fiber {S : Finset (Seq X n)} {x y : X} {p : Seq X n} :
    p ∈ fiber S x y ↔ p ∈ S ∧ first p = x ∧ last p = y := by classical simp [fiber]

/-- The positions of a slice, embedded in the positions of the original sequence. -/
def sliceIndex (j m : ℕ) (hj : j + m ≤ n) : Fin (m + 1) ↪ Fin (n + 1) where
  toFun i := ⟨j + i.val, by omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem slice_apply (p : Seq X n) (j m : ℕ) (hj : j + m ≤ n) (i : Fin (m + 1)) :
    slice p j m hj i = p (sliceIndex j m hj i) := rfl

@[simp] theorem first_slice (p : Seq X n) (j m : ℕ) (hj : j + m ≤ n) :
    first (slice p j m hj) = p ⟨j, by omega⟩ := rfl

@[simp] theorem last_slice (p : Seq X n) (j m : ℕ) (hj : j + m ≤ n) :
    last (slice p j m hj) = p ⟨j + m, by omega⟩ := rfl

/-- A contiguous slice of a path is a path, including slices of length zero. -/
theorem path_slice {G : SimpleGraph X} {p : Seq X n} (hp : path G p)
    (j m : ℕ) (hj : j + m ≤ n) : path G (slice p j m hj) := by
  refine ⟨hp.1.comp (sliceIndex j m hj).injective, fun i => ?_⟩
  exact hp.2 ⟨j + i.val, by omega⟩

theorem slice_mem_cut [DecidableEq X] {S : Finset (Seq X n)} {p : Seq X n}
    (hp : p ∈ S) (j m : ℕ) (hj : j + m ≤ n) : slice p j m hj ∈ cut S j hj :=
  Finset.mem_image_of_mem _ hp

theorem cut_subset_paths [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    {S : Finset (Seq X n)} (hS : S ⊆ paths G n) (j m : ℕ) (hj : j + m ≤ n) :
    cut S j hj ⊆ paths G m := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact mem_paths.mpr (path_slice (mem_paths.mp (hS hp)) j m hj)

/-- Split into two slices, including coordinate `i` in both. -/
def splitAt (p : Seq X n) (i : Fin (n + 1)) : Seq X i.val × Seq X (n - i.val) :=
  (slice p 0 i.val (by omega), slice p i.val (n - i.val) (by omega))

/-- Join slices at `i`. At the common position we take the prefix's last value. -/
def glueAt (i : Fin (n + 1)) (a : Seq X i.val) (b : Seq X (n - i.val)) : Seq X n :=
  fun k => if h : k.val ≤ i.val then a ⟨k.val, by omega⟩ else b ⟨k.val - i.val, by omega⟩

@[simp] theorem first_splitAt_fst (p : Seq X n) (i : Fin (n + 1)) :
    first (splitAt p i).1 = first p := rfl

@[simp] theorem last_splitAt_fst (p : Seq X n) (i : Fin (n + 1)) :
    last (splitAt p i).1 = p i := by simp [splitAt]

@[simp] theorem first_splitAt_snd (p : Seq X n) (i : Fin (n + 1)) :
    first (splitAt p i).2 = p i := rfl

@[simp] theorem last_splitAt_snd (p : Seq X n) (i : Fin (n + 1)) :
    last (splitAt p i).2 = last p := congrArg p (Fin.ext (Nat.add_sub_of_le i.is_le))

@[simp] theorem glueAt_splitAt (p : Seq X n) (i : Fin (n + 1)) :
    glueAt i (splitAt p i).1 (splitAt p i).2 = p := by
  funext k
  by_cases h : k.val ≤ i.val
  · simp [glueAt, h, splitAt, slice]
  · simp [glueAt, h, splitAt, slice, Nat.add_sub_of_le (le_of_not_ge h)]

/-- A sequence is determined by its prefix and suffix sharing one position. -/
theorem splitAt_injective (i : Fin (n + 1)) : Function.Injective (fun p : Seq X n => splitAt p i) :=
  Function.LeftInverse.injective (g := fun s => glueAt i s.1 s.2) (fun p => glueAt_splitAt p i)

@[simp] theorem splitAt_glueAt (i : Fin (n + 1)) (a : Seq X i.val) (b : Seq X (n - i.val))
    (hab : last a = first b) : splitAt (glueAt i a b) i = (a, b) := by
  apply Prod.ext
  · funext k
    simp [splitAt, slice, glueAt, k.is_le]
  · funext k
    by_cases h : k.val = 0
    · have hk : k = 0 := Fin.ext h
      subst k
      simpa [splitAt, slice, glueAt, last, first, Fin.last] using hab
    · have hgt : ¬ i.val + k.val ≤ i.val := by omega
      simp [splitAt, slice, glueAt, hgt]

/-- The only compatibility condition for gluing two *sequences* is agreement
at their common coordinate. Gluing two paths need not give an injective path. -/
def splitAtEquiv (i : Fin (n + 1)) :
    Seq X n ≃ {s : Seq X i.val × Seq X (n - i.val) // last s.1 = first s.2} where
  toFun p := ⟨splitAt p i, by simp⟩
  invFun s := glueAt i s.val.1 s.val.2
  left_inv p := glueAt_splitAt p i
  right_inv s := Subtype.ext (splitAt_glueAt i s.val.1 s.val.2 s.property)

/-- A nonempty proper subset of the positions has a boundary edge in the line of positions. -/
private theorem exists_boundary_edge {I : Finset (Fin (n + 1))} (hI : I.Nonempty)
    (hne : I ≠ Finset.univ) : ∃ t : Fin n,
      (t.castSucc ∈ I ∧ t.succ ∉ I) ∨ (t.succ ∈ I ∧ t.castSucc ∉ I) := by
  by_contra h
  have step (t : Fin n) : t.castSucc ∈ I ↔ t.succ ∈ I := by
    constructor
    · intro ha
      by_contra hb
      exact h ⟨t, Or.inl ⟨ha, hb⟩⟩
    · intro hb
      by_contra ha
      exact h ⟨t, Or.inr ⟨hb, ha⟩⟩
  have same (i : Fin (n + 1)) : i ∈ I ↔ 0 ∈ I :=
    Fin.induction Iff.rfl (fun t ht => (step t).symm.trans ht) i
  obtain ⟨a, ha⟩ := hI
  exact hne (Finset.eq_univ_of_forall fun i => (same i).2 ((same a).1 ha))

section MaxDegree
variable [Fintype X] {G : SimpleGraph X} {D : ℕ}

open scoped Classical in
/-- If the paths of `S` agree on a nonempty set of positions `I`, each remaining
position costs at most one factor of the maximum degree. The fixed positions need
not be contiguous, nor do their common values need to be supplied. -/
theorem card_le_of_agreeOn (hD : ∀ x, G.degree x ≤ D) {S : Finset (Seq X n)}
    (hS : S ⊆ paths G n) {I : Finset (Fin (n + 1))} (hI : I.Nonempty)
    (hagree : ∀ p ∈ S, ∀ q ∈ S, ∀ i ∈ I, p i = q i) :
    S.card ≤ D ^ (n + 1 - I.card) := by
  classical
  generalize hk : n + 1 - I.card = k
  induction k generalizing I S with
  | zero =>
    have hle : I.card ≤ n + 1 := by simpa using I.card_le_univ
    have hfull : I = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    subst I
    rw [pow_zero]
    exact Finset.card_le_one.mpr fun p hp q hq => funext fun i => hagree p hp q hq i (by simp)
  | succ k ih =>
    obtain rfl | ⟨p₀, hp₀⟩ := S.eq_empty_or_nonempty
    · simp
    have hne : I ≠ Finset.univ := by rintro rfl; simp at hk
    obtain ⟨a, ha, b, hb, hadj⟩ : ∃ a ∈ I, ∃ b ∉ I, ∀ p ∈ S, G.Adj (p a) (p b) := by
      obtain ⟨t, ⟨ht, hs⟩ | ⟨hs, ht⟩⟩ := exists_boundary_edge hI hne
      · exact ⟨_, ht, _, hs, fun p hp => (mem_paths.mp (hS hp)).2 t⟩
      · exact ⟨_, hs, _, ht, fun p hp => ((mem_paths.mp (hS hp)).2 t).symm⟩
    have hmap (p : Seq X n) (hp : p ∈ S) : p b ∈ G.neighborFinset (p₀ a) := by
      rw [G.mem_neighborFinset, ← hagree p hp p₀ hp₀ a ha]
      exact hadj p hp
    have hcount (z : X) : (S.filter fun p => p b = z).card ≤ D ^ k := by
      apply ih (I := insert b I) ((Finset.filter_subset _ _).trans hS) (Finset.insert_nonempty _ _)
      · intro p hp q hq i hi
        obtain ⟨hpS, hpz⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqS, hqz⟩ := Finset.mem_filter.mp hq
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hpz.trans hqz.symm
        · exact hagree p hpS q hqS i hi
      · rw [Finset.card_insert_of_notMem hb]
        omega
    calc
      S.card = ∑ z ∈ G.neighborFinset (p₀ a), (S.filter fun p => p b = z).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun p => p b) (fun _ hp => hmap _ hp)
      _ ≤ ∑ _z ∈ G.neighborFinset (p₀ a), D ^ k := Finset.sum_le_sum fun z _ => hcount z
      _ = G.degree (p₀ a) * D ^ k := by simp
      _ ≤ D ^ (k + 1) := by rw [pow_succ, Nat.mul_comm (D ^ k)]; exact Nat.mul_le_mul_right _ (hD _)

open scoped Classical in
/-- Filter form of `card_le_of_agreeOn`, prescribing values only at positions in `I`. -/
theorem card_filter_coords_le (hD : ∀ x, G.degree x ≤ D) {S : Finset (Seq X n)}
    (hS : S ⊆ paths G n) {I : Finset (Fin (n + 1))} (hI : I.Nonempty) (v : Seq X n) :
    (S.filter fun p => ∀ i ∈ I, p i = v i).card ≤ D ^ (n + 1 - I.card) := by
  apply card_le_of_agreeOn hD ((Finset.filter_subset _ _).trans hS) hI
  intro p hp q hq i hi
  exact ((Finset.mem_filter.mp hp).2 i hi).trans ((Finset.mem_filter.mp hq).2 i hi).symm

open scoped Classical in
/-- Fixing any contiguous slice (in particular a prefix at `j = 0`) of length `m`
leaves at most `D ^ (n - m)` paths, even when `m = 0` or `m = n`. -/
theorem card_filter_slice_le (hD : ∀ x, G.degree x ≤ D) {S : Finset (Seq X n)}
    (hS : S ⊆ paths G n) (j m : ℕ) (hj : j + m ≤ n) (s : Seq X m) :
    (S.filter fun p => slice p j m hj = s).card ≤ D ^ (n - m) := by
  let I := Finset.univ.map (sliceIndex j m hj)
  have h := card_le_of_agreeOn hD (S := S.filter fun p => slice p j m hj = s)
    ((Finset.filter_subset _ _).trans hS) (I := I) Finset.univ_nonempty.map (by
      intro p hp q hq i hi
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
      exact congrFun ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) t)
  simpa [I] using h

open scoped Classical in
/-- Count all of `S` by its distinct `j, m` slices, with the same extension bound per slice. -/
theorem card_le_card_cut_mul (hD : ∀ x, G.degree x ≤ D) {S : Finset (Seq X n)}
    (hS : S ⊆ paths G n) (j m : ℕ) (hj : j + m ≤ n) :
    S.card ≤ (cut S j hj).card * D ^ (n - m) := by
  calc
    S.card = ∑ s ∈ cut S j hj, (S.filter fun p => slice p j m hj = s).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun p => slice p j m hj) (fun _ hp => slice_mem_cut hp j m hj)
    _ ≤ ∑ _s ∈ cut S j hj, D ^ (n - m) :=
      Finset.sum_le_sum fun s _ => card_filter_slice_le hD hS j m hj s
    _ = _ := by simp

open scoped Classical in
/-- Fixing one vertex at an arbitrary position. -/
theorem card_filter_apply_le (hD : ∀ x, G.degree x ≤ D) {S : Finset (Seq X n)}
    (hS : S ⊆ paths G n) (i : Fin (n + 1)) (x : X) :
    (S.filter fun p => p i = x).card ≤ D ^ n := by
  have h := card_le_of_agreeOn hD (S := S.filter fun p => p i = x)
    ((Finset.filter_subset _ _).trans hS) (Finset.singleton_nonempty i) (by
      intro p hp q hq k hk
      obtain rfl := Finset.mem_singleton.mp hk
      exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  simpa using h

open scoped Classical in
/-- Fixing values at two different, not necessarily adjacent positions. -/
theorem card_filter_apply_apply_le (hD : ∀ x, G.degree x ≤ D) {S : Finset (Seq X n)}
    (hS : S ⊆ paths G n) {i k : Fin (n + 1)} (hik : i ≠ k) (x y : X) :
    (S.filter fun p => p i = x ∧ p k = y).card ≤ D ^ (n - 1) := by
  have h := card_le_of_agreeOn hD (S := S.filter fun p => p i = x ∧ p k = y)
    ((Finset.filter_subset _ _).trans hS) (I := {i, k}) (Finset.insert_nonempty _ _) (by
      intro p hp q hq t ht
      obtain ⟨hpx, hpy⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨hqx, hqy⟩ := (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hpx.trans hqx.symm
      · exact hpy.trans hqy.symm)
  simpa [Finset.card_pair hik] using h

open scoped Classical in
/-- Paths starting at `x` and hitting `y` at the prescribed positive position `i`. -/
theorem card_filter_first_apply_le (hD : ∀ x, G.degree x ≤ D) {S : Finset (Seq X n)}
    (hS : S ⊆ paths G n) {i : Fin (n + 1)} (hi : 0 < i) (x y : X) :
    (S.filter fun p => first p = x ∧ p i = y).card ≤ D ^ (n - 1) :=
  card_filter_apply_apply_le hD hS (ne_of_lt hi) x y

open scoped Classical in
/-- A family starting at a common vertex has at most `D ^ m` *distinct prefixes*
of length `m` (as opposed to the number of extensions of a prescribed prefix). -/
theorem card_cut_prefix_le (hD : ∀ x, G.degree x ≤ D) {S : Finset (Seq X n)}
    (hS : S ⊆ paths G n) {x : X} (hroot : ∀ p ∈ S, first p = x) (m : ℕ) (hm : m ≤ n) :
    (cut (m := m) S 0 (by omega)).card ≤ D ^ m := by
  have h := card_le_of_agreeOn hD (cut_subset_paths hS 0 m (by omega))
    (Finset.singleton_nonempty 0) (by
      intro a ha b hb i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      obtain rfl := Finset.mem_singleton.mp hi
      exact (hroot p hp).trans (hroot q hq).symm)
  simpa using h

end MaxDegree

/-- Append an adjacent vertex not already in the sequence. -/
theorem path_snoc {G : SimpleGraph X} {p : Seq X n} {x : X} (hp : path G p)
    (hadj : G.Adj (last p) x) (hx : x ∉ Set.range p) : path G (Fin.snoc p x : Seq X (n + 1)) := by
  refine ⟨Fin.snoc_injective_iff.mpr ⟨hp.1, hx⟩, fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, last] using hadj
  | cast t => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp.2 t

@[simp] theorem paths_zero [Fintype X] (G : SimpleGraph X) : paths G 0 = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => mem_paths.mpr ⟨fun a b _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩

section MinDegree
variable [Fintype X] {G : SimpleGraph X} {d : ℕ}

open scoped Classical in
/-- Each path of length `n` extends in at least `d - n` ways: the last vertex
is not its own neighbor, so at most the `n` earlier vertices must be excluded. -/
theorem mul_le_card_paths_succ (hd : ∀ x, d ≤ G.degree x) (n : ℕ) :
    (paths G n).card * (d - n) ≤ (paths G (n + 1)).card := by
  classical
  let used (p : Seq X n) := Finset.univ.image fun i : Fin n => p i.castSucc
  let fresh (p : Seq X n) := G.neighborFinset (last p) \ used p
  have hcount (p : Seq X n) : d - n ≤ (fresh p).card := by
    have hused : (used p).card ≤ n := by
      simpa [used] using (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin n => p i.castSucc))
    calc
      d - n ≤ (G.neighborFinset (last p)).card - (used p).card :=
        (Nat.sub_le_sub_left hused d).trans (Nat.sub_le_sub_right (hd _) _)
      _ ≤ (fresh p).card := Finset.le_card_sdiff _ _
  have hext {p : Seq X n} (hp : path G p) {x : X} (hx : x ∈ fresh p) :
      path G (Fin.snoc p x : Seq X (n + 1)) := by
    obtain ⟨hnb, hunused⟩ := Finset.mem_sdiff.mp hx
    have hAdj := (G.mem_neighborFinset _ _).mp hnb
    refine path_snoc hp hAdj ?_
    rintro ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | last => exact hAdj.ne rfl
    | cast i => exact hunused (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  calc
    (paths G n).card * (d - n) = ∑ _p ∈ paths G n, (d - n) := by simp
    _ ≤ ∑ p ∈ paths G n, (fresh p).card := Finset.sum_le_sum fun p _ => hcount p
    _ = ((paths G n).sigma fresh).card := (Finset.card_sigma _ _).symm
    _ ≤ (paths G (n + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun a : (_ : Seq X n) × X => Fin.snoc a.1 a.2)
      · intro a ha
        obtain ⟨hp, hx⟩ := Finset.mem_sigma.mp ha
        exact mem_paths.mpr (hext (mem_paths.mp hp) hx)
      · rintro ⟨p, x⟩ _ ⟨q, y⟩ _ h
        obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.mp h
        rfl

open scoped Classical in
/-- Greedy lower bound, valid without assuming `n ≤ d` or that `X` is nonempty. -/
theorem card_paths_lower_bound (hd : ∀ x, d ≤ G.degree x) (n : ℕ) :
    Fintype.card X * (d - n) ^ n ≤ (paths G n).card := by
  induction n with
  | zero => simp [Seq]
  | succ n ih =>
    calc
      Fintype.card X * (d - (n + 1)) ^ (n + 1) ≤ Fintype.card X * (d - n) ^ (n + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (paths G n).card * (d - n) := by
        rw [pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ih
      _ ≤ _ := mul_le_card_paths_succ hd n

end MinDegree

section ThinCuts

open scoped Classical in
/-- With endpoints `x, y` and the value `z` at `i` fixed, splitting maps injectively
into the product of the corresponding prefix and suffix fibers. Not every pair
need arise from `T`, so this is in general an inequality. -/
theorem card_filter_fiber_apply_le_mul (T : Finset (Seq X n)) (i : Fin (n + 1)) (x y z : X) :
    ((fiber T x y).filter fun p => p i = z).card ≤
      (fiber (cut (m := i.val) T 0 (by omega)) x z).card *
        (fiber (cut (m := n - i.val) T i.val (by omega)) z y).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p : Seq X n => splitAt p i) _ (splitAt_injective i).injOn
  intro p hp
  obtain ⟨hf, hz⟩ := Finset.mem_filter.mp hp
  obtain ⟨hT, hx, hy⟩ := mem_fiber.mp hf
  exact Finset.mem_product.mpr ⟨
    mem_fiber.mpr ⟨slice_mem_cut hT _ _ _, by simpa using hx, by simpa using hz⟩,
    mem_fiber.mpr ⟨slice_mem_cut hT _ _ _, by simpa using hz, by simpa using hy⟩⟩

open scoped Classical in
/-- Thin proper cuts bound the multiplicity at a fixed *internal* coordinate
within an endpoint fiber by `A²`. No graph or path assumption is needed. -/
theorem card_filter_fiber_apply_le_sq {T : Finset (Seq X n)} {A : ℕ}
    (hT : ThinCuts T (n - 1) A) (i : Fin (n + 1)) (hi₀ : 0 < i.val) (hi₁ : i.val < n)
    (x y z : X) : ((fiber T x y).filter fun p => p i = z).card ≤ A ^ 2 := by
  rw [pow_two]
  exact (card_filter_fiber_apply_le_mul T i x y z).trans (Nat.mul_le_mul
    (hT 0 i.val (by omega) hi₀ (by omega) x z)
    (hT i.val (n - i.val) (by omega) (by omega) (by omega) z y))

end ThinCuts

end E571.Seq
