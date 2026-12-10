import Submission.LightListsTuple

/-! Recursive light paths, and multiplicity bounds obtained by splitting at a hit. -/
namespace T571.LightLists
open Finset SimpleGraph
open scoped Classical

variable {X : Type} [Fintype X] (G : SimpleGraph X) (f : ℕ → ℕ)

/-- Admissibility uses *every* proper nonempty contiguous segment. -/
private noncomputable def fromShorter (j : ℕ) (short : ∀ t, t < j → Finset (Seq X t)) :=
  (paths G j).filter (fun p ↦ ∀ t, 0 < t → ∀ ht : t < j,
    ∀ a (h : a+t ≤ j), seg p a t h ∈ short t ht)

/-- Lightness is a cutoff on admissible paths, not on unrestricted paths. -/
noncomputable def light (j : ℕ) : Finset (Seq X j) :=
  let S := fromShorter G j (fun t _ ↦ light t)
  S.filter (fun p ↦ (Fiber S (p 0) (p (Fin.last j))).card ≤ f j)
termination_by j

noncomputable def admissible (j : ℕ) : Finset (Seq X j) :=
  fromShorter G j (fun t _ ↦ light G f t)

noncomputable def bulky (j : ℕ) : Finset (Seq X j) :=
  (admissible G f j).filter (fun p ↦ f j < (Fiber (admissible G f j) (p 0) (p (Fin.last j))).card)

theorem mem_admissible {j : ℕ} {p : Seq X j} : p ∈ admissible G f j ↔
    IsPath G p ∧ ∀ t, 0 < t → t < j → ∀ a (h : a+t ≤ j), seg p a t h ∈ light G f t := by
  simp only [admissible, fromShorter, mem_filter, mem_paths]

theorem mem_light {j : ℕ} {p : Seq X j} : p ∈ light G f j ↔ p ∈ admissible G f j ∧
    (Fiber (admissible G f j) (p 0) (p (Fin.last j))).card ≤ f j := by
  rw [light]
  exact mem_filter

theorem light_fiber_le (j : ℕ) (x y : X) : (Fiber (light G f j) x y).card ≤ f j := by
  rcases (Fiber (light G f j) x y).eq_empty_or_nonempty with he | ⟨p,hp⟩
  · simp [he]
  · obtain ⟨hl,hx,hy⟩ := mem_filter.mp hp
    have hc := ((mem_light G f).mp hl).2
    rw [hx,hy] at hc
    apply le_trans (card_le_card (t := Fiber (admissible G f j) x y) ?_) hc
    exact fun q hq ↦ mem_filter.mpr ⟨((mem_light G f).mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩

theorem bulky_big {j : ℕ} (p : Seq X j) (hp : p ∈ bulky G f j) :
    f j < (Fiber (bulky G f j) (p 0) (p (Fin.last j))).card := by
  have big := (mem_filter.mp hp).2
  apply big.trans_le (card_le_card ?_)
  intro q hq
  obtain ⟨hq,hx,hy⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq, by simpa only [hx,hy] using big⟩, hx,hy⟩

omit [Fintype X] in
/-- An ordered pair of ends determines the entire one-edge tuple. -/
theorem fiber_one_le (S : Finset (Seq X 1)) (x y : X) : (Fiber S x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_,hx,hy⟩ := mem_filter.mp hp
  obtain ⟨_,hx',hy'⟩ := mem_filter.mp hq
  funext i
  fin_cases i
  · exact hx.trans hx'.symm
  · exact hy.trans hy'.symm

theorem bulky_one_empty (h : 1 ≤ f 1) : bulky G f 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact ((fiber_one_le _ _ _).trans h).not_gt ((mem_filter.mp hp).2)

omit [Fintype X] in
/-- An explicit index identity for accessing the endpoints of a block. -/
theorem seg_at {l a j : ℕ} (p : Seq X l) {h : a+j ≤ l} (i : Fin (j+1))
    (b : Fin (l+1)) (eq : a+i.val = b.val) : seg p a j h i = p b :=
  congrArg p (Fin.ext eq)

/-- In *any* anchored list, a prescribed hit bounds the two pieces independently,
provided both pieces are light. -/
theorem hit_le {l : ℕ} (P : Finset (Seq X l)) (i : Fin (l+1)) (u v z : X)
    (ends : ∀ p ∈ P, p 0 = u ∧ p (Fin.last l) = v)
    (parts : ∀ p ∈ P, seg p 0 i.val (by omega) ∈ light G f i.val ∧
      seg p i.val (l-i.val) (by omega) ∈ light G f (l-i.val)) :
    (P.filter (fun p ↦ p i = z)).card ≤ f i.val * f (l-i.val) := by
  apply le_trans (card_le_split (l := l) (s := i.val) (t := l-i.val) (by omega) _
    (Fiber (light G f i.val) u z) (Fiber (light G f (l-i.val)) z v) ?_)
    (Nat.mul_le_mul (light_fiber_le ..) (light_fiber_le ..))
  intro p hp
  obtain ⟨hp,hz⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := parts p hp
  obtain ⟨hu,hv⟩ := ends p hp
  refine ⟨mem_filter.mpr ⟨h₁, (seg_at p 0 0 (by simp)).trans hu,
    (seg_at p (Fin.last i.val) i (by simp)).trans hz⟩,
    mem_filter.mpr ⟨h₂, (seg_at p 0 i (by simp)).trans hz,
    (seg_at p (Fin.last _) (Fin.last l) (by simp only [Fin.val_last]; omega)).trans hv⟩⟩

theorem bulky_caps (mono : Monotone f) (j : ℕ) : Caps (bulky G f j) (f (j-1)^2) := by
  intro x y z i hpos hlt
  let P := Fiber (bulky G f j) x y
  have ends (p) (hp : p ∈ P) := (mem_filter.mp hp).2
  have parts (p) (hp : p ∈ P) := ((mem_admissible G f).mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  calc
    _ ≤ f i.val * f (j-i.val) := hit_le G f P i x y z ends (fun p hp ↦
      ⟨parts p hp _ (by omega) hlt 0 _, parts p hp _ (by omega) (by omega) i.val _⟩)
    _ ≤ f (j-1) * f (j-1) := Nat.mul_le_mul (mono (by omega)) (mono (by omega))
    _ = _ := (pow_two _).symm

/-- All positive-length segments through length `k` have passed their lightness tests. -/
def Clean {l : ℕ} (k : ℕ) (p : Seq X l) : Prop := ∀ j, 0 < j → j ≤ k →
  ∀ a (h : a+j ≤ l), seg p a j h ∈ light G f j

/-- A nonlight segment of minimum length is admissible heavy. Equivalently,
avoiding admissible heavy segments suffices for cleanliness. -/
theorem clean_of_avoid {l k : ℕ} {p : Seq X l} (hp : IsPath G p)
    (avoid : ∀ j, 0 < j → j ≤ k → ∀ a (h : a+j ≤ l), seg p a j h ∉ bulky G f j) :
    Clean G f k p := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hk a h
    have ha : seg p a j h ∈ admissible G f j := by
      apply (mem_admissible ..).mpr
      refine ⟨seg_path hp .., fun t hpos ht b hb ↦ ?_⟩
      rw [seg_seg]
      exact ih t ht hpos (ht.le.trans hk) _ _
    exact (mem_light ..).mpr ⟨ha, le_of_not_gt (fun big ↦
      avoid j hj hk a h (mem_filter.mpr ⟨ha,big⟩))⟩

end T571.LightLists
