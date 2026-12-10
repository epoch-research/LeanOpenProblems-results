import Submission.Upper.PathInteriors

/-!
# Recursively admissible and good paths

The recursion is well founded on path length. A path is admissible when every
nonempty proper contiguous segment is good. It is good when it is admissible
and its ordered endpoint pair has at most `C k` admissible length-`k` paths.
The definitions count actual finite injective paths, not abstract multiplicity
certificates.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper.FPath

open Finset Function

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Good paths, defined by strong recursion on length. -/
noncomputable def Good (C : ℕ → ℕ) (k : ℕ) (p : FPath G k) : Prop := by
  classical
  let adm : FPath G k → Prop := fun q =>
    ∀ (a b : ℕ) (hab : a + b ≤ k), 0 < b → b < k → Good C b (q.segment a b hab)
  exact adm p ∧ ((univ : Finset (FPath G k)).filter (fun q =>
    adm q ∧ q.val.start = p.val.start ∧ q.val.finish = p.val.finish)).card ≤ C k
termination_by k
decreasing_by omega

/-- Every nonempty proper contiguous segment is good. -/
def Admissible (C : ℕ → ℕ) (k : ℕ) (p : FPath G k) : Prop :=
  ∀ (a b : ℕ) (hab : a + b ≤ k), 0 < b → b < k → Good C b (p.segment a b hab)

/-- The entire finite admissible family with fixed ordered endpoints. -/
noncomputable def admissiblePaths (C : ℕ → ℕ) (k : ℕ) (x y : V) : Finset (FPath G k) := by
  classical
  exact univ.filter (fun p => Admissible C k p ∧ p.val.start = x ∧ p.val.finish = y)

@[simp] theorem mem_admissiblePaths (C : ℕ → ℕ) (k : ℕ) (x y : V) (p : FPath G k) :
    p ∈ admissiblePaths (G := G) C k x y ↔ Admissible C k p ∧ p.val.start = x ∧ p.val.finish = y := by
  classical
  simp [admissiblePaths]

/-- Unfold the recursion once; all recursive occurrences are shorter paths. -/
theorem good_iff (C : ℕ → ℕ) (k : ℕ) (p : FPath G k) :
    Good C k p ↔ Admissible C k p ∧
      (admissiblePaths (G := G) C k p.val.start p.val.finish).card ≤ C k := by
  rw [Good]
  rfl

theorem Good.admissible {C : ℕ → ℕ} {k : ℕ} {p : FPath G k} (hp : Good C k p) :
    Admissible C k p := (good_iff C k p).mp hp |>.1

theorem Good.count_le {C : ℕ → ℕ} {k : ℕ} {p : FPath G k} (hp : Good C k p) :
    (admissiblePaths (G := G) C k p.val.start p.val.finish).card ≤ C k :=
  (good_iff C k p).mp hp |>.2

/-- Heavy means admissible but not good. -/
def Heavy (C : ℕ → ℕ) (k : ℕ) (p : FPath G k) : Prop :=
  Admissible C k p ∧ ¬ Good C k p

theorem Heavy.count_lt {C : ℕ → ℕ} {k : ℕ} {p : FPath G k} (hp : Heavy C k p) :
    C k < (admissiblePaths (G := G) C k p.val.start p.val.finish).card := by
  have hn : ¬ (admissiblePaths (G := G) C k p.val.start p.val.finish).card ≤ C k := by
    intro h
    exact hp.2 ((good_iff C k p).mpr ⟨hp.1, h⟩)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A single oriented edge is determined by its endpoints. -/
theorem eq_of_endpoints_one (p q : FPath G 1)
    (hs : p.val.start = q.val.start) (ht : p.val.finish = q.val.finish) : p = q := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hs
  · exact ht

/-- There is at most one admissible length-one path per ordered endpoint pair. -/
theorem card_admissible_one_le (C : ℕ → ℕ) (x y : V) :
    (admissiblePaths (G := G) C 1 x y).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro p hp q hq
  rw [mem_admissiblePaths] at hp hq
  exact eq_of_endpoints_one p q (hp.2.1.trans hq.2.1.symm) (hp.2.2.trans hq.2.2.symm)

/-- The base convention `C 1 = 1` makes every length-one path good. -/
theorem good_one (C : ℕ → ℕ) (hC : 1 ≤ C 1) (p : FPath G 1) : Good C 1 p := by
  rw [good_iff]
  refine ⟨?_, (card_admissible_one_le (G := G) C _ _).trans hC⟩
  intro a b hab hb hk
  omega

/-- The multiplicity bound for a fixed internal position. Both proper pieces
are good, so splitting injects the family into two bounded admissible families. -/
theorem admissible_fixed_position_bound (C : ℕ → ℕ) (k i : ℕ)
    (hi : 0 < i) (hik : i < k) (x y w : V) (s : Finset (FPath G k))
    (hs : ∀ p ∈ s, Admissible C k p ∧ p.val.start = x ∧ p.val.finish = y ∧
      p.vertex ⟨i, by omega⟩ = w) :
    s.card ≤ C i * C (k - i) := by
  classical
  by_cases hempty : s = ∅
  · simp [hempty]
  obtain ⟨p₀, hp₀⟩ := nonempty_iff_ne_empty.mpr hempty
  let A := admissiblePaths (G := G) C i x w
  let B := admissiblePaths (G := G) C (k - i) w y
  have hpre (p : FPath G k) (hp : p ∈ s) : Good C i (p.segment 0 i (by omega)) :=
    (hs p hp).1 0 i (by omega) hi hik
  have hsuf (p : FPath G k) (hp : p ∈ s) :
      Good C (k - i) (p.segment i (k - i) (by omega)) :=
    (hs p hp).1 i (k - i) (by omega) (by omega) (by omega)
  have hA (p : FPath G k) (hp : p ∈ s) : p.segment 0 i (by omega) ∈ A := by
    rw [mem_admissiblePaths]
    refine ⟨(hpre p hp).admissible, ?_, ?_⟩
    · exact (hs p hp).2.1
    · simpa [segment, FWalk.finish_segment, vertex] using (hs p hp).2.2.2
  have hB (p : FPath G k) (hp : p ∈ s) : p.segment i (k - i) (by omega) ∈ B := by
    rw [mem_admissiblePaths]
    refine ⟨(hsuf p hp).admissible, ?_, ?_⟩
    · exact (hs p hp).2.2.2
    · simpa [segment, FWalk.segment, Nat.add_sub_of_le (le_of_lt hik), FWalk.finish, Fin.last]
        using (hs p hp).2.2.1
  have hAc : A.card ≤ C i := by
    have hends := (mem_admissiblePaths (G := G) C i x w _).mp (hA p₀ hp₀)
    simpa only [hends.2.1, hends.2.2] using (hpre p₀ hp₀).count_le
  have hBc : B.card ≤ C (k - i) := by
    have hends := (mem_admissiblePaths (G := G) C (k - i) w y _).mp (hB p₀ hp₀)
    simpa only [hends.2.1, hends.2.2] using (hsuf p₀ hp₀).count_le
  exact (card_le_mul_of_segments s i (le_of_lt hik) A B hA hB).trans (Nat.mul_le_mul hAc hBc)

/-- Audit constant `D_k = ∑_{i=1}^{k-1} C_i C_(k-i)`. Only smaller indices
occur, so this constant does not use the new threshold `C k`. -/
def collisionConstant (C : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Ioo (0 : Fin (k + 1)) (Fin.last k), C i.val * C (k - i.val)

/-- The multiplicity of any fixed internal vertex in an admissible endpoint
family is at most the audited sum of products. -/
theorem admissible_vertex_bound (C : ℕ → ℕ) (k : ℕ) (x y w : V)
    (s : Finset (FPath G k))
    (hs : ∀ p ∈ s, Admissible C k p ∧ p.val.start = x ∧ p.val.finish = y) :
    (s.filter (fun p => w ∈ p.interior)).card ≤ collisionConstant C k := by
  classical
  let I := Ioo (0 : Fin (k + 1)) (Fin.last k)
  calc
    _ ≤ (I.biUnion (fun i => s.filter (fun p => p.vertex i = w))).card := by
      apply card_le_card
      intro p hp
      obtain ⟨i, hi0, hik, hiw⟩ := (mem_interior_iff p w).mp (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨i, mem_Ioo.mpr ⟨hi0, hik⟩,
        mem_filter.mpr ⟨(mem_filter.mp hp).1, hiw⟩⟩
    _ ≤ ∑ i ∈ I, (s.filter (fun p => p.vertex i = w)).card := card_biUnion_le
    _ ≤ ∑ i ∈ I, C i.val * C (k - i.val) := by
      apply sum_le_sum
      intro i hi
      have hi0 : 0 < i.val := (mem_Ioo.mp hi).1
      have hik : i.val < k := (mem_Ioo.mp hi).2
      apply admissible_fixed_position_bound C k i.val hi0 hik x y w
      intro p hp
      have hp' := (mem_filter.mp hp).1
      exact ⟨(hs p hp').1, (hs p hp').2.1, (hs p hp').2.2, (mem_filter.mp hp).2⟩
    _ = collisionConstant C k := rfl

/-- A heavy endpoint pair supplies many internally disjoint admissible paths.
This is the audited noncircular bundle step, now for the recursively defined
notions above. -/
theorem Heavy.disjoint_bundle {C : ℕ → ℕ} {k : ℕ} {p : FPath G k}
    (hp : Heavy C k p) (hk : 2 ≤ k) (Q : ℕ)
    (hC : ((k - 1) * collisionConstant C k) * (Q - 1) ≤ C k) :
    ∃ t : Finset (FPath G k), t ⊆ admissiblePaths (G := G) C k p.val.start p.val.finish ∧
      (t : Set (FPath G k)).Pairwise (fun p q => Disjoint p.interior q.interior) ∧ Q ≤ t.card := by
  classical
  let s := admissiblePaths (G := G) C k p.val.start p.val.finish
  have hM (v : V) : (s.filter (fun p => v ∈ p.interior)).card ≤ collisionConstant C k := by
    apply admissible_vertex_bound C k p.val.start p.val.finish v s
    intro q hq
    exact (mem_admissiblePaths (G := G) _ _ _ _ _).mp hq
  obtain ⟨t, hts, hdisj, hcard⟩ := internally_disjoint_bundle s hk (collisionConstant C k) hM
  refine ⟨t, hts, hdisj, ?_⟩
  by_contra hn
  have ht : t.card ≤ Q - 1 := by omega
  have hb : s.card ≤ C k := hcard.trans ((Nat.mul_le_mul_left _ ht).trans hC)
  exact (not_lt_of_ge hb) hp.count_lt

end Erdos571.Upper.FPath
