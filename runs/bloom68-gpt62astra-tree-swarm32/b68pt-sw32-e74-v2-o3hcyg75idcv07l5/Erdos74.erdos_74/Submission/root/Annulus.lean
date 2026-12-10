import Submission.Core

/-! Finite graph neighborhoods admit a cut which keeps a specified set away from its boundary. -/

open SimpleGraph
namespace E74
variable {V : Type*} [Fintype V]

theorem mem_grow_iff {G : SimpleGraph V} {S : Finset V} {x : V} :
    x ∈ grow G S ↔ x ∈ S ∨ ∃ y ∈ S, G.Adj y x := by
  classical simp [grow]

theorem mem_ball_succ_iff {G : SimpleGraph V} {S : Finset V} {r : ℕ} {x : V} :
    x ∈ ball G S (r+1) ↔ x ∈ ball G S r ∨ ∃ y ∈ ball G S r, G.Adj y x :=
  mem_grow_iff

theorem mem_ball_succ_of_adj {G : SimpleGraph V} {S : Finset V} {r : ℕ} {x y : V}
    (hx : x ∈ ball G S r) (hxy : G.Adj x y) : y ∈ ball G S (r+1) :=
  mem_ball_succ_iff.mpr (Or.inr ⟨x, hx, hxy⟩)

theorem ball_mono_radius (G : SimpleGraph V) (S : Finset V) : Monotone (ball G S) :=
  monotone_nat_of_le_succ fun _ _ hx => mem_ball_succ_iff.mpr (Or.inl hx)

theorem ball_mono_center (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) (r : ℕ) :
    ball G S r ⊆ ball G T r := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro x hx
    rw [mem_ball_succ_iff] at hx ⊢
    rcases hx with hx | ⟨y, hy, hyx⟩
    · exact Or.inl (ih hx)
    · exact Or.inr ⟨y, ih hy, hyx⟩

theorem ball_ball_eq (G : SimpleGraph V) (S : Finset V) (a b : ℕ) :
    ball G (ball G S a) b = ball G S (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (grow G) ih

def rad : ℕ → ℕ
  | 0 => 0
  | k+1 => (2*k + 1)*(rad k + 1)

private theorem exists_gap {X : Type*} (U : ℕ → Set X) (hm : Monotone U) (s : Finset X)
    (k L : ℕ) (h : s.card ≤ 2*k) :
    ∃ i ≤ 2*k, ∀ x ∈ s, x ∈ U ((i+1)*L) → x ∈ U (i*L) := by
  classical
  by_contra! hn
  let a (i : ℕ) := s.filter (· ∈ U (i*L))
  have hlt (i : ℕ) (hi : i ≤ 2*k) : (a i).card < (a (i+1)).card := by
    obtain ⟨x, hx, hx', hx''⟩ := hn i hi
    apply Finset.card_lt_card
    have hsub : a i ⊆ a (i+1) := by
      intro y hy
      obtain ⟨hys, hyU⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hys, hm (Nat.mul_le_mul_right L (Nat.le_succ i)) hyU⟩
    exact (Finset.ssubset_iff_of_subset hsub).2 ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩,
      fun hxhat ↦ hx'' (Finset.mem_filter.mp hxhat).2⟩
  have hb : ∀ i ≤ 2*k+1, i ≤ (a i).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hlt i (by omega)))
  have hb' := hb (2*k+1) le_rfl
  have hup := Finset.card_le_card (Finset.filter_subset (· ∈ U ((2*k+1)*L)) s)
  dsimp [a] at hb'
  omega

/-- Each of the first `2*k+1` disjoint shells of width `rad k+1` is a candidate.
Since `T` has at most `2*k` vertices, some such shell contains none of `T`. -/
theorem annulus [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) (k : ℕ)
    (ht : T.card ≤ 2*k) : ∃ U : Finset V, S ⊆ U ∧ U ⊆ ball G S (rad (k+1)) ∧
    ball G (T ∩ U) (rad k + 1) ⊆ U := by
  classical
  let L := rad k + 1
  have hm : Monotone (fun r => (↑(ball G S r) : Set V)) :=
    fun _ _ hr => ball_mono_radius G S hr
  obtain ⟨i, hi, hgap⟩ := exists_gap _ hm T k L ht
  let U := ball G S ((i+1)*L)
  refine ⟨U, ball_mono_radius G S (Nat.zero_le _),
    ball_mono_radius G S (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi 1)), ?_⟩
  have hT : T ∩ U ⊆ ball G S (i * L) := by
    intro x hx
    obtain ⟨hxT, hxU⟩ := Finset.mem_inter.mp hx
    exact hgap x hxT hxU
  calc
    ball G (T ∩ U) (rad k+1) ⊆ ball G (ball G S (i*L)) L := ball_mono_center G hT L
    _ = ball G S (i*L+L) := ball_ball_eq _ _ _ _
    _ = U := by simp [U, Nat.add_mul]

end E74
