import Submission.PRPath

/-! Bound the neighborhood of the rotation orbit by charging pivots to
predecessors and successors on the original path. -/
namespace EG184.PR

variable {V S : Finset ℕ} {E : Edges} {p q : Word} {n k i v z : ℕ}

/-- The set of reachable ends. -/
noncomputable def ends (V : Finset ℕ) (E : Edges) (n : ℕ) (p : Word) : Finset ℕ := by
  classical exact V.filter fun v => ∃ q, Reach E n p q ∧ q n = v

theorem mem_ends : v ∈ ends V E n p ↔ v ∈ V ∧ ∃ q, Reach E n p q ∧ q n = v := by
  classical exact Finset.mem_filter

theorem Reach.end_mem (hr : Reach E n p q) (hp : Path V E n p) : q n ∈ ends V E n p :=
  mem_ends.mpr ⟨(hr.valid hp).inside _ le_rfl, q, hr, rfl⟩

theorem Reach.successor_mem (hr : Reach E n p q) (hp : Path V E n p)
    (hk : k < n) (ha : s(q k,q n) ∈ E) : q (k+1) ∈ ends V E n p := by
  simpa only [turn_end hk] using (hr.step hk ha).end_mem hp

/-- Indices occupied by `S` on the original path. -/
def marked (n : ℕ) (p : Word) (S : Finset ℕ) :=
  (Finset.range (n+1)).filter (fun i => p i ∈ S)

@[simp] theorem mem_marked : i ∈ marked n p S ↔ i ≤ n ∧ p i ∈ S := by simp [marked]

theorem marked_card (hp : Path V E n p) : (marked n p S).card ≤ S.card := by
  have inj : Set.InjOn p (marked n p S) := hp.injOn.mono (Finset.filter_subset _ _)
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact (mem_marked.mp hi).2

/-- Clamp at the endpoints, so a missing predecessor/successor only charges
an element already in `S`. -/
def preds (n : ℕ) (p : Word) (S : Finset ℕ) := (marked n p S).image fun i => p (i-1)
def succs (n : ℕ) (p : Word) (S : Finset ℕ) := (marked n p S).image fun i => p (min (i+1) n)
def cover (n : ℕ) (p : Word) (S : Finset ℕ) := S ∪ (preds n p S ∪ succs n p S)

theorem sub_cover : S ⊆ cover n p S := Finset.subset_union_left

theorem cover_card (hp : Path V E n p) : (cover n p S).card ≤ 3 * S.card := by
  have h := marked_card (S := S) hp
  have h₁ : (preds n p S).card ≤ (marked n p S).card := Finset.card_image_le
  have h₂ : (succs n p S).card ≤ (marked n p S).card := Finset.card_image_le
  have hu := Finset.card_union_le (preds n p S) (succs n p S)
  unfold cover
  have := Finset.card_union_le S (preds n p S ∪ succs n p S)
  omega

theorem cover_sub (hp : Path V E n p) (hs : S ⊆ V) : cover n p S ⊆ V := by
  apply Finset.union_subset hs
  apply Finset.union_subset
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := (mem_marked.mp hi).1
    exact hp.inside _ (by omega)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp.inside _ (min_le_right _ _)

theorem original_covered (he : Link n p s(z,v)) (hv : v ∈ S) : z ∈ cover n p S := by
  obtain ⟨i, hi, he⟩ := he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl ?_)))
    exact Finset.mem_image.mpr ⟨i+1, mem_marked.mpr ⟨hi, hv⟩, by simp⟩
  · refine Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr ?_)))
    exact Finset.mem_image.mpr ⟨i, mem_marked.mpr ⟨hi.le, hv⟩, by simp [min_eq_left (Nat.succ_le_of_lt hi)]⟩

/-- Inductive form of the broken-edge argument: any vertex linked by a path
edge to a reachable end is covered. For an inserted edge both ends are
covered: the pivot was linked to the successor that *becomes* a reachable end. -/
theorem Reach.guarded (hr : Reach E n p q) (hp : Path V E n p) :
    ∀ {z v}, Link n q s(z,v) → v ∈ ends V E n p → z ∈ cover n p (ends V E n p) := by
  induction hr with
  | base => exact fun he hv => original_covered he hv
  | @step q k hr hk ha ih =>
    intro z v hl hv
    obtain ⟨i, hi, he⟩ := hl
    rcases turn_link (q := q) hk hi with inserted | old
    · have pivot := ih (z := q k) (v := q (k+1)) ⟨k, hk, rfl⟩ (hr.successor_mem hp hk ha)
      have last := sub_cover (n := n) (p := p) (hr.end_mem hp)
      rcases Sym2.eq_iff.mp (inserted.symm.trans he) with hh | hh
      · exact hh.1 ▸ pivot
      · exact hh.2 ▸ last
    · exact ih (he ▸ old) hv

theorem nbr_covered (hE : On V E) (hp : Path V E n p) (hl : Longest V E n)
    (hv : v ∈ ends V E n p) : nbr V E v ⊆ cover n p (ends V E n p) := by
  obtain ⟨_, q, hr, rfl⟩ := mem_ends.mp hv
  intro z hz
  obtain ⟨k, hk, rfl⟩ := mem_verts.mp (trapped hl (hr.valid hp) hz)
  have ha := (mem_nbr.mp hz).2
  have hlt : k < n := lt_of_le_of_ne hk fun he => (hE ha).2.2 (congrArg q he.symm)
  exact hr.guarded hp ⟨k, hlt, rfl⟩ (hr.successor_mem hp hlt (edge_symm ha))

end EG184.PR
