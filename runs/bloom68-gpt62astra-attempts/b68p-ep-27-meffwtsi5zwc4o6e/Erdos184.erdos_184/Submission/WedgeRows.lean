import Submission.WedgeBasic

/-! Greedy coloring with a capacity constraint. A full color is forbidden just
like a color meeting the next wedge: this performs the chunking during coloring. -/
namespace EG.Wedge

private def touch (T : Finset Fork) (v : ℕ) := T.filter fun a ↦ v ∈ a.sites

def row (T : Finset Fork) (f : Fork → ℕ) (i : ℕ) := T.filter fun a ↦ f a = i

private lemma touch_degree {B : ES} {X g : VS} {T : Finset Fork}
    (good : ∀ a ∈ T, a.Good B X g) (apart : (T : Set Fork).PairwiseDisjoint Fork.body) (v : ℕ) :
    (touch T v).card ≤ deg B v := by
  let charge (a : Fork) := if v = a.y then s(a.y,a.w) else s(a.x,a.w)
  have mem (a : Fork) : charge a ∈ a.body := by
    dsimp only [charge]; split <;> first | exact a.left_mem | exact a.right_mem
  apply Finset.card_le_card_of_injOn charge
  · intro a ha; obtain ⟨ha,hv⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr; refine ⟨(good _ ha).sub (mem _), ?_⟩
    simp only [Fork.sites, Finset.mem_insert, Finset.mem_singleton] at hv
    dsimp only [charge]; split <;> simp only [Sym2.mem_iff] <;> tauto
  · intro a ha b hb eq; apply apart.elim (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
    exact Finset.not_disjoint_iff.mpr ⟨_, mem a, eq ▸ mem b⟩

private lemma card_bodies {B : ES} {X g : VS} {T : Finset Fork}
    (good : ∀ a ∈ T, a.Good B X g) (apart : (T : Set Fork).PairwiseDisjoint Fork.body) :
    (bodies T).card = T.card * 2 := by
  rw [bodies, Finset.card_biUnion apart]
  apply Finset.sum_const_nat; intro a ha
  have ne : s(a.x,a.w) ∉ ({s(a.y,a.w)} : ES) := by
    simpa only [Finset.mem_singleton, Sym2.congr_left] using (good a ha).ne
  rw [Fork.body, Finset.card_insert_of_notMem ne, Finset.card_singleton]

private lemma touch_center {B : ES} {X g : VS} {T : Finset Fork} (hg : g ⊆ X)
    (good : ∀ a ∈ T, a.Good B X g) (apart : (T : Set Fork).PairwiseDisjoint Fork.body)
    {v : ℕ} (hv : v ∉ X) : (touch T v).card * 2 ≤ g.card := by
  have center {a : Fork} (ha : a ∈ touch T v) : v = a.w := by
    obtain ⟨ha, h⟩ := Finset.mem_filter.mp ha
    simp only [Fork.sites, Finset.mem_insert, Finset.mem_singleton] at h
    have := hg (good _ ha).left; have := hg (good _ ha).right
    rcases h with eq | eq | eq <;> subst v <;> tauto
  have inc : bodies (touch T v) ⊆ g.image (fun x ↦ s(x,v)) := by
    intro e he; obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    have ga := good a (Finset.mem_filter.mp ha).1
    rw [center ha]; simp only [Fork.body, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_image_of_mem _ ga.left
    · exact Finset.mem_image_of_mem _ ga.right
  have hc := card_bodies (T := touch T v) (fun a ha ↦ good a (Finset.mem_filter.mp ha).1)
    (fun _ ha _ hb ↦ apart (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)
  exact hc.ge.trans ((Finset.card_le_card inc).trans Finset.card_image_le)

private lemma count {B : ES} {X g : VS} {T : Finset Fork} {D : ℕ}
    (good : ∀ a ∈ T, a.Good B X g) (apart : (T : Set Fork).PairwiseDisjoint Fork.body)
    (cap : ∀ v ∈ g, deg B v ≤ D) : T.card * 2 ≤ g.card * D := by
  have inc : bodies T ⊆ Thin.atV B g := by
    intro e he; obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    have ga := good a ha; apply Finset.mem_filter.mpr; refine ⟨ga.sub he,?_⟩
    simp only [Fork.body, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨a.x,ga.left,Sym2.mem_mk_left ..⟩
    · exact ⟨a.y,ga.right,Sym2.mem_mk_left ..⟩
  rw [← card_bodies good apart]
  exact (Finset.card_le_card inc).trans ((Thin.card_atV_le ..).trans (by simpa using Finset.sum_le_sum cap))

/-- Every wedge gets one of `|g| + 2D + 1` colors. Each color is already a chunk:
its wedges are vertex-disjoint and there are at most `D+1` of them. Center conflicts
and full colors cost at most half of `|g|` each, counting both edges of every wedge. -/
lemma colorRows {B : ES} {X g : VS} {D : ℕ} (hg : g ⊆ X)
    (cap : ∀ v ∈ g, deg B v ≤ D) (T : Finset Fork) (good : ∀ a ∈ T, a.Good B X g)
    (apart : (T : Set Fork).PairwiseDisjoint Fork.body) :
    ∃ f : Fork → ℕ, (∀ a ∈ T, f a < g.card+2*D+1) ∧ ∀ i, (row T f i).card ≤ D+1 ∧
      ((row T f i : Finset Fork) : Set Fork).PairwiseDisjoint Fork.sites := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp [row]⟩
  | @insert a T ha ih =>
    have ga := good a (Finset.mem_insert_self ..)
    have gt (b) (hb : b ∈ T) := good b (Finset.mem_insert_of_mem hb)
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at apart
    obtain ⟨f, hf, rows⟩ := ih gt apart.1
    let palette := Finset.range (g.card+2*D+1)
    let full := palette.filter fun i ↦ D+1 ≤ (row T f i).card
    let hit (v : ℕ) := (touch T v).image f
    have hfull : full.card * 2 ≤ g.card := by
      have hh : full.card * (D+1) ≤ ∑ i ∈ full, (row T f i).card := by
        simpa using Finset.sum_le_sum (s := full) (f := fun _ ↦ D+1)
          (g := fun i ↦ (row T f i).card) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      have hs := Finset.sum_card_fiberwise_eq_card_filter T full f
      change (∑ i ∈ full, (row T f i).card) = _ at hs
      have le := (hh.trans_eq hs).trans (Finset.card_filter_le ..)
      apply Nat.le_of_mul_le_mul_right (c := D+1) _ (Nat.succ_pos D)
      calc full.card * 2 * (D+1) = full.card * (D+1) * 2 := by ac_rfl
           _ ≤ T.card * 2 := Nat.mul_le_mul_right 2 le
           _ ≤ g.card * D := count gt apart.1 cap
           _ ≤ g.card * (D+1) := Nat.mul_le_mul_left _ (Nat.le_succ D)
    let bad := hit a.x ∪ hit a.w ∪ hit a.y ∪ full
    have small : bad.card < palette.card := by
      have hx := Finset.card_image_le (s := touch T a.x) (f := f) |>.trans ((touch_degree gt apart.1 _).trans (cap _ ga.left))
      have hy := Finset.card_image_le (s := touch T a.y) (f := f) |>.trans ((touch_degree gt apart.1 _).trans (cap _ ga.right))
      have hw : (hit a.w).card * 2 ≤ g.card :=
        (Nat.mul_le_mul_right 2 Finset.card_image_le).trans (touch_center hg gt apart.1 ga.outside)
      change (hit a.x).card ≤ D at hx; change (hit a.y).card ≤ D at hy
      have := Finset.card_union_le (hit a.x) (hit a.w)
      have := Finset.card_union_le (hit a.x ∪ hit a.w) (hit a.y)
      have := Finset.card_union_le (hit a.x ∪ hit a.w ∪ hit a.y) full
      dsimp only [bad, palette]; rw [Finset.card_range]; omega
    obtain ⟨j,hj,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    simp only [bad, Finset.mem_union, not_or] at fresh
    have room : (row T f j).card < D+1 := by
      by_contra! h; exact fresh.2 (Finset.mem_filter.mpr ⟨hj,h⟩)
    have free (b) (hb : b ∈ row T f j) : Disjoint a.sites b.sites := by
      obtain ⟨hb,eq⟩ := Finset.mem_filter.mp hb
      apply Finset.disjoint_left.mpr; intro v hv hv'
      have clash : j ∈ hit v := Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb,hv'⟩, eq⟩
      simp only [Fork.sites, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact fresh.1.1.1 clash
      · exact fresh.1.1.2 clash
      · exact fresh.1.2 clash
    let f' : Fork → ℕ := fun b ↦ if b = a then j else f b
    have old (i : ℕ) : row T f' i = row T f i := by
      apply Finset.filter_congr; intro b hb; simp [f', show b ≠ a from fun eq ↦ ha (eq ▸ hb)]
    refine ⟨f', ?_, ?_⟩
    · intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb
      · simpa [f'] using Finset.mem_range.mp hj
      · simpa [f', show b ≠ a from fun eq ↦ ha (eq ▸ hb)] using hf b hb
    · intro i
      have eqn : row (insert a T) f' i = if j = i then insert a (row T f i) else row T f i := by
        unfold row at old ⊢; rw [Finset.filter_insert, old, show f' a = j by simp [f']]
      rw [eqn]; split
      · rename_i eq; subst i; rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨(Finset.card_insert_le ..).trans room, (rows j).2, fun b hb _ ↦ free b hb⟩
      · exact rows i

end EG.Wedge
