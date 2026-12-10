import Submission.QuadMixedModel

/-! Soundness of the branch-and-bound certificate. Internal nodes give one
forbidden matching, with a subcertificate for omitting each of its edges. -/
namespace Erdos1020.Blocks.Mixed
open Finset Shift

lemma cells_disjoint {d : Book} (g : Good d) {i j : ℕ} (hi : i < d.n) :
    Disjoint (cell d i) (cell d j) ↔ (d.row i).pts &&& (d.row j).pts = 0 := by
  rw [disjoint_left]; constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases hk : k < d.m
    · have h' := @h ⟨k,hk⟩; simp only [mem_cell] at h'; cases he : (d.row i).pts.testBit k <;> simp_all
    · left; exact Nat.testBit_lt_two_pow ((g.bound _ hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro h x hx hy
    have hh := congrArg (fun n : ℕ => n.testBit x.val) h
    simp [mem_cell.mp hx,mem_cell.mp hy] at hh

lemma has_hit {d : Book} (g : Good d) {i j : ℕ} (hi : i < d.n) (hj : j < d.n) :
    has (d.row i).hit j ↔ ¬ Disjoint (cell d i) (cell d j) := by
  rw [g.hit _ hi _ hj, cells_disjoint g hi]

def legal (d : Book) (s : ℕ) : List ℕ → Bool
  | [] => false
  | p :: qs => p < d.n && linkAt d p && qs.length == s &&
    qs.all (fun i => i < d.n && !linkAt d i) &&
    decide ((p :: qs).Pairwise (fun i j => (d.row i).pts &&& (d.row j).pts = 0))

lemma omits {d : Book} (g : Good d) {L C : Family d.m} {s : ℕ} (hl : Layers 4 s L C)
    {xs : List ℕ} (h : legal d s xs) : ∃ i ∈ xs, i < d.n ∧ ¬ Present d L C i := by
  cases xs with
  | nil => contradiction
  | cons p qs =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,Bool.not_eq_true',
      List.pairwise_cons] at h
    obtain ⟨⟨⟨⟨hp,hpl⟩,hlen⟩,hqs⟩,hq,hqq⟩ := h
    by_contra! hall
    have hpL : cell d p ∈ L := by simpa [Present,hpl] using hall p (by simp) hp
    let bs := qs.map (cell d)
    have hC : ∀ b ∈ bs, b ∈ C := by
      intro b hb; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      simpa [Present,(hqs i hi).2] using hall i (List.mem_cons_of_mem _ hi) (hqs i hi).1
    have pw : bs.Pairwise Disjoint := by
      apply List.pairwise_map.mpr
      exact hqq.imp_of_mem (fun hi _ h => (cells_disjoint g (hqs _ hi).1).2 h)
    have hn : bs.Nodup := pw.imp_of_mem (by
      intro a b ha _ hd eq; subst b; have hcard := hl.coreSize _ (hC _ ha)
      simp [disjoint_self.mp hd] at hcard)
    apply hl.block _ hpL bs.toFinset (fun _ hb => hC _ (List.mem_toFinset.mp hb)) _ _ _
    · simpa [List.toFinset_card_of_nodup hn,bs] using hlen
    · intro a ha b hb hab; exact pw.set_pairwise (by simpa using ha) (by simpa using hb) hab
    · intro b hb; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb : b ∈ bs)
      exact (cells_disjoint g hp).2 (hq _ hj)

/-- Assume `R` contains only required generators. In a forbidden matching at
least one row must be missing. Ignore the rows dominated by required generators
and take the union of the *kept* masks for the remaining alternatives. This
single mask implements a diagonal cut, also when several rows use one template. -/
def envelope (d : Book) (R : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => (if sub R (d.row i).keep then (d.row i).keep else 0) ||| envelope d R is

lemma keep_upper {d : Book} (g : Good d) {L C : Family d.m} {s i : ℕ} (hl : Layers 4 s L C)
    (hi : i < d.n) (h : ¬Present d L C i) : Upper d L C (d.row i).keep :=
  fun j hj hp => (g.keep i hi j hj).2 (fun le => h (lower_present g hi hj hl le hp))

lemma envelope_member {d : Book} {R i j : ℕ} {xs : List ℕ} (hi : i ∈ xs)
    (hs : sub R (d.row i).keep) (hj : has (d.row i).keep j) : has (envelope d R xs) j := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rw [envelope,has_or]; rcases List.mem_cons.mp hi with rfl | hi
    · left; simpa [hs] using hj
    · exact Or.inr (ih hi)

lemma envelope_upper {d : Book} (g : Good d) {L C : Family d.m} {s R : ℕ} (hl : Layers 4 s L C)
    (lo : Lower d L C R) {xs : List ℕ} (h : legal d s xs) : Upper d L C (envelope d R xs) := by
  obtain ⟨i,hi,hin,hnot⟩ := omits g hl h
  have up := keep_upper g hl hin hnot
  exact fun j hj hp => envelope_member hi (interval_sub lo up) (up j hj hp)

lemma lower_add {d : Book} {L C : Family d.m} {R i : ℕ} (lo : Lower d L C R)
    (hi : i < d.n) (hp : Present d L C i) : Lower d L C (R ||| mark i) := by
  intro j hj; simp only [Nat.testBit_or,Bool.or_eq_true,mark_bit,decide_eq_true_eq] at hj
  rcases hj with h | rfl
  · exact lo _ h
  · exact ⟨i,hi,rfl,hp⟩

/-- Families represented by masks, used only in the soundness proof. -/
def family (d : Book) (X : ℕ) : Family d.m := (idx d.n X).image (cell d)
lemma mem_family {d : Book} {X : ℕ} {e : Finset (Fin d.m)} :
    e ∈ family d X ↔ ∃ i < d.n, has X i ∧ cell d i = e := by simp [family,and_assoc]

lemma card_family {d : Book} (g : Good d) {X : ℕ} (hx : sub X d.top) :
    (family d X).card = X % 65535 := by
  rw [family,card_image_of_injOn (by intro i hi j hj he; exact cell_inj g (mem_idx.mp hi).1 (mem_idx.mp hj).1 he),
    idx_card g.small (g.top ▸ hx)]

lemma sub_and_left {x y z : ℕ} (h : sub x z) : sub (x &&& y) z := by
  apply sub_iff.mpr; intro i hi; apply sub_iff.mp h; simp_all
lemma sub_tab {n : ℕ} {f : ℕ → Bool} : sub (mask n f) (mask n (fun _ => true)) := by
  apply sub_iff.mpr; intro i hi; obtain ⟨j,hj,_,rfl⟩ := mask_bit.mp hi
  exact mask_bit.mpr ⟨j,hj,rfl,rfl⟩

lemma link_sub {d : Book} (g : Good d) : sub d.link d.top := by rw [g.link,g.top]; exact sub_tab
lemma core_sub {d : Book} (g : Good d) : sub d.core d.top := by rw [g.core,g.top]; exact sub_tab

/-- Restricting by `f` makes this lemma apply equally to all width classes. -/
lemma link_le {d : Book} (g : Good d) {L C : Family d.m} {s I X : ℕ} (hl : Layers 4 s L C)
    (up : Upper d L C I) {F : Family d.m} (hs : F ⊆ L)
    (hx : ∀ i < d.n, cell d i ∈ F → has X i) : F.card ≤ ((d.link &&& X) &&& I) % 65535 := by
  rw [← card_family g (sub_and_left (sub_and_left (link_sub g)))]
  apply card_le_card; intro e he; have hc := hl.linkSize _ (hs he)
  obtain ⟨i,hi,rfl⟩ := cell_surj g (Or.inl hc)
  change (cell d i).card = 3 at hc
  have hh : linkAt d i := by rw [cell_size g hi] at hc; split at hc <;> simp_all
  apply mem_family.mpr; refine ⟨i,hi,?_,rfl⟩
  exact has_and.mpr ⟨has_and.mpr ⟨by rw [g.link]; exact has_mask.mpr ⟨hi,hh⟩, hx _ hi he⟩,
    up _ hi (by simpa [Present,hh] using hs he)⟩

lemma gap_ge {d : Book} (g : Good d) {L C : Family d.m} {I X : ℕ} (up : Upper d L C I)
    {F : Family d.m} (hx : ∀ i < d.n, has X i → cell d i ∈ gaps 4 C → cell d i ∈ F) :
    ((d.core &&& X) &&& (d.top ^^^ I)) % 65535 ≤ F.card := by
  rw [← card_family g (sub_and_left (sub_and_left (core_sub g)))]
  apply card_le_card; intro e he; obtain ⟨i,hi,hbit,rfl⟩ := mem_family.mp he
  obtain ⟨⟨hcore,hx'⟩,ho⟩ := (has_and.mp hbit).imp_left has_and.mp
  rw [g.core,has_mask] at hcore; have hh : ¬linkAt d i := by simpa using hcore.2
  have ht : has d.top i := by rw [g.top]; exact has_mask.mpr ⟨hi,rfl⟩
  have hnot : ¬has I i := by simpa [has,ht,show d.top.testBit (16*i) = true from ht] using ho
  apply hx _ hi hx'; apply mem_sdiff.mpr
  exact ⟨Trace.mem_layer.mpr (by simp [cell_size g hi,hh]), fun h => hnot (up _ hi (by simpa [Present,hh] using h))⟩

end Erdos1020.Blocks.Mixed
