import Submission.TripleCertModel

/-! Soundness of the branch-and-bound certificate. Internal nodes give one
forbidden matching, with a subcertificate for omitting each of its edges. -/
namespace Erdos1020.Triples.Cert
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

lemma omits {d : Book} (g : Good d) {L C : Family d.m} {s : ℕ} (hl : Layers L C s)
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
      intro a b ha _ hd eq; subst b; have hcard := hl.triples _ (hC _ ha)
      simp [disjoint_self.mp hd] at hcard)
    apply hl.block _ hpL bs.toFinset (fun _ hb => hC _ (List.mem_toFinset.mp hb)) _ _ _
    · simpa [List.toFinset_card_of_nodup hn,bs] using hlen
    · intro a ha b hb hab; exact pw.set_pairwise (by simpa using ha) (by simpa using hb) hab
    · intro b hb; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb : b ∈ bs)
      exact (cells_disjoint g hp).2 (hq _ hj)

/-- An entry in the proof DAG lists (edge to omit, child node) pairs.
Only a leaf (node 0) is allowed to finish without producing a matching. -/
abbrev Program := ℕ → List (ℕ × ℕ)

def run (d : Book) (s : ℕ) (pg : Program) (test : ℕ → Bool) (R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, I, t =>
    if t = 0 then !sub R I || test I
    else let cs := pg t
         legal d s (cs.map Prod.fst) && cs.all fun (e,u) => run d s pg test R k (I &&& (d.row e).keep) u

lemma run_sound {d : Book} (g : Good d) {L C : Family d.m} {s : ℕ} (hl : Layers L C s)
    {R : ℕ} (lo : Lower d L C R) {pg : Program} {test : ℕ → Bool} {goal : Prop}
    (leaf : ∀ J, Upper d L C J → test J → goal) {fuel I t : ℕ} (up : Upper d L C I)
    (h : run d s pg test R fuel I t) : goal := by
  induction fuel generalizing I t with
  | zero => contradiction
  | succ k ih =>
    rw [run] at h
    split at h
    · exact leaf _ up (by simpa [interval_sub lo up] using h)
    · obtain ⟨hleg,hall⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨i,hi,hin,hnot⟩ := omits g hl hleg
      obtain ⟨⟨e,u⟩,hu,rfl⟩ := List.mem_map.mp hi
      exact ih (cut_upper g hl up hin hnot) (List.all_eq_true.mp hall _ hu)

/-- Families represented by masks, used only in the soundness proof. -/
def family (d : Book) (X : ℕ) : Family d.m := (idx d.n X).image (cell d)
lemma mem_family {d : Book} {X : ℕ} {e : Finset (Fin d.m)} :
    e ∈ family d X ↔ ∃ i < d.n, has X i ∧ cell d i = e := by simp [family,and_assoc]

lemma card_family {d : Book} (g : Good d) {X : ℕ} (hx : sub X d.top) :
    (family d X).card = X % 255 := by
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
lemma link_le {d : Book} (g : Good d) {L C : Family d.m} {s I X : ℕ} (hl : Layers L C s)
    (up : Upper d L C I) {F : Family d.m} (hs : F ⊆ L)
    (hx : ∀ i < d.n, cell d i ∈ F → has X i) : F.card ≤ ((d.link &&& X) &&& I) % 255 := by
  rw [← card_family g (sub_and_left (sub_and_left (link_sub g)))]
  apply card_le_card; intro e he; have hc := hl.pairs _ (hs he)
  obtain ⟨i,hi,rfl⟩ := cell_surj g (Or.inl hc)
  have hh : linkAt d i := by rw [cell_size g hi] at hc; split at hc <;> simp_all
  apply mem_family.mpr; refine ⟨i,hi,?_,rfl⟩
  exact has_and.mpr ⟨has_and.mpr ⟨by rw [g.link]; exact has_mask.mpr ⟨hi,hh⟩, hx _ hi he⟩,
    up _ hi (by simpa [Present,hh] using hs he)⟩

lemma gap_ge {d : Book} (g : Good d) {L C : Family d.m} {I X : ℕ} (up : Upper d L C I)
    {F : Family d.m} (hx : ∀ i < d.n, has X i → cell d i ∈ gaps C → cell d i ∈ F) :
    ((d.core &&& X) &&& (d.top ^^^ I)) % 255 ≤ F.card := by
  rw [← card_family g (sub_and_left (sub_and_left (core_sub g)))]
  apply card_le_card; intro e he; obtain ⟨i,hi,hbit,rfl⟩ := mem_family.mp he
  obtain ⟨⟨hcore,hx'⟩,ho⟩ := (has_and.mp hbit).imp_left has_and.mp
  rw [g.core,has_mask] at hcore; have hh : ¬linkAt d i := by simpa using hcore.2
  have ht : has d.top i := by rw [g.top]; exact has_mask.mpr ⟨hi,rfl⟩
  have hnot : ¬has I i := by simpa [has,ht,show d.top.testBit (8*i) = true from ht] using ho
  apply hx _ hi hx'; apply mem_sdiff.mpr
  exact ⟨Trace.mem_layer.mpr (by simp [cell_size g hi,hh]), fun h => hnot (up _ hi (by simpa [Present,hh] using h))⟩

def score8 (d : Book) (I : ℕ) : Bool := 20*((d.link &&& d.top &&& I)%255) ≤
  13*((d.core &&& d.top &&& (d.top ^^^ I))%255)

lemma score8_sound {d : Book} (g : Good d) {L C : Family d.m} {s I : ℕ} (hl : Layers L C s)
    (up : Upper d L C I) (h : score8 d I) : 20*L.card ≤ 13*(gaps C).card := by
  have h1 := link_le g hl up (F := L) (Subset.rfl) (X := d.top) (by
    intro i hi _; rw [g.top]; exact has_mask.mpr ⟨hi,rfl⟩)
  have h2 := gap_ge g up (F := gaps C) (X := d.top) (fun _ _ _ h => h)
  simp only [score8,decide_eq_true_eq] at h; omega

end Erdos1020.Triples.Cert
