import Submission.CubeDefs
import Submission.QuadMixedBits

/-! Coordinates and counting interface for the pure transversal cube check.
Cell numbers are base-four words, most significant coordinate first. For bit
sets we reuse the spaced masks of `Mixed`, so population count is a remainder. -/
namespace Erdos1020.Blocks.Cube.Pure
open Finset Mixed

def cell (x : ℕ) : Cell := fun j => ⟨(x / 4^(3-j.val)) % 4, Nat.mod_lt _ (by decide)⟩
def tail (a : ℕ) : Tail := fun j => ⟨(a / 4^(2-j.val)) % 4, Nat.mod_lt _ (by decide)⟩
def cn (x : Cell) := 64*(x 0).val + 16*(x 1).val + 4*(x 2).val + (x 3).val
def tn (a : Tail) := 16*(a 0).val + 4*(a 1).val + (a 2).val
lemma cn_lt (x : Cell) : cn x < 256 := by unfold cn; omega
lemma tn_lt (a : Tail) : tn a < 64 := by unfold tn; omega
@[simp] lemma cell_cn (x : Cell) : cell (cn x) = x := by
  funext j; apply Fin.ext; fin_cases j <;> simp [cell,cn] <;> omega
@[simp] lemma tail_tn (a : Tail) : tail (tn a) = a := by
  funext j; apply Fin.ext; fin_cases j <;> simp [tail,tn] <;> omega
private theorem cn_inv : ∀ x : Fin 256, cn (cell x) = x := by decide +kernel
lemma cn_cell {x : ℕ} (h : x < 256) : cn (cell x) = x := cn_inv ⟨x,h⟩

def axis (t : ℕ) : Fin 4 := ⟨t/64%4,Nat.mod_lt _ (by decide)⟩
def top (n : ℕ) := mask n (fun _ => true)
def pop (n x : ℕ) := (x &&& top n) % 65535
lemma pop_eq (n x : ℕ) (hn : n < 65535) : pop n x = (idx n x).card := by
  rw [pop, ← idx_card hn (show sub (x &&& top n) (mask n (fun _ => true)) by
    apply sub_iff.mpr; intro k; simp only [Nat.testBit_and,Bool.and_eq_true]; exact And.right)]
  congr 1; ext k; simp [top]; tauto

/-- Only these cone-table facts are used by the search. -/
structure Tables where
  up : ℕ → ℕ
  dn : ℕ → ℕ
  /-- Tail indices outside the (single-type) up-cone of a deleted tail. -/
  keep : ℕ → ℕ
  /-- Tails whose top fiber point does not lie above this gap. -/
  free : ℕ → ℕ

structure TablesOK (d : Tables) : Prop where
  up : ∀ x < 256, ∀ y < 256, has (d.up x) y → cell x ≤ cell y
  dn : ∀ x < 256, ∀ y < 256, has (d.dn x) y → cell y ≤ cell x
  keep : ∀ t < 256, ∀ s < 256, ¬ has (d.keep t) s → axis t = axis s ∧ tail t ≤ tail s
  free : ∀ x < 256, ∀ t < 256, ¬ has (d.free x) t → cell x ≤ (axis t).insertNth (3 : Fin 4) (tail t)

variable {G : Finset Cell} {M : Fin 4 → Finset Tail}

def Lower (G : Finset Cell) (g : ℕ) := ∀ x < 256, has g x → cell x ∈ G
def Outside (G : Finset Cell) (h : ℕ) := ∀ x < 256, has h x → cell x ∉ G
def Upper (M : Fin 4 → Finset Tail) (u : ℕ) := ∀ t < 256, tail t ∈ M (axis t) → has u t

theorem lower_add {d : Tables} (ok : TablesOK d) (v : Valid G M) {g x : ℕ}
    (lo : Lower G g) (hx : x < 256) (hg : cell x ∈ G) : Lower G (g ||| d.up x) := by
  intro y hy h; rcases has_or.mp h with h | h
  · exact lo y hy h
  · exact v.up _ hg _ (ok.up x hx y hy h)
theorem outside_add {d : Tables} (ok : TablesOK d) (v : Valid G M) {h x : ℕ}
    (ho : Outside G h) (hx : x < 256) (hg : cell x ∉ G) : Outside G (h ||| d.dn x) := by
  intro y hy hh; rcases has_or.mp hh with hh | hh
  · exact ho y hy hh
  · exact fun hm => hg (v.up _ hm _ (ok.dn _ hx _ hy hh))
theorem upper_cut {d : Tables} (ok : TablesOK d) (v : Valid G M) {u t : ℕ} (hu : Upper M u)
    (ht : t < 256) (no : tail t ∉ M (axis t)) : Upper M (u &&& d.keep t) := by
  intro s hs hm; apply has_and.mpr; refine ⟨hu s hs hm,?_⟩
  by_contra hn; obtain ⟨e,h⟩ := ok.keep t ht s hs hn
  exact no (v.down _ _ (e ▸ hm) _ h)
theorem upper_gap {d : Tables} (ok : TablesOK d) (v : Valid G M) {u x : ℕ} (hu : Upper M u)
    (hx : x < 256) (hg : cell x ∈ G) : Upper M (u &&& d.free x) := by
  intro s hs hm; apply has_and.mpr; refine ⟨hu s hs hm,?_⟩
  by_contra hn; exact v.fiber _ _ hm 3 (v.up _ hg _ (ok.free _ hx _ hs hn))

theorem lower_count {g : ℕ} (lo : Lower G g) : pop 256 g ≤ G.card := by
  rw [pop_eq _ _ (by decide)]; apply card_le_card_of_injOn cell
  · intro x hx; exact lo x (mem_idx.mp hx).1 (mem_idx.mp hx).2
  · intro x hx y hy e; simpa [cn_cell (mem_idx.mp hx).1,cn_cell (mem_idx.mp hy).1] using congrArg cn e

def Shaped (S : Finset Tail) (m : ℕ) := ∀ a ∈ S, has m (tn a)
def slice (u i : ℕ) := u >>> (1024*i)
lemma has_slice (u i a : ℕ) : has (slice u i) a = has u (64*i+a) := by
  simp only [slice,has,Nat.testBit_shiftRight]; congr 1; omega

theorem upper_count {u m : ℕ} (hu : Upper M u) (i : Fin 4) (sh : Shaped (M i) m) :
    (M i).card ≤ pop 64 (slice u i &&& m) := by
  rw [pop_eq _ _ (by decide)]; apply card_le_card_of_injOn tn
  · intro a ha; have lt := tn_lt a
    have ax : axis (64*i.val + tn a) = i := by apply Fin.ext; simp [axis]; omega
    have ta : tail (64*i.val + tn a) = a := by
      calc
        _ = tail (tn a) := by
          funext j; apply Fin.ext; fin_cases j <;> simp [tail] <;> omega
        _ = a := tail_tn a
    exact mem_idx.mpr ⟨lt,has_and.mpr ⟨(has_slice ..).symm ▸ hu _ (by omega) (by rwa [ax,ta]),sh a ha⟩⟩
  · intro a _ b _ e; simpa using congrArg tail e

end Erdos1020.Blocks.Cube.Pure
