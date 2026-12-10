import Submission.Base

/-! Consecutive pairs in an ordered finite neighbor set, and the cyclic shift of pairs. -/
namespace EG184.BipProof
noncomputable section
open Finset

private def listing (s : Finset ℕ) : Fin s.card ≃o s := s.orderIsoOfFin rfl

def idx (s : Finset ℕ) (x : ℕ) : ℕ := if hx : x ∈ s then ((listing s).symm ⟨x,hx⟩).val else 0

def atIdx (s : Finset ℕ) (i : ℕ) : ℕ := if hi : i < s.card then (listing s ⟨i,hi⟩).val else 0

lemma idx_lt {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : idx s x < s.card := by
  rw [idx, dif_pos hx]; exact (Fin.isLt _)

lemma atIdx_mem {s : Finset ℕ} {i : ℕ} (hi : i < s.card) : atIdx s i ∈ s := by
  rw [atIdx, dif_pos hi]; exact Subtype.prop _

lemma at_idx {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : atIdx s (idx s x) = x := by
  rw [atIdx, dif_pos (idx_lt hx)]; simp only [idx, dif_pos hx, Fin.eta, OrderIso.apply_symm_apply]

lemma idx_at {s : Finset ℕ} {i : ℕ} (hi : i < s.card) : idx s (atIdx s i) = i := by
  rw [idx, dif_pos (atIdx_mem hi)]; simp only [atIdx, dif_pos hi, Subtype.eta, OrderIso.symm_apply_apply]

lemma idx_inj {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (h : idx s x = idx s y) :
    x = y := (at_idx hx).symm.trans ((congrArg (atIdx s) h).trans (at_idx hy))

lemma idx_strict {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (h : x < y) :
    idx s x < idx s y := by
  simp only [idx, dif_pos hx, dif_pos hy]
  exact (listing s).symm.strictMono (show (⟨x,hx⟩ : s) < ⟨y,hy⟩ from h)

def flipIdx (i : ℕ) := 2 * (i / 2) + (1 - i % 2)

lemma flipIdx_lt {n i : ℕ} (he : n % 2 = 0) (hi : i < n) : flipIdx i < n := by
  simp only [flipIdx]; omega

lemma flipIdx_flip (i : ℕ) : flipIdx (flipIdx i) = i := by simp only [flipIdx]; omega
lemma flipIdx_ne (i : ℕ) : flipIdx i ≠ i := by simp only [flipIdx]; omega
lemma flipIdx_div (i : ℕ) : flipIdx i / 2 = i / 2 := by simp only [flipIdx]; omega

def mate (s : Finset ℕ) (x : ℕ) := atIdx s (flipIdx (idx s x))
def block (s : Finset ℕ) (x : ℕ) := idx s x / 2

lemma mate_mem {s : Finset ℕ} (he : s.card % 2 = 0) {x : ℕ} (hx : x ∈ s) : mate s x ∈ s :=
  atIdx_mem (flipIdx_lt he (idx_lt hx))
lemma idx_mate {s : Finset ℕ} (he : s.card % 2 = 0) {x : ℕ} (hx : x ∈ s) :
    idx s (mate s x) = flipIdx (idx s x) := idx_at (flipIdx_lt he (idx_lt hx))
lemma mate_inv {s : Finset ℕ} (he : s.card % 2 = 0) {x : ℕ} (hx : x ∈ s) :
    mate s (mate s x) = x := by rw [mate,idx_mate he hx,flipIdx_flip,at_idx hx]
lemma mate_ne {s : Finset ℕ} (he : s.card % 2 = 0) {x : ℕ} (hx : x ∈ s) : mate s x ≠ x := by
  intro h; have := idx_mate he hx; rw [h] at this; exact flipIdx_ne _ this.symm
lemma block_lt {s : Finset ℕ} (he : s.card % 2 = 0) {x : ℕ} (hx : x ∈ s) : block s x < s.card/2 := by
  have := idx_lt hx; unfold block; omega
lemma block_mate {s : Finset ℕ} (he : s.card % 2 = 0) {x : ℕ} (hx : x ∈ s) :
    block s (mate s x) = block s x := by rw [block,idx_mate he hx,flipIdx_div,block]
lemma block_cases {s : Finset ℕ} (he : s.card % 2 = 0) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    (h : block s y = block s x) : y = x ∨ y = mate s x := by
  unfold block at h
  by_cases h₁ : idx s y = idx s x
  · exact Or.inl (idx_inj hy hx h₁)
  · apply Or.inr (idx_inj hy (mate_mem he hx) ?_)
    rw [idx_mate he hx,flipIdx]; omega

/-- Cyclic next block. The piecewise form avoids modular arithmetic with varying moduli. -/
def nextBlock (n k : ℕ) := if k+1 < n then k+1 else 0

lemma nextBlock_lt {n k : ℕ} (hk : k < n) : nextBlock n k < n := by
  unfold nextBlock; split <;> omega
lemma nextBlock_inj {n j k : ℕ} (hj : j < n) (hk : k < n)
    (h : nextBlock n j = nextBlock n k) : j = k := by
  unfold nextBlock at h; split at h <;> split at h <;> omega

/-- Route an input from one block to the output in the following block. -/
lemma route {s : Finset ℕ} (he : s.card % 2 = 0) (c : ℕ → Prop)
    (hc : ∀ x ∈ s, c (mate s x) ↔ ¬c x) {x : ℕ} (hx : x ∈ s) :
    ∃ y ∈ s, c y ∧ block s y = nextBlock (s.card/2) (block s x) := by
  classical
  let k := nextBlock (s.card/2) (block s x)
  have hk : k < s.card/2 := nextBlock_lt (block_lt he hx)
  have hi : 2*k < s.card := by omega
  let z := atIdx s (2*k)
  have hz : z ∈ s := atIdx_mem hi
  have hz' : block s z = k := by dsimp only [block,z]; rw [idx_at hi]; omega
  by_cases h : c z
  · exact ⟨z,hz,h,hz'⟩
  · exact ⟨_,mate_mem he hz,(hc _ hz).mpr h,(block_mate he hz).trans hz'⟩

lemma inputs_unique {s : Finset ℕ} (he : s.card % 2 = 0) {c : ℕ → Prop}
    (hc : ∀ x ∈ s, c (mate s x) ↔ ¬c x) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    (hnx : ¬c x) (hny : ¬c y) (h : block s y = block s x) : y = x := by
  rcases block_cases he hx hy h with h|h
  · exact h
  · exact (hny (h ▸ (hc x hx).mpr hnx)).elim

lemma last_of_drop {s : Finset ℕ} (he : s.card % 2 = 0) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    (h : block s y = nextBlock (s.card/2) (block s x)) (hd : y < x) :
    block s x + 1 = s.card/2 := by
  have h₁ := block_lt he hx
  have h₂ := idx_strict hy hx hd
  have h₃ : block s y ≤ block s x := by unfold block; omega
  unfold nextBlock at h
  split at h <;> omega

end
end EG184.BipProof
