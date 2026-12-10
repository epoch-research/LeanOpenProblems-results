import Submission.Overlap

/-! # Final budget of a direct dense contraction

Only the healthy part of a shell is contracted. We estimate the costs measured
on the full shell in units of the healthy cardinality, then use the single
contraction step of `EGOverlap`. No graph or extraction data is required.
-/

namespace EGDenseAllowance

/-- Per healthy vertex, including all cleanup costs. -/
def K (A : ℕ) : ℕ := 8 * A + 64

/-- Available before the recursive call (no cost inputs). -/
theorem shrink {n b c z D r : ℕ} (hcz : c + z = b) (hsize : 128 * D ≤ b)
    (hD : 0 < D) (hz : z ≤ D) (hr : r + c ≤ n + 1) : 2 ≤ c ∧ r < n := by
  constructor <;> omega

/-- Nonrecursive cost, allowing the paths and the batches to be bounded using
`b` rather than `c`. In particular the reserve's logarithm can be estimated
using `n`, even though cleanup uses `u.log2`. -/
theorem cost {n b c z x u D paths batches A : ℕ}
    (hcz : c + z = b) (hsize : 128 * D ≤ b) (hD : 0 < D) (hz : z ≤ D)
    (hx : x ≤ A * b) (hu : u ≤ c) (hulog : 2 * u * (n.log2 + 1) ≤ b) (hbn : b ≤ n)
    (hp : paths ≤ 4 * b) (hb : batches ≤ 2 * b + 2 * D + 1) :
    (paths + batches) + 2 * (c + x + z) + 2 * c + 2 * u * (u.log2 + 1) ≤ K A * c := by
  have hbc : b ≤ 2 * c := by omega
  have hxc : x ≤ 2 * (A * c) := calc
    x ≤ A * b := hx
    _ ≤ A * (2 * c) := Nat.mul_le_mul_left A hbc
    _ = 2 * (A * c) := by ring
  have hlog : u.log2 + 1 ≤ n.log2 + 1 := EGBudget.level_mono (by omega : u ≤ n)
  have hreserve := (Nat.mul_le_mul_left (2 * u) hlog).trans hulog
  rw [K, Nat.add_mul, Nat.mul_assoc 8 A c]
  omega

/-- The full allowance step with the relaxed path and batch bounds of `cost`. -/
theorem step_relaxed {n b c z x u D r paths batches A C : ℕ}
    (hcz : c + z = b) (hsize : 128 * D ≤ b) (hD : 0 < D) (hz : z ≤ D)
    (hx : x ≤ A * b) (hu : u ≤ c) (hulog : 2 * u * (n.log2 + 1) ≤ b) (hbn : b ≤ n)
    (hr : r + c ≤ n + 1) (hp : paths ≤ 4 * b) (hb : batches ≤ 2 * b + 2 * D + 1)
    (hC : 2 * K A ≤ C) :
    2 ≤ c ∧ r < n ∧ EGOverlap.allowance C r + (paths + batches) + 2 * (c + x + z) +
      2 * c + 2 * u * (u.log2 + 1) ≤ EGOverlap.allowance C n := by
  obtain ⟨hc, hlt⟩ := shrink hcz hsize hD hz hr
  have hpaid := cost hcz hsize hD hz hx hu hulog hbn hp hb
  have h := EGOverlap.contraction hc hr hC hpaid
  exact ⟨hc, hlt, by omega⟩

/-- The direct-contraction final budget, in the order of the cleanup costs. -/
theorem step {n b c z x u D r paths batches A C : ℕ}
    (hcz : c + z = b) (hsize : 128 * D ≤ b) (hD : 0 < D) (hz : z ≤ D)
    (hx : x ≤ A * b) (hu : u ≤ c) (hulog : 2 * u * (n.log2 + 1) ≤ b) (hbn : b ≤ n)
    (hr : r + c ≤ n + 1) (hp : paths ≤ 4 * c) (hb : batches ≤ c + 2 * D + c + 1)
    (hC : 2 * K A ≤ C) :
    2 ≤ c ∧ r < n ∧ EGOverlap.allowance C r + (paths + batches) + 2 * (c + x + z) +
      2 * c + 2 * u * (u.log2 + 1) ≤ EGOverlap.allowance C n := by
  exact step_relaxed hcz hsize hD hz hx hu hulog hbn hr (by omega) (by omega) hC

section Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Replacing `C` by one proxy preserves this exact vertex count. -/
theorem card_proxy_add (C : Finset V) :
    Fintype.card (Option {v : V // v ∉ C}) + C.card = Fintype.card V + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl (fun v : V ↦ v ∈ C), Fintype.card_coe]
  have := C.card_le_univ
  omega

/-- The two exact cardinality identities and strict descent, before routing or
invoking the recursive hypothesis. -/
theorem finset_sizes (B Z : Finset V) {D : ℕ} (hZB : Z ⊆ B)
    (hsize : 128 * D ≤ B.card) (hD : 0 < D) (hz : Z.card ≤ D) :
    let C := B \ Z
    let r := Fintype.card (Option {v : V // v ∉ C})
    C.card + Z.card = B.card ∧ r + C.card = Fintype.card V + 1 ∧
      2 ≤ C.card ∧ r < Fintype.card V := by
  intro C r
  have hcz : C.card + Z.card = B.card := Finset.card_sdiff_add_card_eq_card hZB
  have hr : r + C.card = Fintype.card V + 1 := card_proxy_add C
  exact ⟨hcz, hr, shrink hcz hsize hD hz hr.le⟩

/-- The relaxed numeric step on actual finite sets, with no proxy-size,
partition-size, or ambient-size assumptions left to supply. -/
theorem step_finset (B Z X U : Finset V) {D paths batches A coef : ℕ}
    (hZB : Z ⊆ B) (hsize : 128 * D ≤ B.card) (hD : 0 < D) (hz : Z.card ≤ D)
    (hx : X.card ≤ A * B.card) (hu : U ⊆ B \ Z)
    (hulog : 2 * U.card * ((Fintype.card V).log2 + 1) ≤ B.card)
    (hp : paths ≤ 4 * B.card) (hb : batches ≤ 2 * B.card + 2 * D + 1)
    (hC : 2 * K A ≤ coef) :
    let C := B \ Z
    let r := Fintype.card (Option {v : V // v ∉ C})
    2 ≤ C.card ∧ r < Fintype.card V ∧
      EGOverlap.allowance coef r + (paths + batches) + 2 * (C.card + X.card + Z.card) +
        2 * C.card + 2 * U.card * (U.card.log2 + 1) ≤ EGOverlap.allowance coef (Fintype.card V) := by
  intro C r
  exact step_relaxed (Finset.card_sdiff_add_card_eq_card hZB) hsize hD hz hx
    (Finset.card_le_card hu) hulog B.card_le_univ (card_proxy_add C).le hp hb hC

end Finset
end EGDenseAllowance
