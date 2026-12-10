import Submission.Bands

/-! The original-degree bands and the simultaneous reservation for all their vertices. -/
set_option exponentiation.threshold 2048

namespace EG.Bands.SetupConstruction
open Finset

private theorem upper_eq (i : ℕ) : K i = t (i+1)^512 := by
  have h : t (i+1) = t i ^ 2 := by rw [t, pow_succ 2 i, pow_mul, t]
  rw [K, h, ← pow_mul]

private theorem lower_mono : Monotone (fun i : ℕ => t i^512) := by
  intro i j h
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 1024)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)) _

private theorem two_le_t (i : ℕ) : 2 ≤ t i :=
  (by decide : 2 ≤ 1024).trans (Nat.le_self_pow (Nat.two_pow_pos i).ne' _)

theorem K_pos (i : ℕ) : 0 < K i := pow_pos (by have := two_le_t i; omega : 0 < t i) _

private theorem upper_bound (n : ℕ) : n < K n :=
  (n.lt_two_pow_self.trans (Nat.lt_pow_self (by decide : 1 < 1024))).trans_le
    (Nat.le_self_pow (by decide : 1024 ≠ 0) (t n))

private theorem cover {d : ℕ} (hd : t 0 ^ 512 ≤ d) (n : ℕ) (hn : d < K n) :
    ∃ i ≤ n, t i ^ 512 ≤ d ∧ d < K i := by
  induction n with
  | zero => exact ⟨0, le_rfl, hd, hn⟩
  | succ n ih =>
    by_cases h : d < K n
    · obtain ⟨i, hi, hdeg⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, hdeg⟩
    · exact ⟨n+1, le_rfl, upper_eq n ▸ le_of_not_gt h, hn⟩

variable {V : Type*} [DecidableEq V] [Fintype V]

def band (E : Ed V) {m : ℕ} (i : Fin m) : Finset V :=
  univ.filter (fun v => t i ^ 512 ≤ (nbr E v).card ∧ (nbr E v).card < K i)

theorem mem_band {E : Ed V} {m : ℕ} {i : Fin m} {v : V} :
    v ∈ band E i ↔ t i ^ 512 ≤ (nbr E v).card ∧ (nbr E v).card < K i := by simp [band]

theorem disjoint_bands (E : Ed V) (m : ℕ) : Pairwise fun i j : Fin m => Disjoint (band E i) (band E j) := by
  have ordered (i j : Fin m) (h : i < j) : Disjoint (band E i) (band E j) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hle : K i ≤ t j^512 := (upper_eq i).le.trans (lower_mono (Nat.succ_le_of_lt h))
    exact (mem_band.mp hv).2.not_ge (hle.trans (mem_band.mp hv').1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered i j h
  · exact (ordered j i h).symm

theorem off_band_low (E : Ed V) (v : V) (hoff : ∀ i : Fin (Fintype.card V + 1), v ∉ band E i) :
    (nbr E v).card < t 0 ^ 512 := by
  by_contra! hd
  obtain ⟨k, hk, hl, hu⟩ := cover hd (Fintype.card V)
    ((nbr E v).card_le_univ.trans_lt (upper_bound _))
  exact hoff ⟨k, Nat.lt_succ_of_le hk⟩ (mem_band.mpr ⟨hl, hu⟩)

/-- Split a single global exclusive reservation, without making separate calls for
compact and far spokes. -/
theorem reserve (E : Ed V) (hs : Simple E) (m : ℕ) :
    ∃ (H : Fin m → Finset V) (c f : V → Finset V),
      (∀ i, (H i).card * D i ^ 8 ≤ 2 * Fintype.card V) ∧
      Fans E (fun v => c v ∪ f v) ∧ (∀ v, Disjoint (c v) (f v)) ∧
      (∀ v, (∀ i : Fin m, v ∉ band E i) → c v ∪ f v = ∅) ∧
      ∀ i v, v ∈ band E i → c v ∪ f v ⊆ H i ∧ (c v).card = D i ∧ (f v).card = 7 * D i := by
  classical
  have hd (i : Fin m) (v : V) (hv : v ∈ band E i) : D i ^ 32 ≤ (nbr E v).card := by
    rw [D, ← pow_mul]; exact (mem_band.mp hv).1
  obtain ⟨H, B, hB, hoff, hport⟩ := exists_tier_fans E hs (band E : Fin m → _) (fun i => D i)
    (disjoint_bands E m) (fun i => (two_le_t i).trans (Nat.le_self_pow (by decide : 16 ≠ 0) _)) hd
  choose c hsub hc using fun v : V => exists_subset_card_eq (Nat.div_le_self (B v).card 8)
  let f := fun v => B v \ c v
  have hu (v : V) : c v ∪ f v = B v := union_sdiff_of_subset (hsub v)
  refine ⟨H, c, f, fun i => (hport i).1, ?_, fun _ => disjoint_sdiff,
    fun v hv => (hu v).trans (hoff v hv), ?_⟩
  · rwa [show (fun v => c v ∪ f v) = B from funext hu]
  · intro i v hv
    obtain ⟨hH, h8⟩ := (hport i).2.2 v hv
    have hc' : (c v).card = D i := by rw [hc v, h8, Nat.mul_div_cancel_left _ (by decide)]
    refine ⟨hu v ▸ hH, hc', ?_⟩
    change (B v \ c v).card = _
    rw [card_sdiff_of_subset (hsub v), h8, hc']; omega

end EG.Bands.SetupConstruction
