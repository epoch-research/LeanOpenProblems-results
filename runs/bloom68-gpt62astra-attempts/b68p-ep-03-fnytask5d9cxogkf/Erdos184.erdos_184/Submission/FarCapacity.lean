import Submission.BandGoals

/-! Lists for the far calls: a row belongs to just one call, whereas the load at
one receiver is summed over **all** possible lower owner bands. -/
set_option exponentiation.threshold 2048

namespace EG.Bands.Far
open Finset

private theorem two_le_t (i : ℕ) : 2 ≤ t i :=
  (by decide : 2 ≤ 1024).trans (Nat.le_self_pow (Nat.two_pow_pos i).ne' _)

theorem two_le_K (i : ℕ) : 2 ≤ K i :=
  (two_le_t i).trans (Nat.le_self_pow (by decide : (1024 : ℕ) ≠ 0) _)

private theorem t_add (i k : ℕ) : t (i + k) = t i ^ (2 ^ k) := by
  simp only [t, pow_add, pow_mul]

private theorem K_double (i : ℕ) : 2 * K i ≤ K (i + 1) := calc
  _ ≤ K i * K i := Nat.mul_le_mul_right _ (two_le_K i)
  _ = K (i + 1) := by rw [← pow_two]; simp only [K, t_add i 1, pow_one, ← pow_mul]

private theorem K_le_D {i j : ℕ} (hij : i + 7 ≤ j) : K i ≤ D j := calc
  K i ≤ t i ^ (2^7 * 16) := Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le (two_le_t i))
    (by decide : 1024 ≤ 2^7 * 16)
  _ = D (i + 7) := by rw [D, t_add i 7, pow_mul]
  _ ≤ D j := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 1024)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hij)) _

private theorem prefix_K (n : ℕ) : ∑ i ∈ range (n + 1), K i ≤ 2 * K n := by
  induction n with
  | zero => simp [two_mul]
  | succ n ih =>
    rw [sum_range_succ, two_mul]
    exact Nat.add_le_add_right (ih.trans (K_double n)) _

private theorem sum_far_K {m : ℕ} (j : Fin m) :
    ∑ i ∈ univ.filter (fun i : Fin m => i.val + 7 ≤ j.val), K i ≤ 2 * D j := by
  let I := univ.filter (fun i : Fin m => i.val + 7 ≤ j.val)
  change (∑ i ∈ I, K i) ≤ _
  rcases I.eq_empty_or_nonempty with h | h
  · simp [h]
  let n := I.max' h
  have hn : n ∈ I := I.max'_mem h
  have sub : I.image Fin.val ⊆ range (n.val + 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (show i ≤ n from I.le_max' i hi))
  calc
    (∑ i ∈ I, K i) = ∑ i ∈ I.image Fin.val, K i := (sum_image (fun _ _ _ _ eq => Fin.ext eq)).symm
    _ ≤ ∑ i ∈ range (n.val + 1), K i := sum_le_sum_of_subset sub
    _ ≤ 2 * K n := prefix_K n
    _ ≤ 2 * D j := Nat.mul_le_mul_left _ (K_le_D (mem_filter.mp hn).2)

variable {V : Type*} [DecidableEq V] [Fintype V] {E : Ed V} {m : ℕ}

/-- Only these arcs will receive a spoke. The others cost just their primary edge. -/
def kept (b : Setup E m) (i : Fin m) :=
  (b.far i).filter (fun e => e.1 ∉ farH b.H i ∧ e.2 ∉ farH b.H i)

def demand (b : Setup E m) := univ.biUnion (kept b)

theorem kept_sub (b : Setup E m) (i : Fin m) : kept b i ⊆ b.far i := filter_subset ..

theorem kept_demand (b : Setup E m) (i : Fin m) : kept b i ⊆ demand b :=
  subset_biUnion_of_mem _ (mem_univ i)

theorem band_unique (b : Setup E m) {i j : Fin m} {v : V} (hi : v ∈ b.W i) (hj : v ∈ b.W j) :
    i = j := by
  by_contra h
  exact disjoint_left.mp (b.disjW h) hi hj

private theorem row_card (b : Setup E m) (i : Fin m) {u : V} (hu : u ∈ b.W i) :
    ((demand b).filter (fun a => a.1 = u)).card ≤ K i := by
  apply le_trans (card_le_card ?_) (b.farOut i u)
  intro a ha
  obtain ⟨ha, hau⟩ := mem_filter.mp ha
  obtain ⟨k, _, hk⟩ := mem_biUnion.mp ha
  have hf := kept_sub b k hk
  have hki := band_unique b (hau ▸ (b.farEnds k a hf).1 : u ∈ b.W k) hu
  exact mem_filter.mpr ⟨hki ▸ hf, hau⟩

private theorem receiver_card (b : Setup E m) (j : Fin m) {z : V} (hz : z ∈ b.W j) :
    ((demand b).filter (fun a => a.2 = z)).card ≤ 2 * D j := by
  let I := univ.filter (fun i : Fin m => i.val + 7 ≤ j.val)
  let P := fun i => (b.far i).filter (fun a => a.2 = z)
  have sub : (demand b).filter (fun a => a.2 = z) ⊆ I.biUnion P := by
    intro a ha
    obtain ⟨ha, haz⟩ := mem_filter.mp ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    have hf := kept_sub b i hi
    obtain ⟨_, l, hil, hl⟩ := b.farEnds i a hf
    have hlj := band_unique b (haz ▸ hl : z ∈ b.W l) hz
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hlj ▸ hil⟩, mem_filter.mpr ⟨hf, haz⟩⟩
  calc
    _ ≤ (I.biUnion P).card := card_le_card sub
    _ ≤ ∑ i ∈ I, (P i).card := card_biUnion_le
    _ ≤ ∑ i ∈ I, K i := sum_le_sum fun i _ => b.farIn i z
    _ ≤ 2 * D j := sum_far_K j

/-- The union of the two conflict fibres is strictly smaller than the receiver's
far list. This counts receiver conflicts even when they come from other calls. -/
theorem headroom (b : Setup E m) (e : V × V) (he : e ∈ demand b) :
    ((demand b).filter (fun a => a.1 = e.1)).card + ((demand b).filter (fun a => a.2 = e.2)).card <
      (b.f e.2).card := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  obtain ⟨hu, j, hij, hz⟩ := b.farEnds i e (kept_sub b i hi)
  calc
    _ ≤ K i + 2 * D j := Nat.add_le_add (row_card b i hu) (receiver_card b j hz)
    _ < 7 * D j := by have := K_le_D hij; have := two_le_K i; omega
    _ = _ := (b.ports j e.2 hz).2.2.symm

end EG.Bands.Far
