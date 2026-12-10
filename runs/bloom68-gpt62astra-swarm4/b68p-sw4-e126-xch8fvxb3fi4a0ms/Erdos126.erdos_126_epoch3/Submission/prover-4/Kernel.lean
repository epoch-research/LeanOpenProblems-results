import Submission.Local

/-!
# A signed residue-class counting bound

At a fixed depth, matching residues minus matching opposite residues has
nonnegative mass on any square block. This follows by pairing each residue
with its negative and summing squares of the differences of their populations.
We use the depth bound only off the diagonal.
-/

namespace E126

private noncomputable def kernelInd {α : Type*} [DecidableEq α] (s t : α) : ℝ :=
  if s = t then 1 else 0

private theorem sum_kernelInd_mul {α : Type*} [DecidableEq α] (U : Finset α) (s t : α)
    (hs : s ∈ U) :
    ∑ z ∈ U, kernelInd s z * kernelInd t z = kernelInd s t := by
  rw [Finset.sum_eq_single s]
  · by_cases h : s = t <;> simp [kernelInd, h, Ne.symm]
  · intro b _ hb; simp [kernelInd, Ne.symm hb]
  · exact fun h => (h hs).elim

private theorem signed_block {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (f : α → β) (j : β → β) (hj : Function.Involutive j) :
    0 ≤ ∑ xy ∈ B ×ˢ B, (kernelInd (f xy.1) (f xy.2) - kernelInd (f xy.1) (j (f xy.2))) := by
  classical
  let U := B.image f ∪ B.image (fun x => j (f x))
  let g (x : α) (t : β) := kernelInd (f x) t - kernelInd (j (f x)) t
  have hgram (x : α) (hx : x ∈ B) (y : α) :
      ∑ t ∈ U, g x t * g y t =
        2 * (kernelInd (f x) (f y) - kernelInd (f x) (j (f y))) := by
    have hU : f x ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
    have hjU : j (f x) ∈ U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    simp only [g, sub_mul, mul_sub, Finset.sum_sub_distrib, sum_kernelInd_mul _ _ _ hU,
      sum_kernelInd_mul _ _ _ hjU]
    have h1 : j (f x) = j (f y) ↔ f x = f y := hj.injective.eq_iff
    have h2 : j (f x) = f y ↔ f x = j (f y) := by
      constructor
      · intro h; simpa [hj (f x)] using congrArg j h
      · intro h; rw [h, hj]
    simp only [kernelInd, h1, h2]
    ring
  have hn : 0 ≤ ∑ t ∈ U, ((∑ x ∈ B, g x t) * (∑ y ∈ B, g y t)) :=
    Finset.sum_nonneg fun t _ => mul_self_nonneg _
  simp only [Finset.sum_mul_sum] at hn
  rw [Finset.sum_comm] at hn
  simp_rw [@Finset.sum_comm _ _ _ _ U B] at hn
  have hsum : ∑ x ∈ B, ∑ y ∈ B, ∑ t ∈ U, g x t * g y t =
      2 * (∑ x ∈ B, ∑ y ∈ B,
        (kernelInd (f x) (f y) - kernelInd (f x) (j (f y)))) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => hgram x hx y
  rw [hsum] at hn
  rw [Finset.sum_product]
  linarith

private theorem signed_offdiag {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (f : α → β) (j : β → β) (hj : Function.Involutive j) :
    -(B.card : ℝ) ≤ ∑ xy ∈ B.offDiag,
      (kernelInd (f xy.1) (f xy.2) - kernelInd (f xy.1) (j (f xy.2))) := by
  let K (xy : α × α) := kernelInd (f xy.1) (f xy.2) - kernelInd (f xy.1) (j (f xy.2))
  have h : 0 ≤ ∑ xy ∈ B ×ˢ B, K xy := signed_block B f j hj
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag B),
    Finset.sum_diag] at h
  have hle : ∑ x ∈ B, K (x,x) ≤ (B.card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ B, (1:ℝ) := Finset.sum_le_sum fun x _ => by
        dsimp [K, kernelInd]
        split_ifs <;> norm_num
      _ = _ := by simp
  change _ ≤ ∑ xy ∈ B.offDiag, K xy
  linarith

private theorem kernel_level (B : Finset ℕ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hB : ∀ x ∈ B, x ≠ 0) :
    -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag,
      ((if k ≤ ed p z.1 z.2 then (1:ℝ) else 0) - (if k ≤ ep p z.1 z.2 then 1 else 0)) := by
  let f (x : ℕ) : ℕ × ZMod (p^k) := (x.factorization p, (ordCompl[p] x : ℕ))
  let j (z : ℕ × ZMod (p^k)) := (z.1, -z.2)
  refine le_trans (signed_offdiag B f j (by intro z; simp [j])) (le_of_eq ?_)
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ hz
  obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp hz
  simp [f, j, kernelInd, le_ed_iff hp (hB x hx) (hB y hy) hk hxy,
    le_ep_iff hp (hB x hx) (hB y hy) hk]

private theorem sum_kernel_depth {M e : ℕ} (h : e ≤ M) :
    ∑ k ∈ Finset.range M, (if k+1 ≤ e then (1:ℝ) else 0) = e := by
  have hh : (Finset.range M).filter (fun k => k < e) = Finset.range e := by
    ext k; simpa using (show (k < M ∧ k < e) ↔ k < e by omega)
  simp [hh]

/-- In the full square block each signed residue kernel has nonnegative sum;
truncating at depth `⌊H/log p⌋` bounds the diagonal cost by `card B * H`
without changing any off-diagonal counts. -/
theorem kernel_est (B : Finset ℕ) {p : ℕ} (hp : p.Prime) (hB : ∀ x ∈ B, x ≠ 0) {H : ℝ}
    (hH : 0 ≤ H)
    (hb : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → lam p x y ≤ H ∧ del p x y ≤ H) :
    -(B.card : ℝ)*H ≤ ∑ z ∈ B.offDiag, (del p z.1 z.2 - lam p z.1 z.2) := by
  let l := Real.log (p:ℝ)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast hp.one_lt)
  let M := ⌊H/l⌋₊
  have hM : (M:ℝ)*l ≤ H := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg hH hl.le))
  let K (k : ℕ) (z : ℕ × ℕ) := (if k+1 ≤ ed p z.1 z.2 then (1:ℝ) else 0) -
    (if k+1 ≤ ep p z.1 z.2 then 1 else 0)
  have hs : ∑ k ∈ Finset.range M, (-(B.card : ℝ)) ≤
      ∑ k ∈ Finset.range M, ∑ z ∈ B.offDiag, K k z :=
    Finset.sum_le_sum fun k _ => kernel_level B hp (k := k+1) (by omega) hB
  rw [Finset.sum_comm] at hs
  have he (z : ℕ × ℕ) (hz : z ∈ B.offDiag) :
      ∑ k ∈ Finset.range M, K k z = (ed p z.1 z.2 : ℝ) - ep p z.1 z.2 := by
    obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp hz
    obtain ⟨h1,h2⟩ := hb _ hx _ hy hxy
    have h1' : ep p z.1 z.2 ≤ M := Nat.le_floor ((le_div_iff₀ hl).mpr h1)
    have h2' : ed p z.1 z.2 ≤ M := Nat.le_floor ((le_div_iff₀ hl).mpr h2)
    simp only [K, Finset.sum_sub_distrib, sum_kernel_depth h2', sum_kernel_depth h1']
  simp only [Finset.sum_congr rfl he] at hs
  calc
    -(B.card : ℝ)*H ≤ -(B.card : ℝ)*(M*l) := mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr (Nat.cast_nonneg _))
    _ = (∑ k ∈ Finset.range M, (-(B.card : ℝ)))*l := by simp; ring
    _ ≤ _ := by
      simpa only [Finset.sum_mul, sub_mul, lam, del, l] using mul_le_mul_of_nonneg_right hs hl.le

end E126
