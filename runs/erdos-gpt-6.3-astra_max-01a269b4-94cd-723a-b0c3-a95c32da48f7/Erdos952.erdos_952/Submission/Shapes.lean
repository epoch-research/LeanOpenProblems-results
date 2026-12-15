import Submission.Experiment
/-! Pigeonhole bounded-step path shapes starting along an arithmetic progression. -/
noncomputable section
namespace Moat.Sieve
open Finset
open scoped BigOperators

set_option autoImplicit false

private theorem nat_le_E (n : ℕ) : (n:ℝ) ≤ E n := by
  rw [← E_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- At most `b` distinct starting times can be too late for a full block. -/
private theorem starts_card {N b : ℕ} (hb : 100 ≤ b) {T : Finset ℕ}
    (hT : E (↑(b^3:ℕ) - 5*b) ≤ (T.card:ℝ)) {t : ℕ → ℕ}
    (ht : ∀ m ∈ T, t m < N) (hinj : Set.InjOn t ↑T) :
    E (↑(b^3:ℕ) - 6*b) ≤ ((T.filter fun m ↦ t m + b ≤ N).card:ℝ) := by
  have hlate : (T.filter fun m ↦ ¬ t m + b ≤ N).card ≤ b := by
    calc
      _ ≤ (Ico (N-b) N).card := by
        refine card_le_card_of_injOn t ?_ (hinj.mono fun _ hm ↦ (mem_filter.mp hm).1)
        intro m hm
        obtain ⟨hm, h⟩ := mem_filter.mp hm
        exact mem_Ico.mpr ⟨by omega, ht m hm⟩
      _ ≤ b := by rw [Nat.card_Ico]; omega
  have hsize : (T.card:ℝ) ≤ ((T.filter fun m ↦ t m + b ≤ N).card:ℝ) + b := by
    exact_mod_cast (show T.card ≤ (T.filter fun m ↦ t m + b ≤ N).card + b by
      rw [← card_filter_add_card_filter_not (s := T) (fun m ↦ t m + b ≤ N)]
      exact Nat.add_le_add_left hlate _)
  have hpow : 7*b ≤ b^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right b (by nlinarith)
  have hsmall : (b:ℝ) ≤ E (↑(b^3:ℕ) - 6*b) := (nat_le_E b).trans (E_le.mpr (by omega))
  have hdouble : E (↑(b^3:ℕ) - 6*b) + E (↑(b^3:ℕ) - 6*b) ≤ E (↑(b^3:ℕ) - 5*b) := by
    rw [E_add, E_le]; omega
  linarith only [hsmall, hdouble, hT, hsize]

/-- Successive increments, with a zero increment at index `0`. -/
private def steps (b : ℕ) (y : Path) (i : Fin b) : ℤ × ℤ :=
  let d := y i - y (i.val - 1)
  (d.re, d.im)

private def shapes (K b : ℕ) :=
  Fintype.piFinset (fun _ : Fin b ↦ Icc (-(K:ℤ)) K ×ˢ Icc (-(K:ℤ)) K)

private theorem steps_mem {K b : ℕ} {y : Path} (w : Walk K b y) : steps b y ∈ shapes K b := by
  refine Fintype.mem_piFinset.mpr fun i ↦ ?_
  have hd : i.val.dist (i.val - 1) ≤ 1 := by unfold Nat.dist; omega
  have h : Box (y i - y (i.val - 1)) K :=
    (w.lip i (i.val - 1) i.isLt (by omega)).mono (by simpa using Nat.mul_le_mul_left K hd)
  simp only [steps, mem_product, mem_Icc]
  unfold Box at h
  omega

private theorem eq_of_steps_eq {b : ℕ} {y z : Path} (h₀ : y 0 = z 0)
    (h : steps b y = steps b z) (s : ℕ) (hs : s < b) : y s = z s := by
  induction s with
  | zero => exact h₀
  | succ s ih =>
    have he := congrFun h ⟨s+1, hs⟩
    have hd : y (s+1) - y s = z (s+1) - z s :=
      Zsqrtd.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
    rw [ih (by omega)] at hd
    exact sub_left_inj.mp hd

private theorem shapes_card (K b : ℕ) : (shapes K b).card = ((2*K+1)^2)^b := by
  have h : (Icc (-(K:ℤ)) K).card = 2*K+1 := by rw [Int.card_Icc]; omega
  rw [shapes, Fintype.card_piFinset_const, card_product, h, sq]

private theorem shapes_cost (K b : ℕ) :
    (shapes K b).card • E (↑(b^3:ℕ) - (↑((2*K+1)^2+6:ℕ):ℤ)*b) ≤ E (↑(b^3:ℕ) - 6*b) := by
  rw [nsmul_eq_mul, shapes_card, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (nat_le_E ((2*K+1)^2)) b) (E_nonneg _)).trans ?_
  rw [E_pow, E_mul, E_le]
  exact le_of_eq (by push_cast; ring)

/-- A dense translate along a path gives many translates of the same short path. -/
theorem common_shape {K N b M : ℕ} {z : Path} (w : Walk K N z) (av : Avoid M N z)
    (hb : 100 ≤ b) (x v : GaussianInt) (hv : v ≠ 0)
    (T : Finset ℕ) (hT : E (↑(b^3:ℕ) - 5*b) ≤ (T.card:ℝ))
    (hx : ∀ m ∈ T, ∃ t < N, z t = x + m • v) :
    ∃ W ⊆ T, E (↑(b^3:ℕ) - (↑((2*K+1)^2+6:ℕ):ℤ)*b) ≤ (W.card:ℝ) ∧
      ∃ y : Path, Walk K b y ∧ ∀ m ∈ W, Avoid M b (fun s ↦ y s + m • v) := by
  choose! t ht hz using hx
  have hinj : Set.InjOn t ↑T := by
    intro m hm n hn h
    have he : x + m • v = x + n • v := by rw [← hz m hm, h, hz n hn]
    have hmul := add_left_cancel he
    rw [nsmul_eq_mul, nsmul_eq_mul] at hmul
    exact Nat.cast_injective (R := GaussianInt) (mul_right_cancel₀ hv hmul)
  let S := T.filter fun m ↦ t m + b ≤ N
  let y (m : ℕ) : Path := fun s ↦ z (t m + s) - m • v
  have h₀ (m) (hm : m ∈ S) : y m 0 = x := by
    simp [y, hz m (mem_filter.mp hm).1]
  have hw (m) (hm : m ∈ S) : Walk K b (y m) := by
    have w' := w.sub (mem_filter.mp hm).2
    refine ⟨fun _ ha _ hc h ↦ w'.inj ha hc (sub_left_inj.mp h), ?_⟩
    intro a c ha hc
    simp only [y, sub_sub_sub_cancel_right]
    exact w'.lip a c ha hc
  have hmap (m) (hm : m ∈ S) : steps b (y m) ∈ shapes K b := steps_mem (hw m hm)
  have hne : (shapes K b).Nonempty := by rw [← card_pos, shapes_card]; positivity
  obtain ⟨q, _, hW⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hne
    ((shapes_cost K b).trans (starts_card hb hT ht hinj))
  let W := S.filter fun m ↦ steps b (y m) = q
  have hWne : W.Nonempty := card_pos.mp <| Nat.cast_pos.mp <| (E_pos _).trans_le hW
  obtain ⟨r, hr⟩ := hWne
  obtain ⟨hrS, hrq⟩ := mem_filter.mp hr
  refine ⟨W, (filter_subset ..).trans (filter_subset ..), hW, y r, hw r hrS, ?_⟩
  intro m hm i hi s hs
  obtain ⟨hmS, hmq⟩ := mem_filter.mp hm
  have he := eq_of_steps_eq ((h₀ r hrS).trans (h₀ m hmS).symm) (hrq.trans hmq.symm) s hs
  change red i (y r s + m • v) ≠ 0
  rw [he]
  simp only [y, sub_add_cancel]
  exact av.sub (mem_filter.mp hmS).2 i hi s hs
end Moat.Sieve
