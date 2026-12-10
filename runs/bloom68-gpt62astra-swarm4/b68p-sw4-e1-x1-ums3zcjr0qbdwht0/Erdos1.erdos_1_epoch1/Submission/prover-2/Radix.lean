import FormalConjecturesUtil

/-! High-radix encodings of sum-distinct sets. -/
open Finset

namespace Erdos1.Radix

variable {d m : ℕ}

def bitWeight (b : Fin d → ℕ) (x : Fin d × Fin m) : ℕ := b x.1 * 2 ^ x.2.val

def layer (s : Finset (Fin d × Fin m)) (i : Fin d) : Finset (Fin m) :=
  univ.filter fun j ↦ (i,j) ∈ s

def digit (s : Finset (Fin d × Fin m)) (i : Fin d) : Fin (2 ^ m) :=
  ⟨∑ j ∈ (layer s i).map Fin.valEmbedding, 2 ^ j, Nat.geomSum_lt (by decide) (by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
    exact x.isLt)⟩

theorem digit_injective : Function.Injective (digit (d := d) (m := m)) := by
  intro s t h
  ext p
  have h' := congrArg Fin.val (congrFun h p.1)
  have h'' : (layer s p.1).map Fin.valEmbedding = (layer t p.1).map Fin.valEmbedding := Finset.geomSum_injective (n := 2) (by decide) h'
  have hh := Finset.map_injective Fin.valEmbedding h''
  simpa [layer] using (Finset.ext_iff.mp hh p.2)

theorem sum_bitWeight (s : Finset (Fin d × Fin m)) (b : Fin d → ℕ) :
    s.sum (bitWeight b) = ∑ i, b i * (digit s i).val := by
  classical
  calc
    _ = (univ.filter (· ∈ s)).sum (bitWeight b) := by simp
    _ = _ := by
      simp only [sum_filter, Fintype.sum_prod_type, bitWeight, digit, Finset.sum_map, layer,
        Fin.valEmbedding_apply, Finset.mul_sum, mul_ite, mul_zero]


theorem binarize_injective (b : Fin d → ℕ)
    (hb : Function.Injective fun x : Fin d → Fin (2 ^ m) ↦ ∑ i, b i * (x i).val) :
    Function.Injective (fun s : Finset (Fin d × Fin m) ↦ s.sum (bitWeight b)) := by
  intro s t h
  apply digit_injective
  apply hb
  simpa only [← sum_bitWeight] using h

theorem binarize (N : ℕ) (b : Fin d → ℕ) (h1 : ∀ i, 0 < b i) (hN : ∀ i, b i ≤ N)
    (hb : Function.Injective fun x : Fin d → Fin (2 ^ m) ↦ ∑ i, b i * (x i).val) :
    ∃ A : Finset ℕ, A.card = d * m ∧ A ⊆ Icc 1 (N * 2 ^ (m - 1)) ∧
      (fun (s : A.powerset) ↦ s.val.sum id).Injective := by
  classical
  let w : Fin d × Fin m → ℕ := bitWeight b
  have hpow := binarize_injective b hb
  have hw : Function.Injective w := by
    intro x y h
    apply Finset.singleton_injective
    apply hpow
    simpa using h
  let A : Finset ℕ := univ.image w
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [show A = _ from rfl, card_image_of_injective _ hw]
    simp
  · intro n hn
    obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.mul_pos (h1 i) (by positivity), Nat.mul_le_mul (hN i)
      (Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega))⟩
  · rintro ⟨s,hs⟩ ⟨t,ht⟩ h
    apply Subtype.ext
    let pre (s : Finset ℕ) : Finset (Fin d × Fin m) := univ.filter fun p ↦ w p ∈ s
    have H : ∀ s ∈ A.powerset, (pre s).image w = s := by
      intro s hs
      ext n
      constructor
      · intro hn
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
        exact (mem_filter.mp hp).2
      · intro hn
        have := mem_powerset.mp hs hn
        obtain ⟨p,hp,rfl⟩ := mem_image.mp this
        exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hn⟩,rfl⟩
    have hp : pre s = pre t := by
      apply hpow
      change (∑ p ∈ pre s, id (w p)) = ∑ p ∈ pre t, id (w p)
      rw [← sum_image hw.injOn, ← sum_image hw.injOn, H s hs, H t ht]
      exact h
    exact (H s hs).symm.trans ((congrArg (Finset.image w) hp).trans (H t ht))

/-- No nontrivial kernel vector whose coordinates lie strictly in `(-B,B)`. -/
def KernelFree (B : ℕ) (b : Fin d → ℕ) : Prop :=
  ∀ z : Fin d → ℤ, (∀ i, |z i| < (B : ℤ)) → ∑ i, z i * (b i : ℤ) = 0 → ∀ i, z i = 0

theorem box_injective {B : ℕ} {b : Fin d → ℕ} (hb : KernelFree B b) :
    Function.Injective fun x : Fin d → Fin B ↦ ∑ i, b i * (x i).val := by
  intro x y h
  let z (i : Fin d) : ℤ := (x i : ℕ) - (y i : ℕ)
  have hz : ∀ i, |z i| < (B : ℤ) := by
    intro i
    have hx := (x i).isLt
    have hy := (y i).isLt
    dsimp [z]
    exact abs_lt.mpr ⟨by omega, by omega⟩
  have hs : ∑ i, z i * (b i : ℤ) = 0 := by
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    simp only [z, sub_mul, sum_sub_distrib]
    simp_rw [mul_comm _ (b _ : ℤ)]
    omega
  funext i
  apply Fin.ext
  have := hb z hz hs i
  dsimp [z] at this
  omega

/-- An asymptotically small family of kernel-free boxes suffices to disprove the
Erdős distinct-subset-sums conjecture. The rank is `d+1` and the sidelength is `2^m`. -/
theorem counterexample_for_each_C
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ (d m N : ℕ) (b : Fin (d+1) → ℕ),
      (∀ i, 0 < b i) ∧ (∀ i, b i ≤ N) ∧ KernelFree (2 ^ m) b ∧
      (N : ℝ) ≤ ε * ((2 : ℝ) ^ m) ^ d)
    (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ), (A ⊆ Icc 1 N ∧
      (fun (s : A.powerset) ↦ s.val.sum id).Injective) ∧ N ≠ 0 ∧
      (N : ℝ) ≤ C * 2 ^ A.card := by
  obtain ⟨d,m,N,b,hpos,hle,hfree,hsize⟩ := hsmall C hC
  obtain ⟨A, hcard, hAI, hdist⟩ := binarize N b hpos hle (box_injective hfree)
  refine ⟨N * 2^(m-1), A, ⟨hAI, hdist⟩, ?_, ?_⟩
  · exact Nat.ne_of_gt (Nat.mul_pos ((hpos 0).trans_le (hle 0)) (pow_pos (by decide) _))
  · rw [hcard, mul_comm (d+1) m, pow_mul, pow_succ]
    push_cast
    calc
      _ ≤ C * ((2 : ℝ) ^ m) ^ d * (2 : ℝ) ^ m := by
        exact mul_le_mul hsize (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
          (by positivity) (by positivity)
      _ = _ := by ring

end Erdos1.Radix
