import FormalConjecturesUtil

/-! # A finite simple-bivector witness family for split polarity

For two nonproportional split-null labels `(v,w)` and `(u,z)` with equal Gram entries,
one of the `2 * card ι ^ 2` signed coordinate swaps `twist i j c` on the second factor
puts the labels in a common affine simple-skew chart. In this chart a label with
nonzero difference `p`, sum `s`, has precisely `p ∧ t` for `s·t=1` as its witness locus.
-/

namespace Erdos1083.BareWitness
open Matrix
open scoped BigOperators Matrix
noncomputable section

variable {ι : Type*}
abbrev Vec (ι : Type*) := ι → ℝ
abbrev Mat (ι : Type*) := Matrix ι ι ℝ

def wedge (a b : Vec ι) : Mat ι := vecMulVec a b - vecMulVec b a

def Simple (M : Mat ι) : Prop := ∃ a b, M = wedge a b

lemma wedge_apply (a b : Vec ι) (i j : ι) :
    wedge a b i j = a i * b j - b i * a j := rfl

lemma wedge_smul_left (c : ℝ) (a b : Vec ι) : wedge (c • a) b = c • wedge a b := by
  ext i j
  simp only [wedge_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable [Fintype ι]

lemma wedge_mulVec (a b v : Vec ι) :
    (wedge a b).mulVec v = (b ⬝ᵥ v) • a - (a ⬝ᵥ v) • b := by
  rw [wedge, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
  ext i
  change a i * (b ⬝ᵥ v) - b i * (a ⬝ᵥ v) = (b ⬝ᵥ v) * a i - (a ⬝ᵥ v) * b i
  ring

/-- Sum `s=v+w`, difference `p=v-w` for any split-null pair `v,w`. -/
def Test (M : Mat ι) (v w : Vec ι) : Prop := M.mulVec (v+w) = v-w

/-- An entire one-site witness trace, including the converse direction. -/
theorem trace_iff {M : Mat ι} {s p : Vec ι} (hp : p ≠ 0) (hsp : p ⬝ᵥ s = 0) :
    (Simple M ∧ M.mulVec s = p) ↔ ∃ t : Vec ι, t ⬝ᵥ s = 1 ∧ M = wedge p t := by
  constructor
  · rintro ⟨⟨a,b,rfl⟩, mh⟩
    rw [wedge_mulVec] at mh
    by_cases ha : b ⬝ᵥ s = 0
    · have hb : a ⬝ᵥ s ≠ 0 := by
        intro he
        exact hp (by simpa only [ha, he, zero_smul, sub_zero] using mh.symm)
      refine ⟨(a ⬝ᵥ s)⁻¹ • a, by simp [smul_dotProduct, hb], ?_⟩
      rw [← mh]
      ext i j
      simp only [wedge_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ha, zero_mul, zero_sub]
      field_simp
      ring
    · refine ⟨(b ⬝ᵥ s)⁻¹ • b, by simp [smul_dotProduct, ha], ?_⟩
      rw [← mh]
      ext i j
      simp only [wedge_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨_,_,rfl⟩, by simp only [wedge_mulVec, ht, hsp, one_smul, zero_smul, sub_zero]⟩

/-- Common simple-skew tests never introduce a false polar incidence. -/
theorem compatible_of_tests {M : Mat ι} {v w u z : Vec ι} (h : Simple M)
    (hx : Test M v w) (hy : Test M u z) : v ⬝ᵥ u = w ⬝ᵥ z := by
  rcases h with ⟨a,b,rfl⟩
  have alt (s t : Vec ι) :
      ((wedge a b).mulVec s) ⬝ᵥ t + ((wedge a b).mulVec t) ⬝ᵥ s = 0 := by
    simp only [wedge_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hxy := alt (v+w) (u+z)
  rw [show (wedge a b).mulVec _ = _ from hx, show (wedge a b).mulVec _ = _ from hy] at hxy
  simp only [sub_dotProduct,dotProduct_add] at hxy
  rw [dotProduct_comm u v, dotProduct_comm u w, dotProduct_comm z v, dotProduct_comm z w] at hxy
  linarith

def omega (v w u z : Vec ι) : ℝ := v ⬝ᵥ z - u ⬝ᵥ w

/-- Explicit simple witness, with no division by any Euclidean angle or conditioning bound. -/
theorem witness_of_omega {v w u z : Vec ι}
    (hx : v ⬝ᵥ v = w ⬝ᵥ w) (hy : u ⬝ᵥ u = z ⬝ᵥ z)
    (hxy : v ⬝ᵥ u = w ⬝ᵥ z) (hn : omega v w u z ≠ 0) :
    ∃ M : Mat ι, Simple M ∧ Test M v w ∧ Test M u z := by
  let k := omega v w u z
  have hk : k ≠ 0 := hn
  have hxx : (v-w) ⬝ᵥ (v+w) = 0 := by
    simp only [sub_dotProduct, dotProduct_add]
    rw [dotProduct_comm w v, hx]
    ring
  have hyy : (u-z) ⬝ᵥ (u+z) = 0 := by
    simp only [sub_dotProduct,dotProduct_add]
    rw [dotProduct_comm z u,hy]
    ring
  have hst : (v-w) ⬝ᵥ (u+z) = k := by
    simp only [sub_dotProduct, dotProduct_add, k, omega]
    rw [dotProduct_comm w u, hxy]
    ring
  have hts : (u-z) ⬝ᵥ (v+w) = -k := by
    simp only [sub_dotProduct, dotProduct_add, k, omega]
    rw [dotProduct_comm u v, dotProduct_comm z v, dotProduct_comm z w, hxy]
    ring
  use (k⁻¹ • wedge (u-z) (v-w))
  refine ⟨⟨_,_, (wedge_smul_left ..).symm⟩,?_,?_⟩
  · unfold Test
    simp [Matrix.smul_mulVec, wedge_mulVec, hxx, hts, smul_smul, hk]
  · unfold Test
    simp [Matrix.smul_mulVec, wedge_mulVec, hyy, hst, smul_smul, hk]

/-- Distinct projective labels produce a nonzero matrix test. -/
lemma exists_tensor_entry {v w u z : Vec ι} (hv : v ≠ 0) (hw : w ≠ 0)
    (hn : ¬ ∃ t : ℝ, u = t • v ∧ z = t • w) :
    ∃ i j : ι, v i * z j ≠ u i * w j := by
  by_contra! he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  change v i ≠ 0 at hi
  change w j ≠ 0 at hj
  let t := u i / v i
  have hz (k : ι) : z k = t * w k := by
    dsimp [t]
    field_simp
    linarith [he i k]
  apply hn
  refine ⟨t, funext (fun k => ?_), funext hz⟩
  have hkj := he k j
  rw [hz j] at hkj
  change u k = t * v k
  apply mul_right_cancel₀ hj
  linear_combination -hkj

variable [DecidableEq ι]

/-- Two fixed orthogonal maps per entry of the matrix test. -/
def twist (i j : ι) (sign : Bool) (x : Vec ι) : Vec ι := fun k =>
  if sign = true ∧ k = i then -x (Equiv.swap i j k) else x (Equiv.swap i j k)

lemma twist_dot (i j : ι) (sign : Bool) (x y : Vec ι) :
    twist i j sign x ⬝ᵥ twist i j sign y = x ⬝ᵥ y := by
  unfold dotProduct
  convert Equiv.sum_comp (Equiv.swap i j) (fun k => x k * y k) using 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : sign = true ∧ k = i <;> simp [twist,h]

lemma twist_diff (i j : ι) (x y : Vec ι) :
    x ⬝ᵥ twist i j false y - x ⬝ᵥ twist i j true y = 2 * x i * y j := by
  rw [← dotProduct_sub]
  unfold dotProduct
  rw [Finset.sum_eq_single i]
  · simp [twist]
    ring
  · intro k _ hk
    simp [twist,hk]
  · simp

/-- One of a fixed finite family of charts covers every true incidence of distinct labels.
Only the first label's two coordinate projections are assumed nonzero; for actual real
projective null points they are both nonzero. -/
theorem exists_chart {v w u z : Vec ι} (hv : v ≠ 0) (hw : w ≠ 0)
    (hn : ¬ ∃ t : ℝ, u = t • v ∧ z = t • w)
    (hx : v ⬝ᵥ v = w ⬝ᵥ w) (hy : u ⬝ᵥ u = z ⬝ᵥ z) (hxy : v ⬝ᵥ u = w ⬝ᵥ z) :
    ∃ i j : ι, ∃ c : Bool, omega v (twist i j c w) u (twist i j c z) ≠ 0 ∧
      ∃ M, Simple M ∧ Test M v (twist i j c w) ∧ Test M u (twist i j c z) := by
  obtain ⟨i,j,h⟩ := exists_tensor_entry hv hw hn
  have ff := twist_diff i j v z
  have gg := twist_diff i j u w
  have ex : ∃ c, omega v (twist i j c w) u (twist i j c z) ≠ 0 := by
    by_contra! hz
    have h0 := hz false
    have h1 := hz true
    unfold omega at h0 h1
    apply h
    linarith
  obtain ⟨c,hc⟩ := ex
  exact ⟨i,j,c,hc,witness_of_omega (by simpa [twist_dot] using hx)
    (by simpa [twist_dot] using hy) (by simpa [twist_dot] using hxy) hc⟩

end
end Erdos1083.BareWitness
