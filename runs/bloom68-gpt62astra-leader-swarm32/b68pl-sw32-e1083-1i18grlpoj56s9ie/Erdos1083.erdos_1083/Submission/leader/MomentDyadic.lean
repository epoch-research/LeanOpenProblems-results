import FormalConjecturesUtil

/-! Converting a weak quadratic bound at all richnesses into the corresponding
quadratic energy of a finite family. The threshold need not be a power of two. -/
namespace Erdos1083.MomentDyadic
open Finset
open scoped BigOperators

/-- Use a common floor-log bin but only request a weak bound at the larger of the threshold
and the bin's left endpoint, so that no estimate below the threshold is needed. -/
theorem sum_sq_le {γ : Type*} (G : Finset γ) (w : γ → ℕ) (n : ℕ) (t M : ℝ)
    (ht : 0 < t) (hM : 0 ≤ M) (hw : ∀ g ∈ G, w g ≤ n)
    (hweak : ∀ S ⊆ G, ∀ r : ℝ, t ≤ r → r ≤ n → (∀ g ∈ S, r ≤ (w g:ℝ)) →
      (S.card:ℝ)*r^2 ≤ M) :
    (∑ g ∈ G with t ≤ (w g:ℝ), (w g:ℝ)^2) ≤ (n.log2+1:ℝ)*(4*M) := by
  classical
  let S := G.filter fun g => t ≤ (w g:ℝ)
  let f (g : γ) := (w g).log2
  let J := range (n.log2+1)
  have hpos (g) (hg : g ∈ S) : 0 < w g := by
    have h := ht.trans_le (mem_filter.mp hg).2
    exact_mod_cast h
  have him : ∀ g ∈ S, f g ∈ J := by
    intro g hg
    have hg0 := hpos g hg
    have hgn := hw _ (mem_filter.mp hg).1
    have hpow := Nat.log2_self_le hg0.ne'
    have := (Nat.le_log2 (show n ≠ 0 by omega)).mpr (hpow.trans hgn)
    exact mem_range.mpr (Nat.lt_succ_of_le this)
  have hb (i : ℕ) (_hi : i ∈ J) : (∑ g ∈ S with f g = i, (w g:ℝ)^2) ≤ 4*M := by
    let U := S.filter fun g => f g = i
    change (∑ g ∈ U, _) ≤ _
    by_cases hU : U.Nonempty
    · let r := max t ((2:ℝ)^i)
      have hr (g) (hg : g ∈ U) : r ≤ (w g:ℝ) := by
        obtain ⟨hg',hi'⟩ := mem_filter.mp hg
        apply max_le (mem_filter.mp hg').2
        simpa only [←hi',f,Nat.cast_pow,Nat.cast_ofNat] using
          (show ((2^(w g).log2 : ℕ):ℝ) ≤ w g by exact_mod_cast Nat.log2_self_le (hpos _ hg').ne')
      have hhi (g) (hg : g ∈ U) : (w g:ℝ) ≤ 2*r := by
        obtain ⟨_,hi'⟩ := mem_filter.mp hg
        have hp : (w g:ℝ) < 2*((2:ℝ)^i) := by
          rw [←hi', mul_comm (2:ℝ),←pow_succ]
          exact_mod_cast (Nat.lt_log2_self (n:=w g))
        linarith [le_max_right t ((2:ℝ)^i)]
      obtain ⟨g₀,h₀⟩ := hU
      have hsub : U ⊆ G := (filter_subset ..).trans (filter_subset ..)
      have hrn := (hr _ h₀).trans (by exact_mod_cast hw _ (hsub h₀) : (w g₀:ℝ) ≤ n)
      have hbound := hweak U hsub r (le_max_left ..) hrn hr
      calc _ ≤ ∑ _ ∈ U, (2*r)^2 := sum_le_sum (fun g hg => by
              apply pow_le_pow_left₀ (by positivity) (hhi _ hg))
           _ = 4*((U.card:ℝ)*r^2) := by simp; ring
           _ ≤ _ := by linarith
    · rw [not_nonempty_iff_eq_empty.mp hU]; simp [hM]
  change (∑ g ∈ S, _) ≤ _
  calc
    _ = ∑ i ∈ J, ∑ g ∈ S with f g = i,(w g:ℝ)^2 := (sum_fiberwise_of_maps_to him _).symm
    _ ≤ ∑ _ ∈ J,4*M := sum_le_sum hb
    _ = _ := by simp [J]

end Erdos1083.MomentDyadic
