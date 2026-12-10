import Submission.ShadowTraceAPI

/-! Finite union bounds on sets of block labels. -/
namespace Shadow713.Trace.Repeat
open Finset Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)

variable {T} in
@[simp] theorem mem_pool {b : B} {s : Finset P} : b ∈ T.pool s ↔ s ⊆ T.block b := by
  simp [Trace.pool]

theorem pool_anti {s t : Finset P} (h : s ⊆ t) : T.pool t ⊆ T.pool s :=
  fun _ hb ↦ mem_pool.mpr (h.trans (mem_pool.mp hb))

def misses (U : Finset B) (x : P) : Finset B := U.filter fun b ↦ x ∉ T.block b

/-- In any subpool of the pair pool, a forced third point misses at most
`2 δ k` labels. Only an upper cap on the pair pool is needed. -/
theorem misses_le {k δ : ℝ} (h : T.AtScale k δ) {U : Finset B} {a b x : P}
    (hab : a ≠ b) (hu : U ⊆ T.pool {a,b}) (hh : (1-δ)*k ≤ (T.mult {a,b,x} : ℝ)) :
    ((misses T U x).card : ℝ) ≤ 2*δ*k := by
  have hsub : T.pool {a,b,x} ⊆ T.pool {a,b} := pool_anti T (by simp)
  have hm : misses T U x ⊆ T.pool {a,b} \ T.pool {a,b,x} := by
    intro l hl; obtain ⟨hl,hx⟩ := mem_filter.mp hl
    exact mem_sdiff.mpr ⟨hu hl,fun h' ↦ hx (mem_pool.mp h' (by simp))⟩
  have hc := (Nat.add_le_add_right (card_le_card hm) (T.pool {a,b,x}).card).trans_eq
    (card_sdiff_add_card_eq_card hsub)
  have hc' : ((misses T U x).card : ℝ) + T.mult {a,b,x} ≤ T.mult {a,b} := by
    unfold Trace.mult; exact_mod_cast hc
  linarith only [hc',hh,h.pair_cap a b hab]

/-- A label of `U` missing the target must miss one of the indicated points.
The cost is linear in their number. -/
theorem pool_lower {U : Finset B} {s e : Finset P} {c : ℝ}
    (hc : ∀ x ∈ e, ((misses T U x).card : ℝ) ≤ c)
    (hs : ∀ l ∈ U, (∀ x ∈ e, x ∈ T.block l) → s ⊆ T.block l) :
    (U.card : ℝ) - (e.card : ℝ)*c ≤ T.mult s := by
  have hsub : U \ T.pool s ⊆ e.biUnion (misses T U) := by
    intro l hl; obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
    by_contra hm
    exact hn (mem_pool.mpr (hs l hl (fun x hx ↦ by
      by_contra hnot; exact hm (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hl,hnot⟩⟩))))
  have hh : (U \ T.pool s).card ≤ ∑ x ∈ e, (misses T U x).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hh' : ((U \ T.pool s).card : ℝ) ≤ ∑ x ∈ e, ((misses T U x).card : ℝ) := by exact_mod_cast hh
  have hsum := sum_le_sum hc
  have hu : (U.card : ℝ) ≤ (U \ T.pool s).card + (T.mult s : ℝ) := by
    unfold Trace.mult; exact_mod_cast (card_le_card_sdiff_add_card (s := U) (t := T.pool s))
  simp only [sum_const,nsmul_eq_mul] at hsum
  linarith

end
end Shadow713.Trace.Repeat
