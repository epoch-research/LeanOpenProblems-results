import FormalConjecturesUtil
/-! Fixed-fiber caps for a state chosen separately at each neighboring cell. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Finset

/-- Generic row cap. `U` and `V` need not be finite. Parallel representations (distinct indices
of `T` with the same endpoints and tags) are counted with their full multiplicity. -/
theorem row_card_cap_of_columns {E X Y U V : Type*} [DecidableEq X] [DecidableEq Y]
    [DecidableEq U] [DecidableEq V] (T : Finset E) (L : E → X) (R : E → Y)
    (ta : E → U) (tb : E → V) (h : X) (u : Option U) (y : Y → Option V) {D : ℕ}
    (hcols : ((T.filter fun e => L e = h).image R).card ≤ 2)
    (hker : ∀ g a b, (T.filter fun e => L e=h ∧ R e=g ∧ ta e=a ∧ tb e=b).card ≤ D) :
    (T.filter fun e => L e=h ∧ some (ta e)=u ∧ y (R e)=some (tb e)).card ≤ 2*D := by
  classical
  cases u with
  | none => simp
  | some u =>
    let B := T.filter (fun e => L e=h ∧ some (ta e)=some u ∧ y (R e)=some (tb e))
    let G := (T.filter (fun e => L e=h)).image R
    have hmem {e} (he : e ∈ B) : e ∈ T ∧ L e=h ∧ ta e=u ∧ y (R e)=some (tb e) := by
      simpa [B] using he
    have hRG : ∀ e ∈ B, R e ∈ G := fun e he =>
      mem_image_of_mem R (mem_filter.mpr ⟨(hmem he).1,(hmem he).2.1⟩)
    have heq := sum_card_fiberwise_eq_card_filter B G R
    rw [filter_true_of_mem hRG] at heq
    have hD (g : Y) : (B.filter fun e => R e=g).card ≤ D := by
      cases hy : y g with
      | none =>
        have hz : B.filter (fun e => R e=g) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro e he h
          have := (hmem he).2.2.2
          simp [h,hy] at this
        simp [hz]
      | some v =>
        apply (card_le_card ?_).trans (hker g u v)
        intro e he
        obtain ⟨he,hg⟩ := mem_filter.mp he
        obtain ⟨he,hl,hu,hv⟩ := hmem he
        rw [hg,hy,Option.some_inj] at hv
        exact mem_filter.mpr ⟨he,hl,hg,hu,hv.symm⟩
    change B.card ≤ _
    rw [← heq]
    calc
      _ ≤ ∑ _g ∈ G, D := sum_le_sum (fun g _ => hD g)
      _ ≤ _ := by simpa [G] using Nat.mul_le_mul_right D hcols

/-- The concrete two-stage bound for natural-number cells, assuming all representations
in `T` have target `n`. `ta`, `tb` can be the stage-specific state demands. -/
theorem row_card_cap {U V : Type*} [DecidableEq U] [DecidableEq V]
    (T : Finset (ℕ × ℕ)) (ta : ℕ → U) (tb : ℕ → V)
    {n M N D : ℕ} (hM : 0 < M) (hMN : M ≤ N) (hs : ∀ q ∈ T, q.1+q.2=n)
    (h : ℕ) (u : Option U) (y : ℕ → Option V)
    (hker : ∀ g a b, (T.filter fun q => q.1/M=h ∧ q.2/N=g ∧ ta q.1=a ∧ tb q.2=b).card ≤ D) :
    (T.filter fun q => q.1/M=h ∧ some (ta q.1)=u ∧ y (q.2/N)=some (tb q.2)).card ≤ 2*D := by
  apply row_card_cap_of_columns T (fun q => q.1/M) (fun q => q.2/N) (fun q => ta q.1)
    (fun q => tb q.2) h u y _ hker
  let j := (n-h*M)/N
  have hN : 0 < N := hM.trans_le hMN
  have hsub : ((T.filter (fun q => q.1 / M = h)).image (fun q => q.2 / N)) ⊆ Icc (j-1) j := by
    intro k hk
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    obtain ⟨hq,hqh⟩ := mem_filter.mp hq
    have hab := hs q hq
    have hlo : h*M ≤ q.1 := by rw [← hqh]; exact Nat.div_mul_le_self _ _
    have hhi : q.1 < h*M+M := by
      rw [← Nat.succ_mul, ← hqh, mul_comm]; exact Nat.lt_mul_div_succ _ hM
    have hl : n-h*M ≤ q.2+N := by omega
    have ht : q.2 ≤ n-h*M := by omega
    have H := Nat.div_le_div_right (c:=N) hl
    rw [Nat.add_div_right _ hN] at H
    exact mem_Icc.mpr ⟨Nat.sub_le_of_le_add H, Nat.div_le_div_right ht⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

end E66
