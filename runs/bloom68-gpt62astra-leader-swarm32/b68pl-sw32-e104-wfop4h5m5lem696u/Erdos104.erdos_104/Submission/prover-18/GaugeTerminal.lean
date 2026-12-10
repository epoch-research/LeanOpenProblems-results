import Submission.LiteralHeight
import Submission.GaugeRow
import Submission.PairedFront

/-! # Absolute finite carrier quota for an actual gauged row of a curve model -/
namespace Erdos104.GaugeTerminal
open GainDerivative HeightEndpoint SectionRectangle RowCarrier UniformHeight
universe u

/-- The finite numerical field endpoint, directly on the row produced by the all-place gauge
stage. The *same* cutoff controls requested residual accuracy, minimum roster size, and
reciprocal density of supported original pairs. -/
theorem produce (d R : ℕ) (hd : 0 < d) : ∃ m : ℕ, 0 < m ∧
    ∀ {F I : Type u} [Field F] [CharZero F] [Fintype I] {z w : I → F} {h : F → ℤ} {H : ℤ},
      (r : GaugeRow z w h d m R H) → HeightCut.Rules h → Function.Injective z →
      Function.Injective w → m ≤ Fintype.card I →
      ∃ c : Fin 4 → F, c≠0 ∧ (Fintype.card I)^2 ≤ m*(PairedFront.hits r.pairs z w c).card := by
  classical
  obtain ⟨m,hm,f⟩ := LiteralHeight.finite_threshold.{u} (G:=ℤ) d R hd
  refine ⟨m,hm,?_⟩
  intro F I _ _ _ z w h H r rh hz hw width
  let γ (i : I) : F := r.gamma i
  let p (i : I) : Site F := ⟨z i,w i,γ i⟩
  let tr (a b : I) : F := if h : (a,b) ∈ r.pairs then (r.ratio ⟨_,h⟩ : F)/(γ a/γ b) else 1
  let E (a b : I) : Prop := (a,b) ∈ r.pairs
  have hpairs : pairs E Finset.univ Finset.univ = r.pairs := by ext e; simp [E]
  let s : Chart ℤ := ⟨I,I,F,Finset.univ,Finset.univ,p,p,E,tr,H,h,rh⟩
  have pos : 0 < (Fintype.card I)^2 := pow_pos (hm.trans_le width) _
  obtain ⟨ab,hab⟩ : r.pairs.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le r.dense))
  have hnH := (mul_nonneg (Int.natCast_nonneg m) (rh.nonneg _)).trans (r.low ⟨ab,hab⟩)
  have sep (j : Fin 5) (_ : j ∈ ({0,1} : Finset (Fin 5))) : Set.InjOn (fun i ↦ tag j (p i)) (Finset.univ : Finset I) := by
    by_cases hj : j=0
    · simpa [p,tag,hj] using hz.injOn (s:=((Finset.univ : Finset I) : Set I))
    · simpa [p,tag,hj] using hw.injOn (s:=((Finset.univ : Finset I) : Set I))
  have OK : Ready s d R m := by
    refine ⟨by simpa [s] using width,by simpa [s] using width,sep,sep,?_,hnH,?_,?_,?_⟩
    · simpa [s,hpairs,pow_two] using r.dense
    · intro i _ j _ hij
      change (i,j) ∈ r.pairs at hij
      let a := (⟨(i,j),hij⟩ : r.pairs)
      have hγ : γ i/γ j ≠ 0 := div_ne_zero (r.gamma i).ne_zero (r.gamma j).ne_zero
      have ht : tr i j = (r.ratio a : F)/(γ i/γ j) := by simp only [tr,dif_pos hij,a]
      have he : (γ i/γ j)*(tr i j) = r.ratio a := by rw [ht,mul_div_cancel₀ _ hγ]
      exact ⟨(r.gamma i).ne_zero, (r.gamma j).ne_zero, by change tr i j ≠ 0; rw [ht]; exact div_ne_zero (r.ratio a).ne_zero hγ,
        by change (z i-z j)*(w i-w j) = 2-γ i/γ j*tr i j-(γ i/γ j*tr i j)⁻¹; rw [he]; exact r.law a⟩
    · intro i _ j _ hij
      change H < R • h ((z i-z j)*(w i-w j))
      rw [nsmul_eq_mul]; exact r.high ⟨(i,j),hij⟩
    · intro i _ j _ hij
      change m • h (tr i j) ≤ H
      simpa only [tr,dif_pos (show (i,j) ∈ r.pairs from hij),nsmul_eq_mul] using r.low ⟨(i,j),hij⟩
  obtain ⟨c,hc,hh⟩ := f s OK
  refine ⟨c,hc,?_⟩
  have l : load s c = (PairedFront.hits r.pairs z w c).card := by
    apply congrArg Finset.card
    ext e; simp [s,hpairs,p,PairedFront.hits,PairedFront.quad,ExactCarrier.quad]
    symm; apply @Finset.mem_filter
  rw [l] at hh
  simpa only [s,Finset.card_univ,pow_two] using hh

end Erdos104.GaugeTerminal
