import Submission.UpFilter
import Submission.UpAux

/-! The quantitative two-neighborhood transfer, reduced to its exponent-independent local
heavy-path lemma. -/
namespace E571.Up
noncomputable section
open Function Finset SimpleGraph
open scoped Classical

private theorem aux_dense {P : Pattern} {k K : ℕ} (hab : Abundant P k K (k+1)) :
    ∃ D d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      0 < Fintype.card V → d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → ¬ P.qgraph k ⊑ G →
      ∃ B : Pattern, Fintype.card B.V ≤ 2*K*d ∧ d^(k+3) ≤ D * Fintype.card V * B.graph.edgeFinset.card ∧ B.qgraph k ⊑ G := by
  obtain ⟨A,B,d₁,h⟩ := hab
  let J := (1+k*k)*(A+A*A)
  refine ⟨B*J,max d₁ 1,?_⟩; intro V _ G _ d hn hd hdeg hfree
  obtain ⟨s,c,hw,hl,hf,hden⟩ := h V G d hn (by omega) hdeg hfree
  haveI := Fintype.card_pos_iff.mp hn
  obtain ⟨⟨a,b⟩,_,hh⟩ := largest_fiber (s := s) (t := univ) (f := ends) (by simp) univ_nonempty
  let v := fib s ends (a,b)
  change s.card ≤ _ * v.card at hh
  simp only [card_univ,Fintype.card_prod] at hh
  have hv : v ⊆ s := fun _ hp => (mem_fib.mp hp).1
  have he p (hp : p ∈ v) := (mem_fib.mp hp).2
  obtain ⟨t,ht,hsize,hpair,hdis⟩ := pack_middle (hf.mono hv) he
  have hcnt : d^(k+3) ≤ B*J*Fintype.card V*t.card := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ hn
    calc Fintype.card V * d^(k+3) ≤ B * (Fintype.card V * Fintype.card V * (t.card * J)) := hden.trans (Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_left _ hsize)))
         _ = _ := by ring
  have hpos : t.Nonempty := by
    by_contra hp; simp [not_nonempty_iff_eq_empty.mp hp] at hcnt; omega
  obtain ⟨Q,hvQ,heQ,hQ⟩ := compressed t c hpos (fun p hp => hw _ (hv (ht hp))) (fun p hp => he _ (ht hp)) (hl.mono (ht.trans hv)) hpair hdis
  exact ⟨Q,hvQ.trans (by rw [mul_assoc]; have := (hdeg a).2; have := (hdeg b).2; omega),hcnt.trans (Nat.mul_le_mul_left _ heQ),hQ⟩

private theorem threshold (k K D d₀ : ℕ) (A y : ℝ) (hA : 0 < A) (hy₀ : 0 ≤ y) (hy : y < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d v e : ℕ), 0 < n → C*(n:ℝ)^(1/((k:ℝ)+2-y)) ≤ d →
      d₀ ≤ d ∧ (v ≤ 2*K*d → d^(k+3) ≤ D*n*e → A*(v:ℝ)^(1+y) < e) := by
  let s := (k:ℝ)+2-y
  have hs : 1 ≤ s := by dsimp [s]; have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one hs
  let F := A*(2*(K:ℝ))^(1+y)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let C := (d₀:ℝ) + 1 + (D+1:ℝ)*F
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg (show 0 ≤ (D:ℝ)+1 by positivity) hF, Nat.cast_nonneg (α := ℝ) d₀]
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC,?_⟩; intro n d v e hn hd
  change C*(n:ℝ)^(1/s) ≤ d at hd
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnz := Real.one_le_rpow hn' (show 0 ≤ 1/s by positivity)
  have hCd : C ≤ d := le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ C) hnz) hd
  have hdpos : 0 < (d:ℝ) := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hC) hCd
  refine ⟨?_,?_⟩
  · have hh : (d₀:ℝ) ≤ C := by dsimp [C]; nlinarith [mul_nonneg (show 0 ≤ (D:ℝ)+1 by positivity) hF]
    exact_mod_cast hh.trans hCd
  · intro hv he
    have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity : 0 ≤ C) (Real.rpow_nonneg (by positivity) _)) hd hs'.le
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),one_div_mul_cancel hs'.ne',Real.rpow_one] at hpow
    have hCs : C ≤ C^s := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hs
    have hbig : (D:ℝ)*F*(n:ℝ) < (d:ℝ)^s := by
      have hx : (D:ℝ)*F < C := by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) d₀]
      exact (mul_lt_mul_of_pos_right (hx.trans_le hCs) (by positivity)).trans_le hpow
    have he' : (d:ℝ)^(k+3) ≤ (D:ℝ)*n*e := by exact_mod_cast he
    have hv' : (v:ℝ) ≤ 2*(K:ℝ)*d := by exact_mod_cast hv
    have hpn : 0 ≤ 1+y := by linarith
    have hub : A*(v:ℝ)^(1+y) ≤ F*(d:ℝ)^(1+y) := by
      dsimp only [F]; rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hv' hpn) hA.le
    refine lt_of_le_of_lt hub ?_
    by_contra! hle
    have hz := mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hdpos (1+y))
    rw [← Real.rpow_add hdpos,show s+(1+y)=(k:ℝ)+3 by dsimp [s]; ring,← Nat.cast_ofNat (R := ℝ) (n := 3),← Nat.cast_add,Real.rpow_natCast] at hz
    have hh := mul_le_mul_of_nonneg_left hle (show 0 ≤ (D:ℝ)*n by positivity)
    linarith [show (D:ℝ)*n*(F*(d:ℝ)^(1+y)) = D*F*n*(d:ℝ)^(1+y) by ring]

/-- Only the local, proper-factor-flat heavy case is required as an input. -/
theorem force_of_heavy (P : Pattern) (k : ℕ) (y : ℝ) (hy₀ : 0 ≤ y) (hy : y < 1)
    (hu : CUpper P y) (HH : ∀ K, 1 ≤ K → ∀ j, 2 ≤ j → j ≤ k+1 → ∀ A B, Heavy P k j K A B) :
    RegularForcing (P.qgraph k) (1 / ((k:ℝ)+2-y)) := by
  intro K hK
  obtain ⟨D,d₀,haux⟩ := aux_dense (abundant_of_heavy (HH K hK))
  obtain ⟨A,hA,hup⟩ := hu
  obtain ⟨C,hC,hth⟩ := threshold k K D d₀ A y hA hy₀ hy
  refine ⟨C,hC,?_⟩; intro V _ G _ d hn hd hdeg
  by_contra hfree
  have hd₀ := (hth _ d 0 0 hn hd).1
  obtain ⟨B,hv,he,hq⟩ := haux V G d hn hd₀ hdeg hfree
  obtain ⟨f,h,hf⟩ := hup B.V B.graph B.side (fun {_ _} h => pat_col B h) ((hth _ d _ _ hn hd).2 hv he)
  exact hfree ((qmono P B k f h hf).trans hq)

theorem force_length_one (P : Pattern) (y : ℝ) (hy₀ : 0 ≤ y) (hy : y < 1) (hu : CUpper P y) :
    RegularForcing (P.qgraph 0) (1 / ((0:ℝ)+2-y)) := by simpa using force_of_heavy P 0 y hy₀ hy hu (by intros; omega)

end
end E571.Up
