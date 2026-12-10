import Submission.TemplateIteration
import Submission.Regularize
import Submission.LightStep
import Submission.TransferNums
import Submission.UniformUpper

/-! # The two-apex subdivision upper transfer -/

namespace E571.Template
open SimpleGraph Asymptotics Filter Finset

/-- The old power-free trace on at most `2Kδ` vertices limits the minimum degree of the
almost regular host. The loss in the exponent is exactly the change in template offset. -/
theorem powerUpper_transfer (F : Template) (k : ℕ) (hk : 0<k) (t : ℕ) (ht : 0<t)
    (hold : F.PowerUpper t) : (F.step k hk).PowerUpper t := by
  classical
  let d : ℝ := F.offset
  let τ := 1 / ((k : ℝ) + 1 - d)
  have hd : 0≤d := by dsimp [d]; exact_mod_cast F.offset_nonneg
  have hd' : d<1 := by dsimp [d]; exact_mod_cast F.offset_lt_one
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hden : 1 < (k:ℝ)+1-d := by linarith
  have hτ : 0 < τ := one_div_pos.mpr (by linarith)
  have hτ' : τ < 1 := (div_lt_one₀ (by linarith : 0 < (k:ℝ)+1-d)).mpr hden
  have hcast : ((F.step k hk).offset : ℝ) = τ := by
    rw [F.step_offset]
    push_cast
    rfl
  have hsig : 0 ≤ 1+d := by linarith
  obtain ⟨C₀, hC₀, hOld⟩ := uniform_extremal_upper (F.power t) hsig hold
  obtain ⟨K,hK,hreg⟩ := regularize.{0} τ hτ hτ'
  let m := Fintype.card (F.PVertex t)
  obtain ⟨L,A,hA,hlight⟩ := light_step_count k m K hk hK
  let M : ℝ := (A:ℝ) * C₀ * (2*K : ℝ) ^ (1+d)
  have hM : 0 < M := by dsimp [M]; positivity
  let c : ℝ := L + 1 + M^τ
  have hMt : 0 < M^τ := Real.rpow_pos_of_pos hM _
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hcL : (L:ℝ) ≤ c := by dsimp [c]; linarith
  have hc : M^τ < c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) L]
  obtain ⟨C, hC, hgraph⟩ := hreg c hc1
  unfold PowerUpper
  rw [hcast]
  apply IsBigO.of_bound C
  refine Eventually.of_forall fun n => ?_
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg _ (by positivity)]
  intro G _ hfree
  by_contra! hbig
  obtain ⟨s, hs, δ, hmin, hdeg⟩ := hgraph _ G hbig
  have : Nonempty (s : Set (Fin n)) := hs.to_subtype
  let g := G.induce (s:Set (Fin n))
  have hf : ((F.step k hk).power t).Free g := by
    intro hin
    exact hfree (hin.trans ⟨Copy.induce G (s : Set _)⟩)
  have hnor : ¬ Nonempty (Routed g k (fun (_ _ : Fin m) => True)) := fun ⟨r⟩ =>
    hf (F.routed_complete hk (t := t) (by rfl) r)
  have hfloor := regularize.degree_floor hs hτ.le hcL hmin
  obtain ⟨S,T,B,hS,hT,⟨r⟩,he⟩ := hlight g δ hfloor hdeg hnor
  have hb : (F.power t).Free (bipGraph B) := fun h => hf (F.routed_step hk ht r h)
  let E := Fintype.card {z : ↥S × ↥T // B z.1 z.2}
  have hext : E ≤ extremalNumber (S.card + T.card) (F.power t) := by
    simpa only [Fintype.card_sum, Fintype.card_coe, bipGraph_card_edgeFinset] using
      card_edgeFinset_le_extremalNumber hb
  have hsum : (S.card:ℝ)+T.card ≤ (2*K:ℝ)*δ := by
    exact_mod_cast (show S.card+T.card ≤ 2*K*δ from by rw [two_mul, add_mul]; omega)
  have hE : (E:ℝ) ≤ C₀ * (2*K:ℝ)^(1+d) * (δ:ℝ)^(1+d) := by
    calc (E:ℝ) ≤ (extremalNumber (S.card + T.card) (F.power t) : ℝ) := by exact_mod_cast hext
         _ ≤ C₀*((S.card+T.card:ℕ):ℝ)^(1+d) := hOld _
         _ ≤ C₀*((2*K:ℝ)*δ)^(1+d) := by
           push_cast
           exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsum hsig) hC₀.le
         _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have hreal : (δ:ℝ)^(k+2) ≤ (A:ℝ) * (s.card:ℝ) * E  := by
    exact_mod_cast (show δ^(k+2) ≤ A * s.card * E by simpa [E] using he)
  have hbnd : (δ:ℝ)^(k+2) ≤ M * s.card * (δ:ℝ)^(1+d) := by
    refine hreal.trans ?_
    calc (A:ℝ)*s.card*E ≤ (A:ℝ)*s.card*(C₀*(2*K:ℝ)^(1+d)*(δ:ℝ)^(1+d)) :=
           mul_le_mul_of_nonneg_left hE (by positivity)
         _ = _ := by dsimp [M]; ring
  have hδ : 0<δ := regularize.degree_floor hs hτ.le (D₀ := 1) (by simpa using hc1) hmin
  have hbnd' := deg_rpow_bound hδ hs.card_pos hk hd hd' hM hbnd
  exact (not_lt_of_ge (hmin.trans hbnd')) (mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos (by exact_mod_cast hs.card_pos) τ))

end E571.Template
