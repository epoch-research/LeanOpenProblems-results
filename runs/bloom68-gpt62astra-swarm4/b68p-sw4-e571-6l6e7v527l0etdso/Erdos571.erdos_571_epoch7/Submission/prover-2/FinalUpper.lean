import Submission.TemplateIteration
import Submission.LightStep
import Submission.Regularize
import Submission.UniformUpper
import Submission.TransferNums

/-! # The two-apex subdivision transfers the extremal upper bound

If the old increment is `d`, the trace graph has at most `O(δ^(1+d))` edges.
Its routing in a host with minimum degree `δ` forces the degree bound
`δ^(k+1-d) = O(n)`. The almost-regular induced subgraph lemma then applies to
the ordinary extremal number without assumptions on the input graph's degrees.
-/
namespace E571.Template
open Filter SimpleGraph Asymptotics

theorem powerUpper_transfer (F : Template) (k : ℕ) (hk : 0 < k) (t : ℕ) (_ht : 0 < t)
    (hF : F.PowerUpper t) : (F.step k hk).PowerUpper t := by
  classical
  let d := (F.offset : ℝ)
  let τ := 1 / ((k:ℝ)+1-d)
  have hd : 0 ≤ d := by dsimp [d]; exact_mod_cast F.offset_nonneg
  have hd' : d < 1 := by dsimp [d]; exact_mod_cast F.offset_lt_one
  have hden : 1 < (k:ℝ)+1-d := by linarith [show 1 ≤ (k:ℝ) by exact_mod_cast hk]
  have hτ : 0 < τ := div_pos zero_lt_one (zero_lt_one.trans hden)
  have hτ' : τ < 1 := (div_lt_one₀ (zero_lt_one.trans hden)).mpr hden
  have hoff : (((F.step k hk).offset : ℚ) : ℝ) = τ := by
    rw [step_offset]; push_cast; rfl
  have hexp : 0 ≤ 1+d := by linarith
  obtain ⟨C,hC,hbound⟩ := uniform_extremal_upper (F.power t) hexp hF
  obtain ⟨K,hK,hreg⟩ := regularize τ hτ hτ'
  let m := Fintype.card (F.PVertex t)
  obtain ⟨L,A,hA,hlight⟩ := light_step_count k m K hk hK
  let R := (A:ℝ)*C*(2*(K:ℝ))^(1+d)
  have hR : 0 < R := by dsimp [R]; positivity
  let c := 1 + (L:ℝ) + R^τ
  have hc : 1 ≤ c := by dsimp [c]; linarith [Real.rpow_nonneg hR.le τ, Nat.cast_nonneg (α:=ℝ) L]
  have hc' : R^τ < c := by dsimp [c]; linarith [Nat.cast_nonneg (α:=ℝ) L]
  obtain ⟨C',hC',hreg⟩ := hreg c hc
  unfold PowerUpper
  rw [hoff]
  apply isBigO_iff.mpr
  refine ⟨C', Eventually.of_forall fun n => ?_⟩
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg _ (by positivity)]
  intro G _ hfree
  by_contra! he
  have he' : C' * (Fintype.card (Fin n):ℝ)^(1+τ) < (G.edgeFinset.card:ℝ) := by simpa using he
  obtain ⟨s,hs,δ,hδ,hdeg⟩ := hreg (Fin n) G he'
  let H := G.induce (s : Set (Fin n))
  haveI : Nonempty ↥s := hs.to_subtype
  have hno : ((F.step k hk).power t).Free H := fun h => hfree (h.trans ⟨Copy.induce G _⟩)
  have hpos : 0 < δ := regularize.degree_floor (D₀:=1) hs hτ.le (by simpa using hc) hδ
  have hL : L ≤ δ := regularize.degree_floor hs hτ.le (by dsimp [c]; linarith [Real.rpow_nonneg hR.le τ]) hδ
  obtain ⟨S,T,B,hS,hT,⟨hr⟩,hl⟩ := hlight H δ hL hdeg (fun ⟨r⟩ => hno (F.routed_complete hk (by rfl : Fintype.card (F.PVertex t) ≤ m) r))
  have hb : (F.power t).Free (bipGraph B) := fun h => hno (F.routed_step_all hk hr h)
  let N := Fintype.card ↥s
  let e := Fintype.card {z : ↥S × ↥T // B z.1 z.2}
  have hl' : (δ:ℝ)^(k+2) ≤ (A:ℝ)*N*e := by exact_mod_cast hl
  have hn : Fintype.card (↥S ⊕ ↥T) ≤ 2*K*δ := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    calc S.card + T.card ≤ K*δ + K*δ := Nat.add_le_add hS hT
      _ = _ := by ring
  have heb : e ≤ extremalNumber (Fintype.card (↥S ⊕ ↥T)) (F.power t) := by
    change Fintype.card (BEdge B) ≤ _
    rw [← bipGraph_card_edgeFinset B]
    exact card_edgeFinset_le_extremalNumber hb
  have hnr : (Fintype.card (↥S ⊕ ↥T) : ℝ) ≤ 2*K*δ := by exact_mod_cast hn
  have heR : (e:ℝ) ≤ C * (2*K*δ : ℝ)^(1+d) := by
    apply (le_trans (by exact_mod_cast heb) (hbound _)).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnr hexp) hC.le
  have hmain : (δ:ℝ)^(k+2) ≤ R*N*(δ:ℝ)^(1+d) := by
    apply hl'.trans (le_trans (mul_le_mul_of_nonneg_left heR (by positivity)) _)
    rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2*K) (by positivity)]
    dsimp [R]; ring_nf; rfl
  have hu := deg_rpow_bound hpos (Fintype.card_pos (α:=↥s)) hk hd hd' hR hmain
  change (δ:ℝ) ≤ R^τ * (N:ℝ)^τ at hu
  have hNs : N = s.card := Fintype.card_coe s
  rw [hNs] at hu
  exact not_le_of_gt (mul_lt_mul_of_pos_right hc' (Real.rpow_pos_of_pos (by exact_mod_cast hs.card_pos) τ)) (hδ.trans hu)
end E571.Template
