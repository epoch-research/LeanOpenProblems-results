import Submission.IPairExc

/-!
# Pairing the exceptional columns

Compression works at one short length, uniformly in the translated residue.
To obtain one family for all products `d`, take the union over the *image*
of `d ↦ len x d`, not over the products themselves. This costs at most a
factor `T^k` and gives the common list needed in the incidence argument.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Loc
open Real Finset Filter Zip Inc PairAux

/-- Combine the short lists while retaining the witness for every product. -/
private lemma collect_certificates {x P T : ℝ} {a₀ k : ℕ} {a : ℤ} {S : Finset ℕ}
    (H : ℝ) (g : Growth x T k) (hd : ∀ d ∈ S, PairInfo x P T a₀ k a d)
    (hc : ∀ m : ℕ, Admissible P T a₀ k m →
      ∃ F : Finset (Finset (ℕ × ℕ)), (F.card:ℝ) ≤ exp (T^15) ∧
        (∀ D ∈ F, (D.card:ℝ) ≤ P*H) ∧
        ∀ u : ℤ, P/T ≤ (((block P).filter (bad a₀ T m u)).card:ℝ) →
          ∃ D ∈ F, P/H ≤ ((certHits P D u).card:ℝ)) :
    ∃ F : Finset (Finset (ℕ × ℕ)), (F.card:ℝ) ≤ J x ∧
      (∀ D ∈ F, (D.card:ℝ) ≤ P*H) ∧
      ∀ d ∈ S, ∃ D ∈ F, P/H ≤ ((certHits P D (shift a d)).card:ℝ) := by
  let U := S.image (len x)
  have hU : ∀ m ∈ U, Admissible P T a₀ k m := by
    intro m hm
    obtain ⟨d, hdS, rfl⟩ := mem_image.mp hm
    exact (hd d hdS).valid
  have hcard : (U.card:ℝ) ≤ T^k := by
    have hsub : U ⊆ seg (T^k) := fun m hm ↦ (hU m hm).mem
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [ColAux.card_seg]
    have hT : 0 < T := by linarith only [g.hT]
    exact Nat.floor_le (by positivity)
  choose! F hF hD hhit using fun m (hm : m ∈ U) ↦ hc m (hU m hm)
  refine ⟨U.biUnion F, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ U, exp (T^15) := sum_le_sum hF
      _ = (U.card:ℝ) * exp (T^15) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ T^k * exp (T^15) := mul_le_mul_of_nonneg_right hcard (exp_nonneg _)
      _ ≤ J x := g.hbudget
  · intro D hDU
    obtain ⟨m, hm, hDm⟩ := mem_biUnion.mp hDU
    exact hD m hm D hDm
  · intro d hdS
    have hm : len x d ∈ U := mem_image_of_mem _ hdS
    obtain ⟨D, hDm, hh⟩ := hhit _ hm (shift a d) (hd d hdS).count
    exact ⟨D, mem_biUnion.mpr ⟨_, hm, hDm⟩, hh⟩

/-- Exceptional pairs are covered, up to the prescribed error, by a short
list of rational centres. The parameters of compression are fixed in the
order `a₀,c₀`, then `b = ⌊B⌋₊`, and finally `T = scale x`. -/
theorem paired (hc : E970.Zip.Compression) (hi : E970.Inc.Alignment) : Paired := by
  intro A C hA hC
  obtain ⟨a₀, ha₀⟩ := exists_nat_ge (1000*A)
  obtain ⟨c₀, hc₀⟩ := exists_nat_ge (1000*C)
  have ha10 : 10 ≤ a₀ := by
    exact_mod_cast (show (10:ℝ) ≤ a₀ by linarith only [ha₀, hA])
  have hc1 : 1 ≤ c₀ := by
    exact_mod_cast (show (1:ℝ) ≤ c₀ by linarith only [hc₀, hC])
  have hf : Tendsto (fun B : ℝ ↦ ⌊B⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [eventually_ge_atTop (200:ℝ), hf.eventually (eventually_ge_atTop (a₀+1)),
    hf.eventually (hc a₀ c₀ ha10 hc1)] with B hB hab hcb
  let b := ⌊B⌋₊
  have hb₀ : 200 ≤ b := Nat.le_floor (by exact_mod_cast hB)
  have hb : (b:ℝ) ≤ B := Nat.floor_le (by linarith only [hB])
  have hB' : B ≤ 2*(b:ℝ) := by linarith only [hB, Nat.lt_floor_add_one B]
  filter_upwards [growth (c₀*b), tendsto_scale.eventually hcb] with x gx hcx
  intro R S P hr a
  have w := prepare gx hC hc₀ hb₀ hab hb hB' hr
  have hd := pair_info w hA ha₀ a
  -- Compression gives one family for each admissible length, not a
  -- different family for each shift. The union fits in the budget `J x`.
  obtain ⟨F, hF, hD, hh⟩ := collect_certificates (scale x ^ (b/100)) gx hd
    (fun m hm ↦ hcx P m w.win.hP w.hTP hm.long (mem_seg.mp hm.mem).2 hm.root)
  exact hi x (J x) P (scale x ^ (b/100)) gx.hJ gx.hX w.hH w.hHJ w.hPH a
    (pairs A x R S P a) (fun d h ↦ (hd d h).member) F hF hD hh

end E970.Loc
