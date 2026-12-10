import Submission.Proof.SeedAmplifyIteration
import Submission.Proof.SeedAmplifyPasses

/-! The rational two-scale induction. `MesoPack.packing` and `FewBad` are
applied afresh at the child's own density and size. No recursive hypothesis
says that every child pin is reconstructible. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

def rational (G : Menu) : Scheme := fun d T l S => ∀ p ∈ good G T d, Built G T S l p

theorem packed_dense {T : Table} {n k : ℕ} {a b B ξ : ℝ} {F : Finset Table}
    (P : T.Packs n k a b B ξ F) (hb : 0 < b) (hB : 0 < B) {U : Table} (hU : U ∈ F) : Dense U (b/B) := by
  intro p hp
  calc b/B*vol U ≤ b/B*(B*k) := mul_le_mul_of_nonneg_left (P.pins_le U hU) (by positivity)
       _ = b*k := by field_simp
       _ ≤ _ := P.deg_ge U hU p hp

theorem rational_scales (G : Menu) (few : FewBad G) : TwoScale (rational G) := by
  intro d hd
  obtain ⟨a,ha,b,hb,B,hB,k₀,pack⟩ := MesoPack.packing (d^2/128) (by positivity)
  let e := b/B
  let u := hitRate d a B
  have he : 0 < e := div_pos hb hB
  have hu : 0 < u := by dsimp [u,hitRate]; positivity
  obtain ⟨Np,parentBad⟩ := few d hd (d/32) (by positivity)
  obtain ⟨Nc,childBad⟩ := few e he (u/B) (by positivity)
  let K := k₀ + Np + ⌈(Nc:ℝ)/u⌉₊ + ⌈16/u⌉₊ + ⌈16/d⌉₊
  refine ⟨e,he,B,hB,childCost d a B,by dsimp [childCost,childRate]; positivity,
    refCost d a B,by dsimp [refCost,hitRate]; positivity,K,?_⟩
  intro T k l s hk hK half hs D ih
  have kn : k ≤ T.pins.card := half.trans (Nat.div_le_self ..)
  have hn : 0 < vol T := Nat.cast_pos.mpr (hk.trans_le kn)
  dsimp only [K] at hK
  have big {x : ℝ} (h : ⌈x⌉₊ ≤ k) : x ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have cu : (Nc:ℝ) ≤ u*k := by linarith only [(div_le_iff₀ hu).mp (big (show ⌈(Nc:ℝ)/u⌉₊ ≤ k by omega))]
  have ku : 16 ≤ u*k := by linarith only [(div_le_iff₀ hu).mp (big (show ⌈16/u⌉₊ ≤ k by omega))]
  have kn' : d*(k:ℝ) ≤ d*vol T := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kn) hd.le
  have kd : 16 ≤ d*vol T := by linarith only [(div_le_iff₀ hd).mp (big (show ⌈16/d⌉₊ ≤ k by omega)),kn']
  obtain ⟨F,P⟩ := pack T T.pins.card k le_rfl (by omega) half
  have homit (U : Table) (hU : U ∈ F) : ((U.pins \ good G U e).card : ℝ) ≤ u*k := by
    by_cases h : Nc ≤ U.pins.card
    · calc _ ≤ (u/B)*vol U := childBad U h (packed_dense P hb hB hU)
           _ ≤ (u/B)*(B*k) := mul_le_mul_of_nonneg_left (P.pins_le U hU) (by positivity)
           _ = _ := by field_simp
    · exact ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (Nat.cast_le.mpr (le_of_not_ge h))).trans cu
  have bad := parentBad T (by omega) D
  obtain ⟨S,hS,cs,h⟩ := parent_step hd ha hB hk hn D P (fun U => good G U e) homit ku kd
    (by linarith only [bad] : ((T.pins \ good G T d).card : ℝ) ≤ d*vol T/32) hs
    (fun U hU => ih U (P.pins_le U hU) (packed_dense P hb hB hU))
  exact ⟨S,hS,by simpa only [mul_div_assoc] using cs,h⟩

/-- Quantitative finite-power version: at exponent 1/(r+1) every ready pivot
is paid in at most 2r rounds. At this stage seeds may be any pins of T. -/
theorem good_powers (G : Menu) (few : FewBad G) (r : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ C ≥ (0:ℝ), ∀ (T : Table) (m : ℕ), 0 < m → T.pins.card ≤ m^(r+1) →
      Dense T d → Budget (rational G) d T (2*r) (C*m) :=
  iterate_scale _ (fun _ _ _ _ hp => .seed (mem_filter.mp hp).1) (rational_scales G few) r d hd

end
end SeedAmplify
