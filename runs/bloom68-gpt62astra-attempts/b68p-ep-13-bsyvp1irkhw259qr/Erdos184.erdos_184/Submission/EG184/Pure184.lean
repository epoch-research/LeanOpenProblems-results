import Submission.EG184.Targets184
import Submission.EG184.DegreeBank184
import Submission.EG184.Pure184Router
import Submission.EG184.Pure184Numbers
import Submission.EG184.Pure184Batch
import Submission.EG184.Pure184Realize

/-! Linear finishing on a graph of minimum degree at least `n^.999/4`, on
its own vertex count. The nonbank reduction is charged only once. -/
open SimpleGraph
open scoped Classical
namespace EG184Work
namespace Pure184

variable {V : Type*} [Fintype V]

/-- Finish the sparse ordinary remainder together with (only) its reserved
bank. No assertion that deletion lowers `cost` is used. -/
theorem finish_bank (R F : SimpleGraph V) (sep : Disjoint R.edgeSet F.edgeSet) {C : ℕ}
    (cheap : ∀ J ≤ R, cost J ≤ C * Fintype.card V)
    (hn : (2^100)^100 ≤ Fintype.card V)
    (hd : (Fintype.card V : ℝ)^(989/1000:ℝ)/8 ≤ R.minDegree)
    (hm : (F.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ)^(13/10:ℝ)) :
    cost (F ⊔ R) ≤ (12+C) * Fintype.card V := by
  classical
  let n := Fintype.card V
  obtain ⟨x,hx,hlo,hhi⟩ := power_scale hn
  have h100 : 100 ≤ x := (by decide : 100 ≤ 2^100).trans hx
  have pos (k : ℕ) : 0 < x^k := by positivity
  have hdegree := scale_degree (by omega : 8 ≤ x) hlo hd
  have hedge := scale_edges (by omega : 1 ≤ x) hhi hm
  obtain ⟨hsep,hcount,hlen⟩ := scale_separator h100 hhi
  obtain ⟨g,f,hg,route⟩ := full_partition R (pos 97) hdegree hsep
  have hg' := hg.trans hcount
  obtain ⟨hdeg,hbud,hquot,hhot,hcross,hpal⟩ := batch_budgets h100 hlo hg' hedge (hot_count F (x^84))
  obtain ⟨N,P,E,L,hfit,hpair,hsub,hcover,hN,hL⟩ := make_patterns F f (x^84) (x^68) (pos 68)
  obtain ⟨a⟩ := route_batch R F P f E hfit hpair hsub (fun c ↦ (route c).mono_length hlen) (pos 84) hdeg hbud
  have paid := paid_batch R F sep P f E L hfit hpair hsub hcover a cheap
  rw [Fintype.card_fin] at paid
  change N ≤ _ + nPal n g (x^84) at hN
  change L.card ≤ _ + 2*nPal n g (x^84) at hL
  change nPal n g (x^84) ≤ 3*n at hpal
  rw [Nat.add_mul]; dsimp only [n] at *; omega

end Pure184

/-- Unconditional, absolute linear bound at the literal pure-finisher interface. -/
theorem pure184 : PureFinisher := by
  classical
  obtain ⟨C₀,N₀,bank⟩ := degree_bank184.{0}
  obtain ⟨C₁,N₁,reduce⟩ := boost_130_large.{0}
  let N := max ((2^100)^100) (max N₀ N₁)
  refine ⟨N + C₁ + (12+C₀), fun {V} _ G hdeg ↦ ?_⟩
  by_cases hn : N ≤ Fintype.card V
  · have hbig := (le_max_left _ _).trans hn
    have hcut := (le_max_right _ _).trans hn
    obtain ⟨R,hRG,hδ,cheap⟩ := bank G ((le_max_left ..).trans hcut) hdeg
    obtain ⟨F,hF,hm,hc⟩ := reduce (G \ R) ((le_max_right ..).trans hcut)
    have sep : Disjoint R.edgeSet F.edgeSet := Set.disjoint_left.mpr fun e he hf ↦
      ((edgeSet_sdiff G R ▸ edgeSet_mono hF hf) : e ∈ G.edgeSet \ R.edgeSet).2 he
    have hf := Pure184.finish_bank R F sep cheap hbig hδ hm
    have hsub : F ⊔ R ≤ G := sup_le (hF.trans sdiff_le) hRG
    have dif : G \ (F ⊔ R) = (G \ R) \ F := by
      ext x y; change (G.Adj x y ∧ ¬(F.Adj x y ∨ R.Adj x y)) ↔ (G.Adj x y ∧ ¬R.Adj x y) ∧ ¬F.Adj x y
      tauto
    have h := Pure184.split_cost hsub
    rw [dif] at h
    exact h.trans ((Nat.add_le_add hc hf).trans (by simp only [Nat.add_mul]; omega))
  · calc cost G ≤ G.edgeFinset.card := cost_le_card_edgeFinset G
         _ ≤ (Fintype.card V).choose 2 := card_edgeFinset_le_card_choose_two
         _ ≤ (Fintype.card V)^2 := Nat.choose_le_pow ..
         _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)

end EG184Work
