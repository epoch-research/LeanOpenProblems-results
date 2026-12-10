import Submission.WeightScales

/-! Finite-order exceptions and the coefficient in the degree threshold can
be removed. The final certificate asks for only the advertised local isolation
lemma at sufficiently large orders and degree at least `b/log(b+2)^p`. -/
open SimpleGraph Filter Erdos184Audit
open scoped Classical

universe u
namespace Weighted184

def LargeLocal (scale : ℕ → ℕ → Prop) (C B : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (J : SimpleGraph W) (X : Finset W),
    B ≤ Fintype.card W → Fintype.card W ≤ 4*X.card →
    (∀ x ∈ X, 0 < J.degree x ∧ scale (Fintype.card W) (J.degree x)) →
    ∃ (P : Blocks W) (T : Finset W), Packing J P ∧ P.card ≤ C * Fintype.card W ∧
      T ⊆ X ∧ Fintype.card W ≤ 8*T.card ∧ ∀ x ∈ T, (rest J P).IsIsolated x

theorem singles {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ P : Blocks V, Packing G P ∧ P.card ≤ (Fintype.card V)^2 ∧ rest G P = ⊥ := by
  let P := G.edgeFinset.image (fun e ↦ ({e} : Set (Sym2 V)))
  have hc : used P = G.edgeSet := by
    ext e; simp [used,P]
  refine ⟨P,⟨?_,?_⟩,?_,?_⟩
  · intro s hs; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := mem_edgeFinset.mp he
      exact ⟨_,Or.inr ⟨a,b,hab,rfl⟩,edgeSet_subgraphOfAdj hab⟩
  · intro s hs t ht hne
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
    exact Set.disjoint_singleton.mpr (by simpa using hne)
  · exact Finset.card_image_le.trans (G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow ..))
  · simp [rest,hc]

/-- The scale comparison is only eventual in `b`, uniformly in the target
degree. No local hypothesis whatsoever is imposed at exceptional orders. -/
theorem local_of_eventual {s t : ℕ → ℕ → Prop} {C B : ℕ} (loc : LargeLocal.{u} t C B)
    (compare : ∀ᶠ b in atTop, ∀ d, s b d → t b d) : ∃ K, Local.{u} s K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp compare
  refine ⟨max C (max N B),?_⟩
  intro W _ J X hx hg
  by_cases h : max N B ≤ Fintype.card W
  · obtain ⟨P,T,hp,hcost,hT,h8,hi⟩ := loc J X ((le_max_right ..).trans h) hx (fun x hx ↦
      ⟨(hg x hx).1,hN _ ((le_max_left ..).trans h) _ (hg x hx).2⟩)
    exact ⟨P,T,hp,hcost.trans (Nat.mul_le_mul_right _ (le_max_left ..)),hT,h8,hi⟩
  · obtain ⟨P,hp,hpC,hbot⟩ := singles J
    refine ⟨P,X,hp,?_,Finset.Subset.rfl,by omega,by simp [hbot,IsIsolated]⟩
    rw [pow_two] at hpC
    exact hpC.trans <| Nat.mul_le_mul_right _ ((le_of_lt (lt_of_not_ge h)).trans (le_max_right ..))

/-- The exponent `p` may be arbitrarily close to 1 from above. -/
theorem spec_of_large_log_peel {C B : ℕ} {p : ℝ} (hp : 1 < p)
    (loc : LargeLocal.{u} (fun b d ↦ (b:ℝ) ≤ d * Real.log ((b:ℝ)+2)^p) C B) :
    Erdos184Audit.Ordinary.{u} := by
  let q := (1+p)/2
  have hq : 1 < q := by dsimp [q]; linarith
  have hgap : 0 < p-q := by dsimp [q]; linarith
  have htop : Tendsto (fun n : ℕ ↦ (n:ℝ)+2) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpow : Tendsto (fun n : ℕ ↦ Real.log ((n:ℝ)+2)^(p-q)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp (Real.tendsto_log_atTop.comp htop)
  obtain ⟨K,hK⟩ := local_of_eventual (s := logScale q) loc (by
    filter_upwards [hpow.eventually_ge_atTop 24] with b hb
    intro d hd
    have hlog : 0 < Real.log ((b:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) b])
    calc
      (b:ℝ) ≤ 24*d*Real.log ((b:ℝ)+2)^q := hd
      _ ≤ _ := calc
        _ = ((d:ℝ)*Real.log ((b:ℝ)+2)^q)*24 := by ring
        _ ≤ ((d:ℝ)*Real.log ((b:ℝ)+2)^q)*Real.log ((b:ℝ)+2)^(p-q) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (d:ℝ)*Real.log ((b:ℝ)+2)^p := by rw [mul_assoc,←Real.rpow_add hlog]; ring_nf)
  exact spec_of_logScale hq hK

end Weighted184
