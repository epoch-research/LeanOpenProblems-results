import Submission.Chain.OrdinaryRegularize
import Submission.Chain.OrdinaryHost

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! From failure of an **ordinary** extremal bound to a single forbidden
bipartite sequence, above every integer threshold below the given slope. -/
namespace SC
open Finset Filter SimpleGraph Asymptotics
open scoped Classical
noncomputable section

abbrev OrdinaryBound {V : Type*} (F : SimpleGraph V) (θ : ℝ) := IsBigO atTop
  (fun n : ℕ ↦ (extremalNumber n F : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(1+θ))

namespace Ordinary
variable {V : Type*} {F : SimpleGraph V} {θ : ℝ}

private lemma failed_sample (bad : ¬ OrdinaryBound F θ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ _ : DecidableRel G.Adj, F.Free G ∧
      C*(n:ℝ)^(1+θ) < G.edgeFinset.card := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, C*(n:ℝ)^(1+θ) < extremalNumber n F := by
    by_contra! hall
    apply bad; refine isBigO_iff.mpr ⟨C,Eventually.of_forall fun n ↦ ?_⟩
    simpa only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)] using hall n
  exact ⟨n,(lt_extremalNumber_iff_of_nonneg (V := Fin n) F (by positivity : 0 ≤ C*(n:ℝ)^(1+θ))).mp
    (by simpa only [Fintype.card_fin] using hn)⟩

private lemma finite_witness (hθ : 0 < θ) (bad : ¬ OrdinaryBound F θ)
    {t : ℕ} (ht : 2 ≤ t) (htθ : 16 ≤ (t:ℝ)^θ) (B : ℕ) :
    ∃ (H : Host) (d : ℕ), H.verts.Nonempty ∧ ((B:ℝ)+1)*(H.verts.card:ℝ)^θ < d ∧
      (∀ v ∈ H.verts, d ≤ (H.nb v).card ∧ (H.nb v).card ≤ (64*t)*d) ∧ F.Free H.graph := by
  let C := 4*t + 16*(B+1)
  obtain ⟨n,G,inst,free,big⟩ := failed_sample bad (4*(C:ℝ)) (by positivity)
  let := inst
  obtain ⟨c,hcut⟩ := exists_dense_crossing G univ
  rw [mass_univ] at hcut
  have hc : 2*(G.edgeFinset.card:ℝ) ≤ 4*(mass (crossing G c) univ univ:ℝ) := by exact_mod_cast hcut
  obtain ⟨S,hS,d,hd,hdeg⟩ := regularize (crossing G c) hθ ht htθ B (by
    rw [Fintype.card_fin]; change (C:ℝ)*(n:ℝ)^(1+θ) < _; linarith only [big,hc, G.edgeFinset.card.cast_nonneg (α := ℝ)])
  refine ⟨labelledCut G c S,d,?_,by simpa only [card_labelledCut] using hd,?_,
    fun incl ↦ free (incl.trans (labelledCut_contained G c S))⟩
  · exact hS.map
  · intro x hx; obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    simpa only [Fin.valEmbedding_apply,labelledCut_degree G c S hv] using hdeg v hv

/-- Raising the degree gain to `q` simultaneously pays for the coefficient
and all lower exponents, including equality of the slopes. -/
lemma above_of_scale {B C n d p q : ℕ} (hn : 0<n) (hBC : C ≤ B) (hq : 0<q)
    (hp : (p:ℝ) ≤ θ*q) (hd : ((B:ℝ)+1)*(n:ℝ)^θ < d) : C*n^p < d^q := by
  have hbase : (n:ℝ)^p ≤ ((n:ℝ)^θ)^q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hp
  have hcoef : C ≤ (B+1)^q := (hBC.trans (Nat.le_succ B)).trans (Nat.le_self_pow hq.ne' _)
  have hcoef' : (C:ℝ) ≤ ((B:ℝ)+1)^q := by exact_mod_cast hcoef
  have hi := pow_lt_pow_left₀ hd (by positivity) hq.ne'; rw [mul_pow] at hi
  exact_mod_cast (mul_le_mul hcoef' hbase (by positivity) (by positivity)).trans_lt hi

end Ordinary

/-- Pointwise forbiddenness in the untyped underlying graph; no choice of a
host orientation can turn an ordinary non-copy into a copy. -/
structure OrdinaryCountersequence {V : Type*} (F : SimpleGraph V) (θ : ℝ) (W : World) (G : Seq) : Prop where
  dense : W.Dense G
  bounded : W.Bounded G
  order_eq : ∀ i, W.n i = (G i).verts.card
  minimum : ∀ i, ∀ x ∈ (G i).verts, W.d i ≤ ((G i).nb x).card
  gain : Tendsto (fun i ↦ (W.d i:ℝ)/(W.n i:ℝ)^θ) W.u.toFilter atTop
  above : ∀ p q : ℕ, 0 < q → (p:ℝ) ≤ θ*q → W.Above p q
  free : ∀ i, F.Free (G i).graph

/-- No bipartition, regularity or absence-of-typed-copies hypothesis on the
input. The loss in maximum/minimum degree depends only on `θ`, not on the
tolerance in `Above` or on the forbidden graph. -/
theorem ordinary_failure_world {V : Type*} {F : SimpleGraph V} {θ : ℝ}
    (hθ : 0 < θ) (bad : ¬ OrdinaryBound F θ) : ∃ W G, OrdinaryCountersequence F θ W G := by
  obtain ⟨t,ht,htθ⟩ := Ordinary.exists_block_scale hθ
  choose G d hne hscale hdeg hfree using Ordinary.finite_witness hθ bad ht htθ
  let n (i : ℕ) := (G i).verts.card
  have hn (i) : 0<n i := card_pos.mpr (hne i)
  have h1 (i) : 1 ≤ (n i:ℝ)^θ := Real.one_le_rpow (by exact_mod_cast hn i) hθ.le
  have hge (i) : i ≤ d i := by
    have hi : (i:ℝ)+1 ≤ ((i:ℝ)+1)*(n i:ℝ)^θ := le_mul_of_one_le_right (by positivity) (h1 i)
    exact_mod_cast (show (i:ℝ) ≤ d i by linarith only [hi,hscale i])
  let W : World := ⟨hyperfilter ℕ,n,d,64*t,(tendsto_atTop_mono hge tendsto_id).mono_left Nat.hyperfilter_le_atTop,
    Eventually.of_forall hn⟩
  refine ⟨W,G,⟨⟨2,Eventually.of_forall fun i ↦ (G i).dense_of_minDegree fun x hx ↦ (hdeg i x hx).1⟩,
    Eventually.of_forall fun i ↦ ⟨le_rfl,fun x ↦ ?_⟩,fun _ ↦ rfl,fun i x hx ↦ (hdeg i x hx).1,?_,?_,hfree⟩⟩
  · by_cases hx : x ∈ (G i).verts
    · exact (hdeg i x hx).2
    · rw [Host.nb_eq_empty_of_notMem hx]; simp
  · apply Tendsto.mono_left _ Nat.hyperfilter_le_atTop
    apply tendsto_atTop_mono (f := fun i : ℕ ↦ (i:ℝ)) _ tendsto_natCast_atTop_atTop
    intro i; apply (le_div_iff₀ (by positivity : 0 < (n i:ℝ)^θ)).mpr
    exact (mul_le_mul_of_nonneg_right (by linarith : (i:ℝ) ≤ i+1) (by positivity)).trans (hscale i).le
  · intro p q hq hp C
    apply Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [eventually_ge_atTop C] with i hi
    exact Ordinary.above_of_scale (hn i) hi hq hp (hscale i)

end
end SC
