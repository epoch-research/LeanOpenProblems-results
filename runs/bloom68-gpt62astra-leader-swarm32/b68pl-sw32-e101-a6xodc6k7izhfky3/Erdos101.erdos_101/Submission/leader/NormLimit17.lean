import FormalConjecturesUtil

/-! Normalized limits of finite secondary affine web realizations.
Use the actual diameter scale of the marked rows' intersection points:
we only need to keep two centers distinct, not to preserve every pair. -/
namespace Erdos101.NormLimit17
open Filter Bornology Metric
open scoped Topology

section Norm
variable {E V : Type*} [Fintype E] [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def shift (e₀ : E) (q : E → V) : E → V := fun e => q e - q e₀
noncomputable def normed (e₀ : E) (q : E → V) : E → V := ‖shift e₀ q‖⁻¹ • shift e₀ q

lemma normed_zero (e₀ : E) (q : E → V) : normed e₀ q e₀ = 0 := by
  simp [normed, shift]

lemma normed_unit (e₀ : E) (q : E → V) (hd : ∃ e, q e ≠ q e₀) : ‖normed e₀ q‖ = 1 := by
  obtain ⟨e,he⟩ := hd
  have ht : shift e₀ q ≠ 0 := fun h => he (sub_eq_zero.mp (congrFun h e))
  simp [normed, norm_smul, norm_ne_zero_iff.mpr ht]

/-- A normalized finite pattern has a limit at the same marked scale. The norm is the
supremum of the marked displacements; it is exactly 1 also on the limit. -/
lemma normed_limit [ProperSpace V] (e₀ : E) (q : ℕ → E → V) (hd : ∀ n, ∃ e, q n e ≠ q n e₀) :
    ∃ z : E → V, z e₀ = 0 ∧ ‖z‖ = 1 ∧ (∃ e, z e ≠ z e₀) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => normed e₀ (q (φ n))) atTop (𝓝 z) := by
  let u (n : ℕ) := normed e₀ (q n)
  have hn (n : ℕ) : ‖u n‖ = 1 := normed_unit e₀ _ (hd n)
  have hm : ∀ n, u n ∈ sphere 0 1 := fun n => mem_sphere_zero_iff_norm.mpr (hn n)
  obtain ⟨z,hz,φ,hφ,ht⟩ := tendsto_subseq_of_bounded (isBounded_sphere (x := (0:E→V)) (r := 1)) hm
  rw [Metric.isClosed_sphere.closure_eq] at hz
  have hz₀ : z e₀ = 0 := tendsto_nhds_unique (tendsto_pi_nhds.mp ht e₀) (by simp [u,normed_zero])
  have hu := mem_sphere_zero_iff_norm.mp hz
  refine ⟨z,hz₀,hu,?_,φ,hφ,ht⟩
  by_contra! h
  have hzero : z = 0 := funext (fun e => (h e).trans hz₀)
  simp [hzero] at hu

end Norm

/-- `p` ranges over actual labeled sites in all the slots (normally a Sigma type),
`e` over the marked web. No global constraint on the intercepts of a realizing
sequence is required. -/
structure Realization {E P : Type*} (hit : P → E → Prop) where
  center : E → ℂ × ℂ
  slope : P → ℂ
  offset : P → ℂ
  onRow : ∀ p e, hit p e → (center e).2 = slope p * (center e).1 + offset p

/-- Distinct original centers can merge, but at least two centers survive. Closed
slope sectors survive, and any designated convergent slopes are exact. -/
structure Residue {E P : Type*} (hit : P → E → Prop) (K : P → Set ℂ)
    (fixed : P → Prop) (target : P → ℂ) extends Realization hit where
  split : ∃ e f, center e ≠ center f
  sector : ∀ p, slope p ∈ K p
  exact_slope : ∀ p, fixed p → slope p = target p

private lemma normed_offset_eq {E : Type*} [Fintype E] (q : E → ℂ × ℂ) (e₀ e f : E) (t b : ℂ)
    (he : (q e).2 = t*(q e).1+b) (hf : (q f).2 = t*(q f).1+b) :
    (normed e₀ q e).2 - t*(normed e₀ q e).1 = (normed e₀ q f).2 - t*(normed e₀ q f).1 := by
  simp only [normed, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
    shift, Prod.fst_sub, Prod.snd_sub, he, hf]
  ring

/-- Compactify a sequence of secondary realizations after a translation and
one scalar dilation. Exact marked incidences are preserved by taking limits of
the differences between two equations on each row. -/
theorem residue_of_limit {E P : Type*} [Fintype E] [Fintype P] (e₀ : E) (hit : P → E → Prop)
    (K : P → Set ℂ) (hK : ∀ p, IsCompact (K p)) (fixed : P → Prop) (target : P → ℂ)
    (u : ℕ → Realization hit) (hd : ∀ n, ∃ e, (u n).center e ≠ (u n).center e₀)
    (hsector : ∀ n p, (u n).slope p ∈ K p)
    (hfixed : ∀ p, fixed p → Tendsto (fun n => (u n).slope p) atTop (𝓝 (target p))) :
    Nonempty (Residue hit K fixed target) := by
  classical
  obtain ⟨z,_,_,⟨e,he⟩,φ,hφ,hz⟩ := normed_limit e₀ (fun n => (u n).center) hd
  have post (n : ℕ) : (u (φ n)).slope ∈ Set.univ.pi K := fun p _ => hsector (φ n) p
  obtain ⟨s,hs,ψ,hψ,ht⟩ := (isCompact_univ_pi hK).isSeqCompact.subseq_of_frequently_in
    (Frequently.of_forall post)
  let j := φ ∘ ψ
  have jp : Tendsto j atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have Z (e : E) : Tendsto (fun n => normed e₀ (u (j n)).center e) atTop (𝓝 (z e)) :=
    (tendsto_pi_nhds.mp hz e).comp hψ.tendsto_atTop
  have S (p : P) : Tendsto (fun n => (u (j n)).slope p) atTop (𝓝 (s p)) := tendsto_pi_nhds.mp ht p
  let a (p : P) (v : E) := (z v).2 - s p*(z v).1
  have same (p : P) (v w : E) (hv : hit p v) (hw : hit p w) : a p v = a p w := by
    exact tendsto_nhds_unique_of_eventuallyEq
      ((Z v).snd_nhds.sub ((S p).mul (Z v).fst_nhds))
      ((Z w).snd_nhds.sub ((S p).mul (Z w).fst_nhds))
      (Eventually.of_forall fun n => normed_offset_eq _ e₀ v w _ _
        ((u (j n)).onRow p v hv) ((u (j n)).onRow p w hw))
  let b (p : P) := if h : ∃ v, hit p v then a p h.choose else 0
  refine ⟨⟨⟨z,s,b,?_⟩,⟨e,e₀,he⟩,fun p => hs p (Set.mem_univ _),?_⟩⟩
  · intro p v hv
    have ex : ∃ w, hit p w := ⟨v,hv⟩
    have hb : b p = a p v := by simp only [b,dif_pos ex]; exact same p _ _ ex.choose_spec hv
    rw [hb]; dsimp only [a]; ring
  · intro p hp
    exact tendsto_nhds_unique (S p) ((hfixed p hp).comp jp)

/-- Infinitesimally narrow prescribed slopes suffice, if the finite incidence
pattern itself can be realized by distinct marked centers at every tolerance. -/
theorem residue_of_approx {E P : Type*} [Fintype E] [Nontrivial E] [Fintype P]
    (hit : P → E → Prop) (K : P → Set ℂ) (hK : ∀ p, IsCompact (K p))
    (fixed : P → Prop) (target : P → ℂ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ u : Realization hit, Function.Injective u.center ∧
      (∀ p, u.slope p ∈ K p) ∧ ∀ p, fixed p → dist (u.slope p) (target p) ≤ ε) :
    Nonempty (Residue hit K fixed target) := by
  classical
  obtain ⟨e,e₀,hee⟩ := exists_pair_ne E
  choose u hi hK' hfix using (fun n : ℕ => approx (1/(n+1:ℝ)) (by positivity))
  refine residue_of_limit e₀ hit K hK fixed target u (fun n => ⟨e,fun h => hee (hi n h)⟩) hK' ?_
  intro p hp
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => hfix n p hp) tendsto_one_div_add_atTop_nhds_zero_nat


/-- An approximable labeled pattern and any injective restriction of its
marked centers have realizations at the same slope tolerance. Labels may
be restricted as well (e.g. to the active labels of the child). -/
def Approximable {E P : Type*} (hit : P → E → Prop) (K : P → Set ℂ)
    (fixed : P → Prop) (target : P → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : Realization hit, Function.Injective u.center ∧
    (∀ p, u.slope p ∈ K p) ∧ ∀ p, fixed p → dist (u.slope p) (target p) ≤ ε

theorem Approximable.restrict {E P F Q : Type*} {hit : P → E → Prop} {K : P → Set ℂ}
    {fixed : P → Prop} {target : P → ℂ} (h : Approximable hit K fixed target)
    (g : F → E) (hg : Function.Injective g) (l : Q → P) (sub : Q → F → Prop)
    (ok : ∀ q v, sub q v → hit (l q) (g v)) :
    Approximable sub (K ∘ l) (fixed ∘ l) (target ∘ l) := by
  intro ε hε
  obtain ⟨u,hi,hK,hf⟩ := h ε hε
  let v : Realization sub :=
    ⟨u.center ∘ g, u.slope ∘ l, u.offset ∘ l, fun q v hv => u.onRow _ _ (ok _ _ hv)⟩
  exact ⟨v,hi.comp hg,fun q => hK (l q), fun q hq => hf (l q) hq⟩

namespace Residue
variable {E P : Type*} {hit : P → E → Prop} {K : P → Set ℂ}
    {fixed : P → Prop} {target : P → ℂ} (D : Residue hit K fixed target)


















end Residue
end Erdos101.NormLimit17

