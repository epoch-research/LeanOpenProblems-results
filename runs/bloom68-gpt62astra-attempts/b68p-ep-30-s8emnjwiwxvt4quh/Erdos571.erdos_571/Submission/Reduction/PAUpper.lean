import Submission.Reduction.PARegular

/-! # From the light and heavy estimates to arbitrary finite hosts

The heavy packing need not respect a chosen orientation. The case split on
`badTwo` is made only *after* extraction and uses the very same graph and
integer scale in both branches. -/
namespace PP.PA
open SimpleGraph Finset Filter Asymptotics
noncomputable section
open Classical

/-- Ordinary forcing, with no colour, degree or codegree restriction on the
input graph. The positive-order qualification allows a non-strict threshold. -/
def AllHost (T : Page) (t : ℕ) (β : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    0 < Fintype.card V → M*(Fintype.card V : ℝ)^(1+β) ≤ G.edgeFinset.card → Packed T t G

theorem packed_map {U V : Type} {J : SimpleGraph U} {G : SimpleGraph V} {T : Page} {t : ℕ}
    (f : Copy J G) : Packed T t J → Packed T t G := by
  rintro ⟨p,hp⟩
  exact ⟨fun i x => f (p i x),fun i e he => f.toHom.map_adj (hp.1 i e he),
    fun i j x hx y hy => f.injective.eq_iff.trans (hp.2 i j x hx y hy)⟩

/-- Fix `K`, then `ε` from the light estimate, then `B,d₀` from the heavy
estimate, and only then `C,n₀` from the light estimate. No loss depending on
any of these thresholds enters `K`. The case `t=0` is vacuous for `Packed`. -/
theorem all_host {T : Page} {β : ℝ} (hb : 0 < β) (light : LightBound T β) (heavy : HeavyBound T)
    (t : ℕ) : AllHost T t β := by
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · refine ⟨1,one_pos,?_⟩; intro V _ G _ _
    exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  obtain ⟨K,hK,extract⟩ := almost_regular hb
  obtain ⟨ε,hε,light'⟩ := light t ht K hK (1/2) (by norm_num)
  obtain ⟨B,d₀,heavy'⟩ := heavy t ht K hK ε hε
  obtain ⟨C,hC,n₀,ready⟩ := light' B
  obtain ⟨M,hM,reg⟩ := extract C hC (max n₀ d₀)
  refine ⟨M,hM,?_⟩; intro V _ G hn hd
  obtain ⟨Q,hQ,hs⟩ := reg G hn hd
  have horder : n₀ ≤ Q.n := (le_max_left ..).trans (hQ.trans Q.degree_lt_order.le)
  have hdegree : d₀ ≤ Q.d := (le_max_right ..).trans hQ
  apply packed_map Q.incl
  by_cases hl : ((badTwo Q.graph B).card : ℝ) ≤ ε*Q.n*(Q.d : ℝ)^2
  · obtain ⟨p,hp,_⟩ := ready Q.n horder Q.d hs Q.graph Q.col Q.proper Q.upper Q.half_dense hl false
    exact ⟨p,hp⟩
  · exact heavy' Q.n Q.d hdegree Q.graph Q.col Q.proper Q.upper (lt_of_not_ge hl)

/-- It suffices to convert a packing to ordinary, non-induced containment on
`Fin n`. The same coefficient works for every positive `n`. -/
theorem AllHost.extremal_bound {T : Page} {β : ℝ} {t : ℕ} (force : AllHost T t β)
    {W : Type*} (H : SimpleGraph W)
    (bridge : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Packed T t G → H ⊑ G) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 0 < n → (extremalNumber n H : ℝ) ≤ M*(n : ℝ)^(1+β) := by
  obtain ⟨M,hM,all⟩ := force
  refine ⟨M,hM,?_⟩; intro n hn
  have hn' : 0 < Fintype.card (Fin n) := by simpa using hn
  have h : (extremalNumber (Fintype.card (Fin n)) H : ℝ) ≤ M*(n : ℝ)^(1+β) := by
    apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
    intro G _ free
    by_contra! many
    exact free (bridge G (all G hn' (by
      rw [Fintype.card_fin]
      simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using many.le)))
  simpa only [Fintype.card_fin] using h

/-- Extremal-number upper bound for any graph forced by the packing. -/
theorem extremal_upper {T : Page} {β : ℝ} (hb : 0 < β) (light : LightBound T β)
    (heavy : HeavyBound T) (t : ℕ) {W : Type*} (H : SimpleGraph W)
    (bridge : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Packed T t G → H ⊑ G) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n => (n : ℝ)^(1+β)) := by
  obtain ⟨M,_,hm⟩ := (all_host hb light heavy t).extremal_bound H bridge
  apply IsBigO.of_bound M
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hm n hn

end
end PP.PA
