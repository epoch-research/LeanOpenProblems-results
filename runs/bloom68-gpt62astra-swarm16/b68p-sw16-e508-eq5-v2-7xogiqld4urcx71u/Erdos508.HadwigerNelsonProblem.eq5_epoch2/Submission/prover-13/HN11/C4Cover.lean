import Submission.HN11.C4Word

namespace HN11.C4
open Set MeasureTheory Measure Filter
open scoped Topology

/-- Exponents of a rotation are naturally read modulo six if its sixth power is 1. -/
private lemma pow6_mod {R : Circle} (h : R^6 = 1) (n : ℕ) : R^(n%6) = R^n := by
  conv_rhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, h, one_pow, mul_one]

/-- For two types `K,L` both avoiding their own sixty-degree rotation and
avoiding one another at antipodes, an ordinary third type cannot complete all
six-tuples if it has to occupy nonadjacent slots. The closed supports may overlap. -/
theorem no_closed_cover {K L : Set Circle} (hK : IsClosed K) (hL : IsClosed L)
    {R : Circle} (h3 : R ^ 3 = -1)
    (hKK : ∀ u ∈ K, R * u ∉ K) (hLL : ∀ u ∈ L, R * u ∉ L) (hKL : ∀ u ∈ K, -u ∉ L)
    (hcov : ∀ u : Circle, u ∈ K ∨ u ∈ L ∨ R*u ∈ K ∨ R*u ∈ L) : False := by
  classical
  let p (u : Circle) : Fin 3 := if u ∈ K then 0 else if u ∈ L then 1 else 2
  have p0 (u) : p u = 0 ↔ u ∈ K := by by_cases h : u ∈ K <;> simp [p,h]; split <;> decide
  have p1 (u) : p u = 1 → u ∈ L := by by_cases h : u ∈ K <;> by_cases h' : u ∈ L <;> simp [p,h,h']
  have p2 (u) : p u = 2 ↔ u ∉ K ∧ u ∉ L := by by_cases h : u ∈ K <;> by_cases h' : u ∈ L <;> simp [p,h,h']
  have ne (u) : p u ≠ p (R*u) := by
    intro h
    obtain hv | hv | hv : p u = 0 ∨ p u = 1 ∨ p u = 2 := by exact (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) (p u)
    · exact hKK _ ((p0 u).1 hv) ((p0 _).1 (h.symm.trans hv))
    · exact hLL _ (p1 u hv) (p1 _ (h.symm.trans hv))
    · obtain ⟨a,b⟩ := (p2 u).1 hv
      obtain ⟨c,d⟩ := (p2 _).1 (h.symm.trans hv)
      exact (hcov u).elim a fun H => H.elim b fun G => G.elim c d
  have h6 : R^6 = 1 := by rw [show 6=3*2 by decide, pow_mul, h3]; simp
  let U (k : Fin 6) (u : Circle) := R^k.val*u
  let word (u : Circle) : Word := fun k => p (U k u)
  have step (k) (u) : U (k+1) u = R*U k u := by
    change R^((k.val+1)%6)*u = R*(R^(k.val)*u)
    rw [pow6_mod h6, pow_succ']; ac_rfl
  have anti (k) (u) : U (k+3) u = -U k u := by
    change R^((k.val+3)%6)*u = -(R^(k.val)*u)
    rw [pow6_mod h6, pow_add, h3]; simp
  have adm (u : Circle) : Admissible (word u) := by
    refine ⟨fun k => ?_, fun k hk hk' => ?_⟩
    · simpa only [word,step] using ne (U k u)
    · exact hKL _ ((p0 _).1 hk) (anti k u ▸ p1 _ hk')
  have localimp (s : Set Circle) (hs : IsClosed s) (u : Circle) :
      ∀ᶠ v in 𝓝 u, ∀ k : Fin 6, U k v ∈ s → U k u ∈ s := by
    apply eventually_all.2
    intro k
    by_cases h : U k u ∈ s
    · exact .of_forall fun _ _ => h
    · have hh : ∀ᶠ v in 𝓝 u, U k v ∉ s := (hs.preimage (continuous_const_mul (R^k.val))).isOpen_compl.mem_nhds h
      exact hh.mono fun v hv hmem => (hv hmem).elim
  let inv (u : Circle) := invariant (word u)
  have hconst : IsLocallyConstant inv := by
    apply (IsLocallyConstant.iff_eventually_eq inv).2
    intro u
    filter_upwards [localimp K hK u, localimp L hL u] with v hv hv'
    apply invariant_compatible (adm v) (adm u)
    have A : ∀ k, Has (word v) (word u) k 0 → U k u ∈ K := fun k h =>
      h.elim (fun h => hv k ((p0 _).1 h)) ((p0 _).1)
    have B : ∀ k, Has (word v) (word u) k 1 → U k u ∈ L := fun k h =>
      h.elim (fun h => hv' k (p1 _ h)) (p1 _)
    exact ⟨fun k hk hk' => hKK _ (A k hk) (step k u ▸ A _ hk'),
      fun k hk hk' => hLL _ (B k hk) (step k u ▸ B _ hk'),
      fun k hk hk' => hKL _ (A k hk) (anti k u ▸ B _ hk')⟩
  have rword (u : Circle) : word (R*u) = rot (word u) := by
    funext k
    change p (R^k.val * (R*u)) = p (U (k+1) u)
    rw [step]; dsimp [U]; congr 1; ac_rfl
  apply invariant_rot (adm 1)
  rw [← rword]; exact hconst.apply_eq_of_preconnectedSpace 1 (R*1)

/-- The previous theorem applies already if adjacent ordinary singleton slots
are excluded almost everywhere, and the two doublet slots have weights. -/
theorem no_weighted_cover [MeasurableSpace Circle] [BorelSpace Circle]
    (μ : Measure Circle) [μ.IsHaarMeasure] {R : Circle} (h3 : R^3 = -1)
    (w : Fin 3 → Circle → ℝ) (hm : ∀ i, Measurable (w i))
    (ht : ∀ᵐ u ∂μ, ∑ i, w i u = 1) (hn : ∀ i u, 0 ≤ w i u)
    (hs : ∀ᵐ u ∂μ, w 2 u + w 2 (R*u) ≤ 1)
    (hKK : ∀ u ∈ (μ.restrict {z | 0 < w 0 z}).support, R*u ∉ (μ.restrict {z | 0 < w 0 z}).support)
    (hLL : ∀ u ∈ (μ.restrict {z | 0 < w 1 z}).support, R*u ∉ (μ.restrict {z | 0 < w 1 z}).support)
    (hKL : ∀ u ∈ (μ.restrict {z | 0 < w 0 z}).support, -u ∉ (μ.restrict {z | 0 < w 1 z}).support) : False := by
  let P (i : Fin 3) := {z | 0 < w i z}
  let S (i : Fin 3) := (μ.restrict (P i)).support
  have miss (i : Fin 3) : ∀ᵐ z ∂μ, z ∉ S i → w i z = 0 := by
    have ha := (ae_restrict_iff' (measurableSet_lt measurable_const (hm i))).1
      (Measure.support_mem_ae (μ := μ.restrict (P i)))
    filter_upwards [ha] with z h h'
    exact le_antisymm (le_of_not_gt <| fun hp => h' (h hp)) (hn i z)
  have masse : ∀ᵐ z ∂μ, z ∉ S 0 → z ∉ S 1 → w 2 z = 1 := by
    filter_upwards [miss 0, miss 1, ht] with z h0 h1 h a b
    simpa [Fin.sum_univ_succ, h0 a,h1 b] using h
  have covAe : ∀ᵐ z ∂μ, z ∈ S 0 ∨ z ∈ S 1 ∨ R*z ∈ S 0 ∨ R*z ∈ S 1 := by
    filter_upwards [masse, (measurePreserving_mul_left μ R).quasiMeasurePreserving.ae masse, hs]
      with z h h' hs'
    by_contra! hn'
    have hh := h hn'.1 hn'.2.1
    have hh' := h' hn'.2.2.1 hn'.2.2.2
    linarith
  have cl : IsClosed ({z | z ∈ S 0 ∨ z ∈ S 1 ∨ R*z ∈ S 0 ∨ R*z ∈ S 1}) := by
    exact Measure.isClosed_support.union <| Measure.isClosed_support.union
      ((Measure.isClosed_support.preimage (continuous_const_mul R)).union
      (Measure.isClosed_support.preimage (continuous_const_mul R)))
  have hall := (dense_of_ae covAe).closure_eq
  rw [cl.closure_eq] at hall
  exact no_closed_cover Measure.isClosed_support Measure.isClosed_support h3 hKK hLL hKL
    fun z => hall.ge (mem_univ z)

end HN11.C4
