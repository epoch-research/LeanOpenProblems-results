import Submission.HNTop.TriangleGeometry

/-! # Clean double links and unit-neighbor palettes -/
namespace HNTop.Triangle
open Set Filter
open scoped Topology

/-- The ambient closed palette, without requiring the opens to be disjoint. -/
def pal (O : Fin 5 → Set ℂ) (x : ℂ) := {i | x ∈ closure (O i)}

theorem near_pal (O : Fin 5 → Set ℂ) (x : ℂ) : ∀ᶠ y in 𝓝 x, pal O y ⊆ pal O x := by
  change ∀ᶠ y in 𝓝 x, ∀ i, y ∈ closure (O i) → x ∈ closure (O i)
  apply eventually_all.mpr; intro i
  by_cases hi : x ∈ closure (O i)
  · exact .of_forall fun _ _ ↦ hi
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hi] with _ hy h using (hy h).elim

theorem has_label (O : Fin 5 → Set ℂ) (hd : Dense (⋃ i, O i)) (x : ℂ) : (pal O x).Nonempty := by
  have h : (⋃ i, closure (O i)) = univ := by rw [← closure_iUnion_of_finite, hd.closure_eq]
  exact mem_iUnion.mp (h.symm ▸ mem_univ x)

theorem singleton_excludes {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {i : Fin 5} {x y : ℂ} (hx : pal O x ⊆ {i}) (he : dist x y = 1) : i ∉ pal O y := by
  have hx' : ∀ᶠ k in 𝓝 x, k ∈ closure (O i) := by
    filter_upwards [near_pal O x] with k hk
    obtain ⟨j,hj⟩ := has_label O hd k
    exact (show j=i from hx (hk hj)) ▸ hj
  have ht : Tendsto (fun q : ℂ ↦ x+(q-y)) (𝓝 y) (𝓝 x) := by
    simpa using (show Continuous (fun q : ℂ ↦ x+(q-y)) by fun_prop).tendsto y
  intro h
  obtain ⟨q,hq,hq'⟩ := ((mem_closure_iff_frequently.mp h).and_eventually (ht.eventually hx')).exists
  apply dist_ne_one_open_closure (ho i) (hp i) hq hq'
  rw [dist_eq_norm, show q-(x+(q-y)) = y-x by ring, ← dist_eq_norm, dist_comm]; exact he

/-- Exact doubles have no binary-capped unit neighbor. Nearby ring sites must
carry both labels; their common arc excludes both at a two-step sum near the root. -/
theorem clean_excludes {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {a b : Fin 5} {x y : ℂ} (hc : planePair O a b x) (he : dist x y = 1) : ¬ pal O y ⊆ {a,b} := by
  intro hy
  have hz : y-x ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, ← dist_eq_norm, dist_comm]; exact he
  obtain ⟨t,ht⟩ := Complex.range_exp_mul_I.symm ▸ hz
  have hpy : x+dir t=y := by change Complex.exp (_*_) = y-x at ht; rw [show dir t = y-x from ht]; abel
  have hloc : ∀ᶠ s in 𝓝 t, pal O (x+dir s) ⊆ {a,b} := by
    have hcont : Continuous (fun s : ℝ ↦ x+dir s) := by fun_prop
    have ht : Tendsto (fun s ↦ x+dir s) (𝓝 t) (𝓝 y) := hpy ▸ hcont.tendsto t
    filter_upwards [ht.eventually (near_pal O y)] with _ h using h.trans hy
  have hg : ∀ᶠ s in 𝓝 t, a ∈ pal O (x+dir s) ∧ b ∈ pal O (x+dir s) := by
    filter_upwards [hloc] with s hs
    have ed : dist (x+dir s) x = 1 := by simp [dist_eq_norm]
    constructor
    · by_contra hn
      apply singleton_excludes ho hd hp (i := b) (y := x) _ ed hc.2.1
      intro i hi; rcases (show i=a ∨ i=b from hs hi) with rfl|rfl
      · exact (hn hi).elim
      · rfl
    · by_contra hn
      apply singleton_excludes ho hd hp (i := a) (y := x) _ ed hc.1
      intro i hi; rcases (show i=a ∨ i=b from hs hi) with rfl|rfl
      · rfl
      · exact (hn hi).elim
  have hanti : dir (t+Real.pi) = -dir t := by
    apply Complex.ext <;> simp [Real.cos_add, Real.sin_add]
  have hcont : Continuous (fun v : ℝ ↦ x+dir t+dir v) := by fun_prop
  have htend : Tendsto (fun v : ℝ ↦ x+dir t+dir v) (𝓝 (t+Real.pi)) (𝓝 x) := by
    simpa [hanti] using hcont.tendsto (t+Real.pi)
  obtain ⟨l,r,hlr,hs⟩ := (htend.eventually (near_pal O x)).exists_Ioo_subset
  obtain ⟨v,hv,hv'⟩ := exists_between (show max l t < t+Real.pi by exact max_lt hlr.1 (by linarith [Real.pi_pos]))
  have htrans : Real.sin (t-v) ≠ 0 := by
    rw [← neg_sub v t, Real.sin_neg, neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [le_max_right l t]) (by linarith)).ne'
  obtain ⟨j,hj⟩ := has_label O hd (x+dir t+dir v)
  rcases hc.2.2 j (hs ⟨(le_max_left _ _).trans_lt hv, hv'.trans hlr.2⟩ hj) with ha|hb
  · exact arc_sum_exclusion (ho a) (hp a) (hg.mono fun _ h ↦ h.1) htrans (ha ▸ hj)
  · exact arc_sum_exclusion (ho b) (hp b) (hg.mono fun _ h ↦ h.2) htrans (hb ▸ hj)

/-- Pass to a link limit by translating the potential conflicting neighbor
with the clean center. The binary cap is an ambient open condition. -/
theorem link_excludes {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {a b : Fin 5} {z y : ℂ} (hc : (planeLink O z).Adj a b) (he : dist z y = 1) : ¬ pal O y ⊆ {a,b} := by
  intro hy
  have ht : Tendsto (fun x : ℂ ↦ y+(x-z)) (𝓝 z) (𝓝 y) := by
    simpa using (show Continuous (fun x : ℂ ↦ y+(x-z)) by fun_prop).tendsto z
  obtain ⟨x,hx,hx'⟩ := ((mem_closure_iff_frequently.mp hc.2).and_eventually (ht.eventually (near_pal O y))).exists
  exact clean_excludes ho hd hp hx (by simpa [dist_eq_norm, show x-(y+(x-z))=z-y by abel] using he) (hx'.trans hy)

#print axioms clean_excludes
#print axioms link_excludes
end HNTop.Triangle
