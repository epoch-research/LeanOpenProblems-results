import Submission.ForestPatchSupport
import Submission.Dust17

namespace HN.ForestPatch
open Set Metric Filter
open scoped Topology
open HN.ForestFill (Δ Carried)
noncomputable section
variable {V X : Type*} [Fintype V] [MetricSpace X]

abbrev mask (F : V → Set X) (x : X) : Set V := {i | x ∈ F i}

/-- The graph of two-tag contacts accumulating at `x`. -/
def honest (F : V → Set X) (x : X) : SimpleGraph V where
  Adj i j := i ≠ j ∧ x ∈ closure {y | mask F y = ({i,j} : Set V)}
  symm := ⟨fun i j h => ⟨h.1.symm,by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma local_patch (F : V → Set X) (hF : ∀ v, IsClosed (F v)) (x : X)
    {ε : ℝ} (hε : 0 < ε) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ ball x ε ∧
      (∀ y ∈ W, mask F y ⊆ mask F x) ∧
      (∀ y ∈ W, ∀ i j, i ≠ j → mask F y = {i,j} → (honest F x).Adj i j) := by
  classical
  have hsub : ∀ᶠ y in 𝓝 x, mask F y ⊆ mask F x := by
    change ∀ᶠ y in 𝓝 x, ∀ i, y ∈ F i → x ∈ F i
    apply eventually_all.mpr; intro i
    by_cases h : x ∈ F i
    · exact Eventually.of_forall (fun _ _ => h)
    · filter_upwards [(hF _).isOpen_compl.mem_nhds h] with z hz hz'
      exact (hz hz').elim
  have hadj : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → mask F y = {i,j} → (honest F x).Adj i j := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    by_cases h : x ∈ closure {y | mask F y = ({i,j} : Set V)}
    · exact Eventually.of_forall (fun _ hne _ => ⟨hne,h⟩)
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z hz _ hm
      exact (hz (subset_closure hm)).elim
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp (hsub.and hadj)
  refine ⟨ball x (min s ε),isOpen_ball,mem_ball_self (lt_min hs hε),ball_subset_ball (min_le_right ..),?_,?_⟩
  · intro y hy; exact (hs' (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left ..))).1
  · intro y hy; exact (hs' (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left ..))).2

private lemma paste_finite {ι Y : Type*} [Finite ι] [TopologicalSpace Y]
    (A : ι → Set X) (hA : ∀ i, IsClosed (A i)) (hc : ∀ x, ∃ i, x ∈ A i)
    (f : ι → X → Y) (hf : ∀ i, Continuous (f i))
    (he : ∀ i j x, x ∈ A i → x ∈ A j → f i x = f j x) :
    ∃ g : X → Y, Continuous g ∧ ∀ i x, x ∈ A i → g x = f i x := by
  choose i hi using hc
  let g (x : X) := f (i x) x
  have hg (j : ι) (x : X) (hx : x ∈ A j) : g x = f j x := he _ _ _ (hi x) hx
  refine ⟨g,?_,hg⟩
  rw [continuous_iff_isClosed]
  intro C hC
  have heq : g ⁻¹' C = ⋃ a, A a ∩ (f a ⁻¹' C) := by
    ext x; constructor
    · intro hx; exact mem_iUnion.mpr ⟨i x,hi x,hx⟩
    · intro hx; obtain ⟨a,ha,ha'⟩ := mem_iUnion.mp hx
      change g x ∈ C; rw [hg a x ha]; exact ha'
  rw [heq]; exact isClosed_iUnion_of_finite (fun a => (hA _).inter (hC.preimage (hf _)))

/-- A compact window with zero-dimensional triple locus and no cyclic honest
contacts admits a two-tag continuous partition subordinate to any prescribed
thickenings of the original closed supports. `T` may be any compact totally
disconnected superset of all triple overlaps on which the graph is acyclic. -/
theorem fill [CompactSpace X] (F : V → Set X) (hF : ∀ v, IsClosed (F v))
    (hcov : ∀ x, ∃ i, x ∈ F i) (T : Set X) (ht : IsCompact T) (hd : IsTotallyDisconnected T)
    (hpair : ∀ x ∉ T, ∃ a b : V, mask F x ⊆ {a,b}) (hac : ∀ x ∈ T, (honest F x).IsAcyclic)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Δ V, Continuous g ∧
      (∀ x, ∃ a b : V, ∀ j, g x j ≠ 0 → j = a ∨ j = b) ∧
      ∀ x i, g x i ≠ 0 → x ∈ thickening ε (F i) := by
  classical
  choose W hw houver hball hfce hadj using fun x : T => local_patch F hF x.val hε
  obtain ⟨n,D,p,d,hd₀,hDt,_,hsafe,hdis⟩ := HN.Dust.compact_dust_neighborhoods ht hd W hw (by
    intro x hx; exact mem_iUnion.mpr ⟨⟨x,hx⟩,houver _⟩)
  let C (k : Fin n) := cthickening d (D k)
  let K : Set X := (⋃ k, thickening d (D k))ᶜ
  have hcK : IsClosed K := (isOpen_iUnion fun _ => isOpen_thickening).isClosed_compl
  have hcC (k : Fin n) : IsClosed (C k) := isClosed_cthickening
  have hKT {x : X} (hx : x ∈ K) : x ∉ T := by
    rw [← hDt]; intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact hx (mem_iUnion.mpr ⟨k,self_subset_thickening hd₀ _ hk⟩)
  have hCvr (x : X) : x ∈ K ∨ ∃ k, x ∈ C k := by
    by_cases h : x ∈ K; · exact .inl h
    obtain ⟨k,hk⟩ := mem_iUnion.mp (not_not.mp h)
    exact Or.inr ⟨k,thickening_subset_cthickening _ _ hk⟩
  obtain ⟨r,hrpos,hrε,hrK,hrP⟩ := (show ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < ε ∧ (∀ y ∈ K, ∃ w ∈ K, ∀ i, y ∈ thickening r (F i) → w ∈ F i) ∧
      ∀ k, ∀ y ∈ K ∩ C k, ∃ w ∈ K ∩ C k, ∀ i, y ∈ thickening r (F i) → w ∈ F i from
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds).and
      ((uniform_cap hcK.isCompact F hF).and (eventually_all.mpr fun k =>
        uniform_cap ((hcK.inter (hcC k)).isCompact) F hF)))).exists
  obtain ⟨g,hg,hnear⟩ := approx_simplex F hcov hrpos
  choose R hR htag htwo hfix using fun k : Fin n =>
    forest_face (mask F (p k).val) (hcov _) (honest F (p k).val) (hac _ (p k).property)
  have freeze {k : Fin n} {x : X} (hx : x ∈ K ∩ C k) : R k (g x) = g x := by
    obtain ⟨w,hw,hcap⟩ := hrP k x hx
    have htagw {j : V} (hj : g x j ≠ 0) : j ∈ mask F w := hcap j (hnear x j hj)
    have hwW : w ∈ W (p k) := hsafe k hw.2
    refine hfix k _ (fun i hi => hfce _ _ hwW (htagw hi)) ?_
    intro i j hne hi hj
    refine hadj _ w hwW _ _ hne (Subset.antisymm ?_ (insert_subset (htagw hi) (singleton_subset_iff.mpr (htagw hj))))
    obtain ⟨a,b,hab⟩ := hpair w (hKT hw.1)
    have hi' := hab (htagw hi); have hj' := hab (htagw hj)
    simp only [mem_insert_iff,mem_singleton_iff] at hi' hj'
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp_all [pair_comm]
  let A : Option (Fin n) → Set X := Option.elim' K C
  let f : Option (Fin n) → X → Δ V := Option.elim' g (fun k x => R k (g x))
  obtain ⟨g',hcont,heq⟩ := paste_finite A (fun i => Option.recOn i hcK hcC) (fun x => by
    rcases hCvr x with hx | ⟨k,hk⟩
    · exact ⟨none,hx⟩
    · exact ⟨some k,hk⟩) f (fun i => Option.recOn i hg (fun k => (hR k).comp hg)) (by
    intro i j x hi hj
    cases i with
    | none => cases j with
      | none => rfl
      | some j => exact (freeze ⟨hi,hj⟩).symm
    | some i => cases j with
      | none => exact freeze ⟨hj,hi⟩
      | some j =>
        obtain rfl | h := eq_or_ne i j
        · rfl
        · exact (Set.disjoint_left.mp (hdis h) hi hj).elim)
  refine ⟨g',hcont,?_,?_⟩
  · intro x
    rcases hCvr x with hx | ⟨k,hk⟩
    · obtain ⟨w,hw,hts⟩ := hrK x hx
      obtain ⟨a,b,hab⟩ := hpair _ (hKT hw)
      refine ⟨a,b,fun j hj => ?_⟩
      rw [heq none x hx] at hj
      exact hab (hts j (hnear x j hj))
    · rw [heq (some k) x hk]; exact htwo _ _
  · intro x j hj
    rcases hCvr x with hx | ⟨k,hk⟩
    · rw [heq none x hx] at hj
      exact thickening_mono hrε.le _ (hnear _ _ hj)
    · rw [heq (some k) x hk] at hj
      exact mem_thickening_iff.mpr ⟨(p k).val, htag k _ _ hj, hball _ (hsafe _ hk)⟩

end
end HN.ForestPatch
