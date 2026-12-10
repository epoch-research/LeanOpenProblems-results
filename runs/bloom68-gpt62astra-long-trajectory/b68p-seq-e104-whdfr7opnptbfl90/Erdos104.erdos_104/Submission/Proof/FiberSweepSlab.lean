import Submission.Proof.FiberSweepBreaks
import Submission.Proof.FiberSweepPersist
import Submission.Proof.FiberSweepHeight

/-! Finite-label neighborhood version of the broken-link estimate. In
particular the link predicate is CONSTANT on a regular interval. Labels can
exchange horizontal projection many times on different sheets; such
exchanges do not occur in the predicate or in its exceptional set. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Set Filter MvPolynomial Finset
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

/-- Test any collection of actual disjoint links on a nearby slice. Only
links which are absent at the center count. Uniform simultaneously over ALL
subsets and ALL choices of the links on the slice. -/
theorem nearby_bill {J : Type*} [Fintype J] (F : P4) (b : ℝ → ℝ×ℝ) (t₀ : ℝ) (a c : J → ℝ → ℝ×ℝ)
    (cb : ContinuousAt b t₀) (ca : ∀ j, ContinuousAt (a j) t₀) (cc : ∀ j, ContinuousAt (c j) t₀)
    (start : ∀ j, 0<eval (frame (b t₀) (a j t₀).1 (a j t₀).2) (pderiv 3 F))
    (stop : ∀ j, 0<eval (frame (b t₀) (c j t₀).1 (c j t₀).2) (pderiv 3 F))
    (lo hi R : ℝ) (E : Finset Point) (cover : ∀ u v, issues F lo hi (frame (b t₀) u v) → frame (b t₀) u v ∈ E)
    (quart : ∀ u v, eval (frame (b t₀) u v) F=0 → ¬(eval (frame (b t₀) u v) (jet 1 F)=0 ∧ eval (frame (b t₀) u v) (jet 2 F)=0 ∧ eval (frame (b t₀) u v) (jet 3 F)=0)) :
    ∀ᶠ t in 𝓝 t₀, ∀ S : Finset J, (∀ j ∈ S, ¬Nonempty (Link F (b t₀) (a j t₀) (c j t₀))) →
      ∀ L : ∀ j : S, Link F (b t) (a j t) (c j t), (∀ j u, (L j).v u ∈ Icc (-R) R) →
      (∀ (j k : S) u, j ≠ k → u ∈ Ioo (a j t).1 (c j t).1 → u ∈ Ioo (a k t).1 (c k t).1 → (L j).v u ≠ (L k).v u) →
      S.card ≤ 3*(E.filter fun x => (x 0,x 1)=b t₀).card := by
  rw [eventually_all]; intro S; by_contra h
  rw [not_eventually] at h; have freq := h; obtain ⟨s,lim,hs⟩ := exists_seq_forall_of_frequently freq
  simp only [not_forall,Classical.not_imp] at hs
  choose absence L bound sep big using hs
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have lim' := lim.mono_left (Ultrafilter.of_le atTop)
  have cnt := broken_links l F (fun i => b (s i)) (cb.tendsto.comp lim') (fun (j : S) i => a j (s i)) (fun (j : S) i => c j (s i))
    (fun j => a j t₀) (fun j => c j t₀) (fun j => (ca j).tendsto.comp lim') (fun j => (cc j).tendsto.comp lim')
    (fun j => start j) (fun j => stop j) (fun j i => L i j) (fun j i => bound i j) sep lo hi E cover quart (fun j => absence 0 j j.property)
  exact big 0 (by simpa using cnt)

/-- Link/order invariant on an entire regular slab, stated for two paths.
Finitely many pairs can be tested without multiplying the exceptional bill
by the number of pairs. The common height box is supplied by `height_bound`. -/
theorem slab_link (F : P4) (b a c : ℝ → ℝ×ℝ) (cb : Continuous b) (ca : Continuous a) (cc : Continuous c)
    {I : Set ℝ} (conn : IsPreconnected I) (lo hi R : ℝ)
    (rootA : ∀ t ∈ I, eval (frame (b t) (a t).1 (a t).2) F=0) (rootC : ∀ t ∈ I, eval (frame (b t) (c t).1 (c t).2) F=0)
    (posA : ∀ t ∈ I, 0<eval (frame (b t) (a t).1 (a t).2) (pderiv 3 F)) (posC : ∀ t ∈ I, 0<eval (frame (b t) (c t).1 (c t).2) (pderiv 3 F))
    (distinct : ∀ t ∈ I, a t≠c t) (safe : ∀ t ∈ I, ∀ u v, ¬issues F lo hi (frame (b t) u v))
    (box : ∀ t ∈ I, ∀ u ∈ Icc (a t).1 (c t).1, ∀ v, eval (frame (b t) u v) F=0 → v ∈ Icc (-R) R)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : Nonempty (Link F (b s) (a s) (c s)) ↔ Nonempty (Link F (b t) (a t) (c t)) := by
  let P (t : ℝ) := Nonempty (Link F (b t) (a t) (c t))
  let : PreconnectedSpace I := Subtype.preconnectedSpace conn
  have yes (z : I) (hz : P z) : ∀ᶠ w : I in 𝓝 z, P w := by
    obtain ⟨L⟩ := hz
    have ord : (a z).1<(c z).1 := L.ordered.lt_of_ne (by intro e; apply distinct _ z.property; refine Prod.ext e ?_; rw [←L.start,←L.stop,e])
    have near := (ca.fst.continuousAt.eventually_lt cc.fst.continuousAt ord).and (link_persists _ _ _ _ cb ca cc z L)
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually near] with w hw
    exact hw.2 hw.1.le (rootA w w.property) (rootC w w.property)
  have no (z : I) (hz : ¬P z) : ∀ᶠ w : I in 𝓝 z, ¬P w := by
    have cover (u v : ℝ) (h : issues F lo hi (frame (b z) u v)) := (safe z z.property u v h).elim (C := frame (b z) u v ∈ (∅ : Finset Point))
    have quart (u v : ℝ) (rt : eval (frame (b z) u v) F=0) : ¬(eval (frame (b z) u v) (jet 1 F)=0 ∧ eval (frame (b z) u v) (jet 2 F)=0 ∧ eval (frame (b z) u v) (jet 3 F)=0) :=
      fun eq => safe z z.property u v ⟨rt,eq.1,Or.inr (Or.inl eq.2.1)⟩
    have bill := nearby_bill F b z (fun _ : Unit => a) (fun _ => c) cb.continuousAt (fun _ => ca.continuousAt) (fun _ => cc.continuousAt)
      (fun _ => posA z z.property) (fun _ => posC z z.property) lo hi R ∅ cover quart
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually bill] with w hw
    rintro ⟨L⟩; have H := hw univ (fun _ _ => hz) (fun _ => L) (fun _ u => box w w.property _ ⟨le_max_left ..,max_le L.ordered (min_le_left ..)⟩ _ (L.zero u))
      (fun j k _ ne => (ne (Subsingleton.elim j k)).elim)
    simp at H
  have cl : IsClopen {z : I | P z} := ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr no),isOpen_iff_mem_nhds.mpr yes⟩
  have imp {j k : I} (hj : P j) : P k := by
    have all := cl.eq_univ ⟨j,hj⟩; exact (show k ∈ {z : I | P z} from all ▸ Set.mem_univ _)
  exact ⟨@imp ⟨s,hs⟩ ⟨t,ht⟩,@imp ⟨t,ht⟩ ⟨s,hs⟩⟩

end
end Research104.FiberSweep.Polar
