import Submission.Geometry.Basic

/-! # Regular trace poses and finite readings of closure lists -/
namespace Erdos508.Geometry
open Set Filter Topology

/-- Pull the neighborhood along multiplication by a fixed turn. -/
theorem eventually_turn_iff (t : Circle) (P : Circle → Prop) :
    (∀ᶠ s in 𝓝 1, P (s*t)) ↔ ∀ᶠ s in 𝓝 t, P s := by
  change (∀ᶠ s in Filter.map (Homeomorph.mulRight t) (𝓝 1), P s) ↔ _
  rw [(Homeomorph.mulRight t).map_nhds_eq]; simp

theorem Cover.regularAt_turn_iff (C : Cover) (x p : ℂ) (t : Circle) :
    C.RegularAt x ((t:ℂ)*p) ↔ ∀ᶠ s : Circle in 𝓝 t, C.L (x+(s:ℂ)*p) = C.L (x+(t:ℂ)*p) := by
  simpa only [RegularAt, Circle.coe_mul, mul_assoc] using
    eventually_turn_iff t (fun s => C.L (x+(s:ℂ)*p) = C.L (x+(t:ℂ)*p))

theorem Cover.arc_turn_iff (C : Cover) (x p : ℂ) (t : Circle) (i : Fin 5) :
    C.Arc x ((t:ℂ)*p) i ↔ ∀ᶠ s : Circle in 𝓝 t, i ∈ C.L (x+(s:ℂ)*p) := by
  simpa only [Arc, Circle.coe_mul, mul_assoc] using eventually_turn_iff t (fun s => i ∈ C.L (x+(s:ℂ)*p))

/-- The regular turns for a fixed address are residual (in fact open dense). -/
theorem Cover.eventually_regular (C : Cover) (x p : ℂ) :
    ∀ᶠ t : Circle in residual Circle, C.RegularAt x ((t:ℂ)*p) := by
  let g := fun t : Circle => x+(t:ℂ)*p
  have hc : Continuous g := by dsimp [g]; fun_prop
  let A := fun i => g ⁻¹' C.F i
  have hA (i : Fin 5) : IsClosed (A i) := isClosed_closure.preimage hc
  have hf (i : Fin 5) : ∀ᶠ t : Circle in residual Circle, t ∉ frontier (A i) := by
    apply residual_of_dense_open isClosed_frontier.isOpen_compl
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (hA i), compl_empty]
  filter_upwards [Filter.eventually_all.mpr hf] with t ht
  apply (C.regularAt_turn_iff ..).mpr
  have hem (i : Fin 5) : ∀ᶠ s in 𝓝 t, s ∈ A i ↔ t ∈ A i := by
    by_cases hh : t ∈ A i
    · have hi : t ∈ interior (A i) := by rw [← self_sdiff_frontier]; exact ⟨hh, ht i⟩
      have he : ∀ᶠ s in 𝓝 t, s ∈ A i := mem_interior_iff_mem_nhds.mp hi
      exact he.mono fun _ h => iff_of_true h hh
    · have he : ∀ᶠ s in 𝓝 t, s ∉ A i := (hA i).isOpen_compl.mem_nhds hh
      exact he.mono fun _ h => iff_of_false h hh
  exact (Filter.eventually_all.mpr hem).mono (fun _ h => Finset.ext (fun i => C.mem_L.trans ((h i).trans C.mem_L.symm)))

/-- Residual tests can be imposed in any neighborhood of any turn. -/
theorem frequently_of_residual {X : Type*} [TopologicalSpace X] [BaireSpace X] (x : X)
    {P : X → Prop} (h : ∀ᶠ s in residual X, P s) : ∃ᶠ s in 𝓝 x, P s :=
  mem_closure_iff_frequently.mp ((dense_of_mem_residual h) x)

/-- A common small translation lets us label any finite drawing compatibly
with these lists, retaining all its actual unit bars. -/
theorem Cover.read (C : Cover) {ι : Type*} [Finite ι] (p : ι → ℂ) :
    ∃ c : ι → Fin 5, (∀ j, c j ∈ C.L (p j)) ∧ ∀ j k, dist (p j) (p k) = 1 → c j ≠ c k := by
  classical
  have hu : Dense (⋃ i, C.U i) := by
    intro x; rw [closure_iUnion_of_finite, mem_iUnion]; exact C.covers x
  have ho : IsOpen (⋃ i, C.U i) := isOpen_iUnion C.opened
  have hg (j : ι) : ∀ᶠ h : ℂ in residual ℂ, p j+h ∈ ⋃ i, C.U i :=
    residual_of_dense_open (ho.preimage (continuous_const.add continuous_id)) (hu.preimage ((Homeomorph.addLeft (p j)).isOpenMap))
  have hnear (j : ι) : ∀ᶠ h : ℂ in 𝓝 0, C.L (p j+h) ⊆ C.L (p j) := by
    apply Filter.Tendsto.eventually _ (C.upper (p j))
    have h : Tendsto (fun h : ℂ => p j+h) (𝓝 0) (𝓝 (p j+0)) := (show Continuous (fun h : ℂ => p j+h) by fun_prop).continuousAt
    rwa [add_zero] at h
  obtain ⟨h,hg,hnear⟩ := ((frequently_of_residual 0 (Filter.eventually_all.mpr hg)).and_eventually
    (Filter.eventually_all.mpr hnear)).exists
  choose c hmem using fun j => mem_iUnion.mp (hg j)
  exact ⟨c, fun j => hnear j (C.mem_L.mpr (subset_closure (hmem j))), fun j k hd e =>
    C.indep _ _ (hmem j) _ (e ▸ hmem k) (by simpa using hd)⟩

/-- An open endpoint cannot be unit distant from the closure of its own name. -/
theorem Cover.no_open_closure (C : Cover) {i} {x y : ℂ} (hx : x ∈ C.U i) (hy : y ∈ C.F i) :
    dist x y ≠ 1 := by
  have hf := mem_closure_iff_frequently.mp hy
  have hn : ∀ᶠ z in 𝓝 y, x+(z-y) ∈ C.U i := by
    apply Filter.Tendsto.eventually _ ((C.opened i).mem_nhds hx)
    have h : Tendsto (fun z : ℂ => x+(z-y)) (𝓝 y) (𝓝 (x+(y-y))) := (show Continuous (fun z : ℂ => x+(z-y)) by fun_prop).continuousAt
    rwa [sub_self, add_zero] at h
  obtain ⟨z,hz,hz'⟩ := (hf.and_eventually hn).exists
  exact fun e => C.indep _ _ hz' _ hz (by rw [dist_eq_norm] at *; rwa [show x+(z-y)-z = x-y by ring])

theorem Cover.pins (C : Cover) : C.Pins := by
  suffices dir : ∀ x y : ℂ, dist x y = 1 → (C.L x).card = 1 → Disjoint (C.L x) (C.L y) by
    rintro x y hd (h|h)
    · exact dir x y hd h
    · exact (dir y x (by rwa [dist_comm]) h).symm
  intro x y hd hh
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hh
  rw [hi, Finset.disjoint_singleton_left]
  intro hiy
  have hf := mem_closure_iff_frequently.mp (C.mem_L.mp hiy)
  have hn : ∀ᶠ z in 𝓝 y, C.L (x+(z-y)) ⊆ {i} := by
    rw [← hi]; apply Filter.Tendsto.eventually _ (C.upper x)
    have h : Tendsto (fun z : ℂ => x+(z-y)) (𝓝 y) (𝓝 (x+(y-y))) := (show Continuous (fun z : ℂ => x+(z-y)) by fun_prop).continuousAt
    rwa [sub_self, add_zero] at h
  obtain ⟨z,hz,hz'⟩ := (hf.and_eventually hn).exists
  obtain ⟨j,hj⟩ := C.nonempty (x+(z-y)); have ej : j=i := Finset.mem_singleton.mp (hz' hj)
  exact C.no_open_closure hz (C.mem_L.mp (ej ▸ hj)) (by rw [dist_comm,dist_eq_norm]; rwa [show x+(z-y)-z=x-y by ring, ← dist_eq_norm])

end Erdos508.Geometry
