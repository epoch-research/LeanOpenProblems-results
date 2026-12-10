import Submission.Proof.Work.SafeScene26

/-! # Native coordinate walls and uniform relations for finite probes

A gate lists distinct coordinates of an active projection in the original ambient
space. The polynomial is chosen *after* this list. On its zero wall it is the
number of active projections that strictly decreases; dimension need not drop.

The relation budget is chosen before the support, the coordinate list, the
threshold, and the finite probe. It comes from the dictionary of the entire
projected support, not an interpolation bound depending on the size of the probe.
-/

namespace Erdos1083

namespace Safe26
open RealRank

/-- Restriction cannot increase real coordinate-projection dimension. -/
theorem dim_mono26 {ι : Type*} [Fintype ι] {V T : Set (ι → ℝ)} (h : V ⊆ T) : dim V ≤ dim T :=
  Finset.sup_mono (active_mono h)


open MvPolynomial Finset RealRank
noncomputable section

variable {n h B D d : ℕ} {T : Set (Pt n)}

/-- Enlarge both the cardinality and the degree budget without changing tests. -/
theorem Format.mono (hT : Format T B) (hle : B ≤ D) : Format T D := by
  obtain ⟨A, hA⟩ := hT
  exact ⟨A, hA.card_le.trans hle, fun q hq => (hA.degree_le q hq).trans hle, hA.controls⟩

/-- Intersect with one real polynomial equation, counting at most one extra test. -/
theorem Format.inter_zero (hT : Format T D) {p : Poly n} (hp : p.totalDegree ≤ d) :
    Format {z | z ∈ T ∧ eval z p = 0} (max (D + 1) d) := by
  classical
  obtain ⟨A, hA⟩ := hT
  refine ⟨insert p A, ⟨(card_insert_le ..).trans ((Nat.succ_le_succ hA.card_le).trans
    (le_max_left ..)), ?_, ?_⟩⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp.trans (le_max_right ..)
    · exact (hA.degree_le q hq).trans ((Nat.le_succ D).trans (le_max_left ..))
  · intro x y hxy
    exact and_congr (hA.controls x y (fun q hq => hxy q (mem_insert_of_mem hq)))
      (RQE.Coeff.zero_iff_of_sign_eq (hxy p (mem_insert_self ..)))

/-- The native zero mask is the ambient zero mask of the renamed polynomial. -/
theorem Format.inter_native_zero (hT : Format T D) (e : Fin h ↪ Fin n) {g : Poly h}
    (hg : g.totalDegree ≤ d) : Format {z | z ∈ T ∧ eval (z ∘ e) g = 0} (max (D + 1) d) := by
  simpa only [eval_rename] using hT.inter_zero ((totalDegree_rename_le e g).trans hg)

/-- The enumerated coordinate subset is active on the support itself. In
particular its cardinality is exactly `h`, by injectivity. -/
def NativeGate (T : Set (Pt n)) (e : Fin h ↪ Fin n) : Prop := univ.map e ∈ active T

/-- Enumerate the subtype of the image using exactly the supplied order of slots. -/
private def slotEquiv (e : Fin h ↪ Fin n) : Fin h ≃ ↥(univ.map e) :=
  (Equiv.subtypeUnivEquiv (mem_univ (α := Fin h))).symm.trans (equivMap e univ)

theorem nativeGate_iff (e : Fin h ↪ Fin n) :
    NativeGate T e ↔ (interior (project e T)).Nonempty := by
  let J := univ.map e
  let H := (Homeomorph.piCongrLeft (Y := fun _ : J => ℝ) (slotEquiv e)).symm
  rw [NativeGate, mem_active]
  change (interior (project ((↑) : J → Fin n) T)).Nonempty ↔ _
  rw [← Set.image_nonempty (f := ⇑H), H.image_interior, project, Set.image_image]
  rfl

private theorem exists_native_gate_of_active (ha : (active T).Nonempty) :
    ∃ e : Fin (dim T) ↪ Fin n, NativeGate T e := by
  obtain ⟨J, hJ, hcard⟩ := exists_mem_eq_sup _ ha Finset.card
  have hc : J.card = dim T := hcard.symm
  refine ⟨(J.orderEmbOfFin hc).toEmbedding, ?_⟩
  rw [NativeGate, J.map_orderEmbOfFin_univ hc]
  exact hJ

/-- A maximal active coordinate gate, with the native arity definitionally `dim T`. -/
theorem exists_native_gate (hT : 0 < dim T) : ∃ e : Fin (dim T) ↪ Fin n, NativeGate T e := by
  apply exists_native_gate_of_active
  apply nonempty_iff_ne_empty.mpr
  intro he
  simp [dim, he] at hT

/-- Nonemptiness suffices even in dimension zero: the empty list is then active. -/
theorem exists_native_gate_of_nonempty (hT : T.Nonempty) :
    ∃ e : Fin (dim T) ↪ Fin n, NativeGate T e := by
  apply exists_native_gate_of_active
  refine ⟨∅, mem_active.mpr ?_⟩
  obtain ⟨z, hz⟩ := hT
  have he : project ((↑) : (∅ : Finset (Fin n)) → Fin n) T = Set.univ :=
    Set.eq_univ_of_forall (fun _ => ⟨z, hz, Subsingleton.elim _ _⟩)
  simp [OpenProjection, he]

/-- Progress on any restriction on which a nonzero polynomial of the listed
coordinates vanishes. The native polynomial, not an unrelated ambient one, is
renamed onto the subtype required by `RealRank.gate_progress`. -/
theorem NativeGate.progress_of_subset {e : Fin h ↪ Fin n} (he : NativeGate T e)
    {V : Set (Pt n)} (hV : V ⊆ T) {g : Poly h} (hg : g ≠ 0)
    (hz : ∀ z ∈ V, eval (z ∘ e) g = 0) : (active V).card < (active T).card := by
  let k := slotEquiv e
  apply gate_progress hV he (p := rename (⇑k) g) ((rename_eq_zero_iff_of_injective g k.injective).not.mpr hg)
  intro z hzV
  rw [eval_rename]
  exact hz z hzV

/-- Strict descent for the *whole* native wall, before any edge selection. -/
theorem NativeGate.progress {e : Fin h ↪ Fin n} (he : NativeGate T e) {g : Poly h} (hg : g ≠ 0) :
    (active {z | z ∈ T ∧ eval (z ∘ e) g = 0}).card < (active T).card :=
  he.progress_of_subset (fun _ hz => hz.1) hg (fun _ hz => hz.2)

/-- A native embedding with open image on `T` has arity at most `dim T`. -/
theorem arity_le_dim_of_open_project (e : Fin h ↪ Fin n) (ho : (interior (project e T)).Nonempty) :
    h ≤ dim T := by
  have hj : univ.map e ∈ active T := (nativeGate_iff e).mpr ho
  have hc : (univ.map e).card ≤ dim T := Finset.le_sup (f := Finset.card) hj
  simpa only [card_map, card_univ, Fintype.card_fin] using hc

/-- Uniform proper-trace relation budget. One nonzero equation works on the whole
probe for each requested `(t+1)`-tuple of slots. The support may be empty, and
neither the probe cardinality nor its coordinates enter the bound. -/
theorem uniform_projected_relations (n B : ℕ) :
    ∃ D : ℕ, ∀ U : Set (Pt n), Format U B → ∀ t : ℕ, dim U ≤ t →
      ∀ {h : ℕ} (e : Fin h ↪ Fin n) (P : Finset (Pt h)), (↑P : Set (Pt h)) ⊆ project e U →
        Relations P t D := by
  obtain ⟨C, H⟩ := RQE.uniform_format_projectDicts (Fin n) B
  refine ⟨C * C, ?_⟩
  intro U hU t ht h e P hP f
  let j := f.trans e
  have hi : ¬(interior (project j U)).Nonempty := fun ho =>
    (Nat.not_succ_le_self t) ((arity_le_dim_of_open_project j ho).trans ht)
  obtain ⟨A, hA, hc, hd⟩ := (H ℝ U hU).embedding j
  obtain ⟨q, hq, hdeg, hz⟩ := vanisher hA hi hd
  refine ⟨q, hq, hdeg.trans (Nat.mul_le_mul_right C hc), ?_⟩
  intro u hu
  obtain ⟨z, hzU, rfl⟩ := hP hu
  exact hz _ ⟨z, hzU, rfl⟩

/-- To use the relation budget for a packet probe it suffices to place each
selected original edge ending at `y` in the same support `U`. -/
theorem probe_subset_project {I X Y : Type*} {E : Finset I} {src : I → X} {dst : I → Y}
    {x : X → Pt n} {U : Set (Pt n)} (e : Fin h ↪ Fin n) {y : Y}
    (hU : ∀ z ∈ E, dst z = y → x (src z) ∈ U) :
    (↑(probe E src dst (fun s => x s ∘ e) y) : Set (Pt h)) ⊆ project e U := by
  classical
  intro u hu
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
  obtain ⟨hzE, hzy⟩ := mem_filter.mp hz
  exact ⟨x (src z), hU z hzE hzy, rfl⟩

end
end Safe26
end Erdos1083
