import Submission.FieldsHost

/-! The product ring modulo the ideal of families vanishing along an ultrafilter.
In particular the coordinate projection to this field is a surjective ring homomorphism. -/

namespace Erdos571.Work.Fields
open Filter

namespace Ultra
noncomputable section

variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, Field (F i)]

/-- Ideal of functions vanishing on a large set. -/
def ideal : Ideal (∀ i, F i) where
  carrier := {f | ∀ᶠ i in u, f i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with i hi hj
    simp [hi,hj]
  smul_mem' := by
    intro x y hy
    filter_upwards [hy] with i hi
    simp [hi]

instance : (ideal u F).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (show ∀ᶠ i in u, (1 : F i) = 0 from h).exists
    exact one_ne_zero hi
  · intro J x hIJ hxn hx
    have hx' : ∀ᶠ i in u, x i ≠ 0 := (Ultrafilter.eventually_not.mpr hxn)
    have hy : 1 - x⁻¹ * x ∈ ideal u F := by
      filter_upwards [hx'] with i hi
      simp [hi]
    simpa using J.add_mem (hIJ hy) (J.mul_mem_left x⁻¹ hx)

abbrev K := (∀ i, F i) ⧸ ideal u F

instance : Field (K u F) := Ideal.Quotient.field _

/-- The canonical projection, called `lim` for its commutation with algebraic operations. -/
def lim : (∀ i, F i) →+* K u F := Ideal.Quotient.mk _

theorem lim_surjective : Function.Surjective (lim u F) := Ideal.Quotient.mk_surjective

theorem lim_eq {x y : ∀ i, F i} : lim u F x = lim u F y ↔ ∀ᶠ i in u, x i = y i := by
  rw [lim, Ideal.Quotient.eq]
  change (∀ᶠ i in u, x i - y i = 0) ↔ _
  simp_rw [sub_eq_zero]

theorem lim_ev {I : Type*} [Fintype I] {a m : ℕ}
    (c : Fin a × (I → Fin m) → ∀ i, F i) (x : I → ∀ i, F i) (j : Fin a) :
    lim u F (fun i => Dimension.Ev (fun l => c l i) j (fun k => x k i)) =
      Dimension.Ev (fun l => lim u F (c l)) j (fun k => lim u F (x k)) := by
  classical
  simp only [Dimension.Ev_eq_sum, ← map_pow, ← map_prod, ← map_mul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Finset.prod_apply]

/-- On finite labels the ultrafilter chooses a unique eventually constant value. -/
def finiteLim {B : Type*} [Finite B] (f : ι → B) : B :=
  Classical.choose (Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall (f := (u : Filter ι)) fun i => (show ∃ b, f i = b from ⟨_,rfl⟩)))

theorem eventually_finiteLim {B : Type*} [Finite B] (f : ι → B) : ∀ᶠ i in u, f i = finiteLim u f :=
  Classical.choose_spec (Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall (f := (u : Filter ι)) fun i => (show ∃ b, f i = b from ⟨_,rfl⟩)))

variable {e d a m : ℕ}

/-- Transfer of a vertex with its side and its finite coordinate tuple. -/
def vlim (v : ∀ i, Vert e (F i)) : Vert e (K u F) :=
  (finiteLim u (fun i => (v i).1), fun j => lim u F (fun i => (v i).2 j))

theorem vlim_eq {v w : ∀ i, Vert e (F i)} : vlim u F v = vlim u F w ↔ ∀ᶠ i in u, v i = w i := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ (j : Fin e) : ∀ᶠ i in u, (v i).2 j = (w i).2 j :=
      (lim_eq ..).mp (congrArg (fun z : Vert e (K u F) => z.2 j) h)
    filter_upwards [eventually_finiteLim u (fun i => (v i).1), eventually_finiteLim u (fun i => (w i).1),
      eventually_all.mpr h₂] with i hv hw hi
    exact Prod.ext (hv.trans (h₁.trans hw.symm)) (funext hi)
  · intro h
    apply Prod.ext
    · obtain ⟨i,hi,hv,hw⟩ := (h.and ((eventually_finiteLim u (fun i => (v i).1)).and
          (eventually_finiteLim u (fun i => (w i).1)))).exists
      exact hv.symm.trans ((congrArg Prod.fst hi).trans hw)
    · funext j
      exact (lim_eq ..).mpr (h.mono fun i hi => congrArg (fun z : Vert e (F i) => z.2 j) hi)

private theorem vlim_left (x : ∀ i, Input e d → F i) : vlim u F (fun i => left (x i)) =
    left (fun j => lim u F (fun i => x i j)) := by
  refine Prod.ext ?_ rfl
  exact (eventually_finiteLim u (fun _ => false)).exists.choose_spec.symm

private theorem vlim_right (σ : Fin d ⊕ Fin a ≃ Fin e)
    (c : Label e d a m → ∀ i, F i) (x : ∀ i, Input e d → F i) :
    vlim u F (fun i => right σ (fun l => c l i) (x i)) =
      right σ (fun l => lim u F (c l)) (fun j => lim u F (fun i => x i j)) := by
  apply Prod.ext
  · exact (eventually_finiteLim u (fun _ => true)).exists.choose_spec.symm
  · funext j
    obtain ⟨j,rfl⟩ := σ.surjective j
    cases j with
    | inl j => simp [vlim]
    | inr j => simp [vlim, lim_ev]

/-- Transfer of adjacency, including the possibly reversed orientation of each edge. -/
theorem adj_vlim (σ : Fin d ⊕ Fin a ≃ Fin e) (c : Label e d a m → ∀ i, F i)
    (v w : ∀ i, Vert e (F i)) (h : ∀ i, (host σ (fun l => c l i)).Adj (v i) (w i)) :
    (host σ (fun l => lim u F (c l))).Adj (vlim u F v) (vlim u F w) := by
  choose x hx using h
  refine ⟨fun j => lim u F (fun i => x i j), Sym2.eq_iff.mpr ?_⟩
  have hh := Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (u : Filter ι)) fun i => Sym2.eq_iff.mp (hx i))
  rw [← vlim_left u F x, ← vlim_right u F σ c x]
  rcases hh with h | h
  · exact Or.inl ⟨(vlim_eq ..).mpr (h.mono (fun _ hi => hi.1)), (vlim_eq ..).mpr (h.mono (fun _ hi => hi.2))⟩
  · exact Or.inr ⟨(vlim_eq ..).mpr (h.mono (fun _ hi => hi.1)), (vlim_eq ..).mpr (h.mono (fun _ hi => hi.2))⟩

end
end Ultra
end Erdos571.Work.Fields
