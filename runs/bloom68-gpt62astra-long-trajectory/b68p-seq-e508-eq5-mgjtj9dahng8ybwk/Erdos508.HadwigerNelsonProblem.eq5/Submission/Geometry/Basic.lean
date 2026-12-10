import FormalConjecturesUtil

/-! # Closure lists of open independent sets

No disjointness of the five open sets is required. In particular the lists
are incidence lists, not an assertion that the closures are independent.
-/
namespace Erdos508.Geometry
open Set Filter Topology

structure Cover where
  U : Fin 5 → Set ℂ
  opened : ∀ i, IsOpen (U i)
  indep : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≠ 1
  covers : ∀ x : ℂ, ∃ i, x ∈ closure (U i)

abbrev Mask := Finset (Fin 5)

def Cover.F (C : Cover) (i : Fin 5) := closure (C.U i)
noncomputable def Cover.L (C : Cover) (x : ℂ) : Mask := by classical exact Finset.univ.filter (x ∈ C.F ·)

@[simp] theorem Cover.mem_L (C : Cover) {x : ℂ} {i : Fin 5} : i ∈ C.L x ↔ x ∈ C.F i := by
  classical simp [L]

theorem Cover.nonempty (C : Cover) (x : ℂ) : (C.L x).Nonempty := by
  simpa only [Finset.Nonempty, C.mem_L, F] using C.covers x

theorem Cover.upper (C : Cover) (x : ℂ) : ∀ᶠ y in 𝓝 x, C.L y ⊆ C.L x := by
  have h (i : Fin 5) : ∀ᶠ y in 𝓝 x, i ∈ C.L y → i ∈ C.L x := by
    by_cases hi : i ∈ C.L x
    · exact .of_forall fun _ _ => hi
    · have hn : ∀ᶠ y in 𝓝 x, y ∈ (closure (C.U i))ᶜ := (isClosed_closure (s := C.U i)).isOpen_compl.mem_nhds (x := x) (by simpa [F] using hi)
      exact hn.mono fun _ hy h => False.elim (hy (C.mem_L.mp h))
  exact (Filter.eventually_all.mpr h).mono fun _ h _ => h _

/-- The given name persists on a relative angular neighborhood. -/
def Cover.Arc (C : Cover) (x p : ℂ) (i : Fin 5) :=
  ∀ᶠ s : Circle in 𝓝 1, i ∈ C.L (x+(s:ℂ)*p)

/-- The list is constant on a relative angular neighborhood. -/
def Cover.RegularAt (C : Cover) (x p : ℂ) :=
  ∀ᶠ s : Circle in 𝓝 1, C.L (x+(s:ℂ)*p) = C.L (x+p)

theorem Cover.RegularAt.arc {C : Cover} {x p : ℂ} (hr : C.RegularAt x p) {i : Fin 5}
    (hi : i ∈ C.L (x+p)) : C.Arc x p i := hr.mono fun _ e => e.symm ▸ hi

/-- Upper bound on the number of names on each locally constant trace. -/
def Cover.Small (C : Cover) := ∀ x p : ℂ, p ≠ 0 → C.RegularAt x p → (C.L (x+p)).card ≤ 2

/-- The opposite-cone bound at a multiple junction. -/
def Cover.Opposite (C : Cover) := ∀ x p : ℂ, 3 ≤ (C.L x).card → ‖p‖ = 1 →
  C.RegularAt x p → C.RegularAt x (-p) → 2 ≤ (C.L x \ (C.L (x+p) ∪ C.L (x+ -p))).card

/-- Binary coverage of a whole unit rim; both names may occur at a single point. -/
def Cover.PairAt (C : Cover) (a b : Fin 5) (x : ℂ) :=
  ∀ v : Circle, a ∈ C.L (x+(v:ℂ)) ∨ b ∈ C.L (x+(v:ℂ))

/-- Transverse contact from an arc into a second circle's angular shadow. -/
def Cover.Shadows (C : Cover) := ∀ (x p v : ℂ) (i : Fin 5),
  C.Arc x p i → ‖v‖ = 1 → (star p*v).im ≠ 0 → i ∉ C.L (x+p+v)

/-- Weak exclusion applying even on a tangential unit contact. -/
def Cover.Pins (C : Cover) := ∀ x y : ℂ, dist x y = 1 →
  (C.L x).card = 1 ∨ (C.L y).card = 1 → Disjoint (C.L x) (C.L y)

/-- A sixth turn, and its six powers with cyclic indices. -/
noncomputable def sixth : Circle := Circle.exp (Real.pi/3)
noncomputable def hex (j : Fin 6) : Circle := sixth ^ j.val

/-- The turn giving the unit crossbar between two synchronized satellite rims. -/
noncomputable def moser : Circle := ⟨⟨5/6, Real.sqrt 11/6⟩, mem_sphere_zero_iff_norm.mpr (by
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤11)])⟩

end Erdos508.Geometry
