import Submission.LittleChart

/-! Finite-height capture. -/
set_option linter.style.openClassical false

noncomputable section
open Filter Finset
open scoped Classical
namespace Erdos104.LittleDrawing
open LittleTiles
variable {ι R : Type*} [Ring R] (u : Ultrafilter ι)

abbrev SliceField (u : Ultrafilter ι) (R : Type*) := Germ (u : Filter ι) R

def liftPlane (p : ι → Plane R) : Plane (SliceField u R) :=
  (Germ.ofFun fun i => (p i).1, Germ.ofFun fun i => (p i).2)

def readPlane (i : ι) (a : Plane (SliceField u R)) : Plane R :=
  (Quotient.out a.1 i, Quotient.out a.2 i)

omit [Ring R] in
@[simp] theorem lift_readPlane (a : Plane (SliceField u R)) :
    liftPlane u (fun i => readPlane u i a) = a := Prod.ext (Quotient.out_eq _) (Quotient.out_eq _)

private lemma eq_test {X : Type*} (f g : ι → X) : ∀ᶠ i in u,
    (f i = g i ↔ (Germ.ofFun f : SliceField u X) = Germ.ofFun g) := by
  by_cases he : (Germ.ofFun f : SliceField u X) = Germ.ofFun g
  · exact (Germ.coe_eq.mp he).mono fun i hi => iff_of_true hi he
  · have hn := Ultrafilter.eventually_not.mpr (mt Germ.coe_eq.mpr he)
    exact hn.mono fun i hi => iff_of_false hi he

omit [Ring R] in
theorem eq_plane_test (p q : ι → Plane R) :
    ∀ᶠ i in u, (p i = q i ↔ liftPlane u p = liftPlane u q) := by
  filter_upwards [eq_test u (fun i => (p i).1) (fun i => (q i).1),
    eq_test u (fun i => (p i).2) (fun i => (q i).2)] with i hi hj
  rw [Prod.ext_iff (x:=p i) (y:=q i), Prod.ext_iff (x:=liftPlane u p) (y:=liftPlane u q)]
  exact hi.and hj

omit [Ring R] in

theorem liftPlane_injOn {A : Type*} (a : ι → A → Plane R) {S : Set A}
    (hi : ∀ᶠ i in u, Set.InjOn (a i) S) : Set.InjOn (fun z => liftPlane u (fun i => a i z)) S := by
  intro v hv b hb he
  obtain ⟨i,his,eq⟩ := (hi.and (eq_plane_test u (fun i => a i v) (fun i => a i b))).exists
  exact his hv hb (eq.mpr he)

theorem unit_test (p q : ι → Plane R) : ∀ᶠ i in u,
    (sqDist (p i) (q i) = 1 ↔ sqDist (liftPlane u p) (liftPlane u q) = 1) :=
  eq_test u (fun i => sqDist (p i) (q i)) (fun _ => 1)

theorem eventually_exact_of_rep (S : Finset (Plane (SliceField u R)))
    (read : ι → Plane (SliceField u R) → Plane R)
    (rep : ∀ a ∈ S, liftPlane u (fun i => read i a) = a) :
    ∀ᶠ i in u, Set.InjOn (read i) ↑S ∧ ∀ a ∈ S, ∀ b ∈ S,
      (sqDist (read i a) (read i b) = 1 ↔ sqDist a b = 1) := by
  have test : ∀ᶠ i in u, ∀ a ∈ S, ∀ b ∈ S,
      (read i a = read i b ↔ a = b) ∧ (sqDist (read i a) (read i b) = 1 ↔ sqDist a b = 1) := by
    apply (eventually_all_finset S).mpr; intro a ha
    apply (eventually_all_finset S).mpr; intro b hb
    filter_upwards [eq_plane_test u (fun i => read i a) (fun i => read i b),
      unit_test u (fun i => read i a) (fun i => read i b)] with i he hu
    simpa only [rep a ha,rep b hb] using And.intro he hu
  exact test.mono fun _ ht => ⟨fun _ ha _ hb => (ht _ ha _ hb).1.mp,
    fun a ha b hb => (ht a ha b hb).2⟩

theorem eventually_exact (S : Finset (Plane (SliceField u R))) :
    ∀ᶠ i in u, Set.InjOn (readPlane (R:=R) u i) ↑S ∧ ∀ a ∈ S, ∀ b ∈ S,
      (sqDist (readPlane u i a) (readPlane u i b) = 1 ↔ sqDist a b = 1) :=
  eventually_exact_of_rep u S _ fun a _ => lift_readPlane u a

variable {E V : Type*} {P : Finset V} {T : Finset E} {w : E → Fin 3 → V}

theorem Drawing.eventually_draw (d : Drawing (SliceField u R) P T w) : ∀ᶠ i in u,
    ∃ D : Drawing R P T w, D.site = readPlane u i ∘ d.site ∧ D.center = readPlane u i ∘ d.center ∧
      ∀ e ∈ T, ∀ v ∈ P, (sqDist (D.center e) (D.site v) = 1 ↔ sqDist (d.center e) (d.site v) = 1) := by
  let S := P.image d.site ∪ T.image d.center
  have hs {v} (hv : v ∈ P) : d.site v ∈ S := mem_union_left _ (mem_image_of_mem _ hv)
  have hc {e} (he : e ∈ T) : d.center e ∈ S := mem_union_right _ (mem_image_of_mem _ he)
  filter_upwards [eventually_exact u S] with i hi
  have ei := hi.1
  have eq := hi.2
  let D : Drawing R P T w := {
    site := readPlane u i ∘ d.site
    center := readPlane u i ∘ d.center
    sites_inj := ei.comp d.sites_inj (fun _ hv => hs hv)
    centers_inj := ei.comp d.centers_inj (fun _ he => hc he)
    slots_inj := d.slots_inj
    slots_mem := d.slots_mem
    unit := fun e he j => (eq _ (hc he) _ (hs (d.slots_mem e he j))).mpr (d.unit e he j) }
  exact ⟨D,rfl,rfl,fun _ he _ hv => eq _ (hc he) _ (hs hv)⟩

theorem localize_germ (d : Drawing (SliceField u ℝ) P T w) {K n r : ℕ}
    (hK : 1 ≤ K) (hn : P.card ≤ n) (hd : n^2 ≤ K*T.card) (hr : 0 < r) (hrn : r ≤ n) :
    Nonempty (Packet T w r (siteFactor K) (massFactor K)) := by
  obtain ⟨_,D,-⟩ := (d.eventually_draw u).exists
  exact localize_real D hK hn hd hr hrn

def recip (δ : ℝ) : ℕ := max 1 ⌈δ⁻¹⌉₊

def Drawing.map {S : Type*} [Ring S] (d : Drawing R P T w) (φ : R →+* S) (hφ : Function.Injective φ) :
    Drawing S P T w where
  site := Prod.map φ φ ∘ d.site
  center := Prod.map φ φ ∘ d.center
  sites_inj := (Prod.map_injective.mpr ⟨hφ, hφ⟩).injOn.comp d.sites_inj (Set.mapsTo_univ ..)
  centers_inj := (Prod.map_injective.mpr ⟨hφ, hφ⟩).injOn.comp d.centers_inj (Set.mapsTo_univ ..)
  slots_inj := d.slots_inj
  slots_mem := d.slots_mem
  unit e he i := by simpa [sqDist] using congrArg φ (d.unit e he i)

theorem localize_via_germ (d : Drawing R P T w) (φ : R →+* SliceField u ℝ) (hφ : Function.Injective φ)
    {K n r : ℕ} (hK : 1 ≤ K) (hn : P.card ≤ n) (hd : n^2 ≤ K*T.card) (hr : 0 < r) (hrn : r ≤ n) :
    Nonempty (Packet T w r (siteFactor K) (massFactor K)) :=
  localize_germ u (d.map φ hφ) hK hn hd hr hrn

end Erdos104.LittleDrawing
