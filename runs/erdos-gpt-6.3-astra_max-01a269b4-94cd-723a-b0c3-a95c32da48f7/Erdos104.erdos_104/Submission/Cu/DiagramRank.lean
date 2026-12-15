import Submission.Cu.DiagramField

/-! The rank of a state is the dimension of the space of possible differential
values on its coordinates. Full rank over a larger field gives independent motion. -/

noncomputable section
namespace Erdos104.Cu.Extract
open Module

variable {K : Type} [Field K] [CharZero K]

def fixing (k : Subfield K) : Submodule K (Dr K) where
  carrier := {D | kill k D}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro D E hD hE x hx
    exact (Derivation.add_apply x).trans (by rw [hD x hx, hE x hx, add_zero])
  smul_mem' := by
    intro a D hD x hx
    rw [Derivation.smul_apply, hD x hx, smul_zero]

def values (k : Subfield K) (s : Slot → K) : fixing k →ₗ[K] (Slot → K) where
  toFun D i := D.val (s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dim (k : Subfield K) (s : Slot → K) := finrank K (values k s).range

variable {k l X Y Z : Subfield K} {s u : Slot → K} {d : ℕ}

theorem dim_bound (k : Subfield K) (s : Slot → K) : dim k s ≤ Fintype.card Slot := by
  rw [← finrank_pi K]
  exact (values k s).range.finrank_le

theorem range_mono (h : k ≤ l) (s : Slot → K) : (values l s).range ≤ (values k s).range := by
  rintro _ ⟨D,rfl⟩
  exact ⟨⟨D.val, fun x hx ↦ D.property x (h hx)⟩,rfl⟩

theorem dim_mono (h : k ≤ l) (s : Slot → K) : dim l s ≤ dim k s :=
  Submodule.finrank_mono (range_mono h s)

theorem dim_zero (h : Set.range s ⊆ k) : dim k s = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply LinearMap.range_eq_bot.mpr
  exact LinearMap.ext fun D ↦ funext fun i ↦ D.property _ (h (Set.mem_range_self i))

omit [CharZero K] in
/-- Inclusion of kernels gives a surjection on ranges. The space of all derivations
need not be finite dimensional. -/
private theorem rank_compare {M V : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f g : M →ₗ[K] V)
    (h : g.ker ≤ f.ker) : finrank K f.range ≤ finrank K g.range := by
  let q := g.ker.liftQ f.rangeRestrict (by rw [LinearMap.ker_rangeRestrict]; exact h)
  let p := q.comp g.quotKerEquivRange.symm.toLinearMap
  apply LinearMap.finrank_le_finrank_of_surjective (f := p)
  intro y
  obtain ⟨x,rfl⟩ := f.surjective_rangeRestrict y
  refine ⟨g.quotKerEquivRange (Submodule.Quotient.mk x), ?_⟩
  rw [show p = q.comp _ from rfl, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact Submodule.liftQ_apply _ _ _

theorem dim_le_of_kill (h : ∀ D : Dr K, kill k D → (∀ i, D (u i) = 0) → ∀ i, D (s i) = 0) :
    dim k s ≤ dim k u := by
  apply rank_compare
  intro D hu
  exact LinearMap.mem_ker.mpr (funext (h D.val D.property
    (fun i ↦ congrFun (LinearMap.mem_ker.mp hu) i)))

/-- Equality of dimensions means all the variations over `k` can still be made
while fixing `l`. Correct one derivation by such a variation to splice two given ones. -/
theorem separate_of_dim (h : k ≤ l) (hd : dim k s ≤ dim l s) : Separate k l (piece k s) := by
  have he := Submodule.eq_of_le_of_finrank_le (range_mono h s) hd
  refine ⟨h, le_piece, ?_⟩
  intro D E hD hE
  have hm : (fun i ↦ (E - D) (s i)) ∈ (values l s).range := by
    rw [he]
    refine ⟨⟨E-D, ?_⟩,rfl⟩
    intro x hx
    rw [Derivation.sub_apply, hE x hx, hD x hx, sub_zero]
  obtain ⟨F,hF⟩ := LinearMap.mem_range.mp hm
  refine ⟨F.val + D, fun x hx ↦ ?_, ?_⟩
  · rw [Derivation.add_apply, F.property x hx, zero_add]
  · have eq : kill (piece k s) (F.val + D - E) := by
      refine kill_piece.mpr ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
      · rw [Derivation.sub_apply, Derivation.add_apply, F.property x (h hx), hD x hx, hE x hx,
          add_zero, sub_zero]
      · have h' : F.val (s i) = E (s i) - D (s i) := congrFun hF i
        rw [Derivation.sub_apply, Derivation.add_apply, h', sub_add_cancel, sub_self]
    exact fun x hx ↦ sub_eq_zero.mp (eq x hx)

theorem dim_of_separate (h : Separate k l (piece k s)) : dim k s ≤ dim l s := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨D,rfl⟩
  obtain ⟨F,hl,hs⟩ := h.2.2 0 D.val (fun _ _ ↦ rfl) D.property
  exact ⟨⟨F, fun x hx ↦ hl x hx⟩, funext fun i ↦ hs _ (mem_piece k s i)⟩

theorem separate_flip (h : Separate k X Y) : Separate k Y X := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro D E hD hE
  obtain ⟨F,hx,hy⟩ := h.2.2 E D hE hD
  exact ⟨F,hy,hx⟩

theorem separate_reduce (h : Separate k l Z) (hX : k ≤ X)
    (hl : ∀ D, kill l D → kill X D) : Separate k X Z := by
  refine ⟨hX,h.2.1,?_⟩
  intro D E hD hE
  obtain ⟨F,hf,hz⟩ := h.2.2 D E hD hE
  have hd := hl (F-D) (fun x hx ↦ sub_eq_zero.mpr (hf x hx))
  exact ⟨F,fun x hx ↦ sub_eq_zero.mp (hd x hx),hz⟩

/-- If `s` can vary freely over `X`, and is determined by `X` and `u`, then `u`
allows at least as many variations over `X`. -/
theorem transfer (h : Separate k X (piece k s)) (hs : d ≤ dim k s)
    (det : ∀ D, kill X D → kill (piece k u) D → kill (piece k s) D) : d ≤ dim X u := by
  refine (hs.trans (dim_of_separate h)).trans (dim_le_of_kill ?_)
  intro D hx hu
  exact (kill_piece.mp (det D hx (kill_piece.mpr ⟨fun x hz ↦ hx x (h.1 hz),hu⟩))).2

variable {x y z v w r : Slot → K}

/-- All sides of a triangle of full-rank independent inputs have full rank,
and either input is independent of the output. -/
theorem exchange (h : Tri (piece k x) (piece k y) (piece k u))
    (hxy : Separate k (piece k x) (piece k y))
    (hx : d ≤ dim k x) (hy : d ≤ dim k y) (hu : dim k u ≤ d) :
    d ≤ dim k u ∧ Separate k (piece k x) (piece k u) ∧ Separate k (piece k y) (piece k u) := by
  have ax : d ≤ dim (piece k x) u := transfer hxy hy fun D a b ↦ (h D).2.2 b a
  have ay : d ≤ dim (piece k y) u := transfer (separate_flip hxy) hx fun D ↦ (h D).2.1
  exact ⟨ax.trans (dim_mono le_piece u), separate_of_dim le_piece (hu.trans ax),
    separate_of_dim le_piece (hu.trans ay)⟩

/-- The last input was chosen independent of a common overfield of the first two.
The three lower triangles and the triangle on `u,z` supply the remaining separations. -/
theorem cube_of_ranks
    (xy : Tri (piece k x) (piece k y) (piece k u))
    (xz : Tri (piece k x) (piece k z) (piece k v))
    (yz : Tri (piece k y) (piece k z) (piece k w))
    (uz : Tri (piece k u) (piece k z) (piece k r))
    (vy : Tri (piece k v) (piece k y) (piece k r))
    (wx : Tri (piece k w) (piece k x) (piece k r))
    (hx : d ≤ dim k x) (hy : d ≤ dim k y) (hz : d ≤ dim k z)
    (hu : dim k u ≤ d) (hv : dim k v ≤ d) (hw : dim k w ≤ d) (hr : dim k r ≤ d)
    (sx : piece k x ≤ l) (sy : piece k y ≤ l)
    (hxy : Separate k (piece k x) (piece k y)) (hlz : Separate k l (piece k z)) :
    Cube k (piece k x) (piece k y) (piece k z) (piece k u) (piece k v) (piece k w) (piece k r) := by
  have fx (D : Dr K) (h : kill l D) : kill (piece k x) D := fun a ha ↦ h a (sx ha)
  have fy (D : Dr K) (h : kill l D) : kill (piece k y) D := fun a ha ↦ h a (sy ha)
  have fu (D : Dr K) (h : kill l D) := (xy D).1 (fx D h) (fy D h)
  have p := exchange xy hxy hx hy hu
  refine ⟨⟨le_piece,le_piece,le_piece,le_piece,le_piece,le_piece,le_piece⟩, ?_,
    xy,xz,yz,uz,vy,wx,p.2,
    (exchange xz (separate_reduce hlz le_piece fx) hx hz hv).2,
    (exchange yz (separate_reduce hlz le_piece fy) hy hz hw).2,
    (exchange uz (separate_reduce hlz le_piece fu) p.1 hz hr).2⟩
  intro D E F hD hE hF
  obtain ⟨P,px,py⟩ := hxy.2.2 D E hD hE
  have hp : kill k P := fun a ha ↦ (px a (hxy.1 ha)).trans (hD a ha)
  obtain ⟨G,gl,gz⟩ := hlz.2.2 P F hp hF
  exact ⟨G, fun a ha ↦ (gl a (sx ha)).trans (px a ha),
    fun a ha ↦ (gl a (sy ha)).trans (py a ha), gz⟩

end Erdos104.Cu.Extract
