import Submission.AlgebraicLower.EmbeddingFamily

/-! Both global color orientations of an uncolored connected copy. -/
noncomputable section
namespace Erdos571Lower

def flipColor (c : Fin 2) : Fin 2 := ⟨1 - c.val, by omega⟩
@[simp] theorem flipColor_zero : flipColor 0 = 1 := rfl
@[simp] theorem flipColor_one : flipColor 1 = 0 := rfl
@[simp] theorem flipColor_flip (c : Fin 2) : flipColor (flipColor c) = c := by
  fin_cases c <;> rfl

theorem flipColor_injective : Function.Injective flipColor := by
  intro c d h
  simpa using congrArg flipColor h

namespace Frame
variable {V E : Type} (F : RootedGraph.Frame V E)

/-- Reversal changes neither roots nor the uncolored graph. -/
def flip : RootedGraph.Frame V E where
  net := {
    src := F.net.dst
    dst := F.net.src
    ne e := (F.net.ne e).symm
    unique e f h := F.net.unique e f (by tauto) }
  root := F.root
  color := flipColor ∘ F.color
  src_color e := by simp [F.dst_color]
  dst_color e := by simp [F.src_color]

@[simp] theorem flip_graph : (flip F).graph = F.graph := by
  ext v w
  change (∃ e, _) ↔ ∃ e, _
  apply exists_congr
  intro e
  simp only [flip]
  tauto

@[simp] theorem flip_a [Finite V] : (flip F).a = F.a := rfl
@[simp] theorem flip_b [Fintype E] : (flip F).b = F.b := rfl

@[simp] theorem flip_incident [Fintype E] (S : Finset V) :
    (flip F).net.incident S = F.net.incident S := by
  classical
  unfold RootedGraph.EdgeGraph.incident
  congr 1
  ext e
  simp [flip, or_comm]

theorem flip_balanced [Finite V] [Fintype E] (hF : F.Balanced) : (flip F).Balanced := by
  intro S hS
  simpa using hF S hS

theorem flip_valid (hF : F.Valid) : (flip F).Valid where
  independent e h := hF.independent e ⟨h.2, h.1⟩
  root_nonempty := hF.root_nonempty
  nonroot_nonempty := hF.nonroot_nonempty
  connected := by simpa using hF.connected

end Frame

/-- Agreement of two two-colorings propagates along a walk. -/
theorem twoColor_eq_along_walk {V : Type*} {G : SimpleGraph V}
    (c d : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v)
    (h : c u = d u) : c v = d v := by
  induction p with
  | nil => exact h
  | @cons u v w huv p ih =>
    apply ih
    have hc := c.valid huv
    have hd := d.valid huv
    have cu := (c u).isLt
    have cv := (c v).isLt
    have du := (d u).isLt
    have dv := (d v).isLt
    have hh := congrArg Fin.val h
    apply Fin.ext
    have hc' : (c u).val ≠ (c v).val := fun hh ↦ hc (Fin.ext hh)
    have hd' : (d u).val ≠ (d v).val := fun hh ↦ hd (Fin.ext hh)
    omega

/-- Every proper two-coloring of a connected graph is the fixed coloring or
its global reversal. This is the uncolored-copy orientation dichotomy. -/
theorem twoColor_orientation {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (c d : G.Coloring (Fin 2)) :
    (∀ v, d v = c v) ∨ (∀ v, d v = flipColor (c v)) := by
  let u := hG.nonempty.some
  by_cases h : c u = d u
  · left
    intro v
    obtain ⟨p⟩ := hG.preconnected u v
    exact (twoColor_eq_along_walk c d p h).symm
  · right
    let c' : G.Coloring (Fin 2) := SimpleGraph.Coloring.mk (fun v ↦ flipColor (c v))
      (fun hvw he ↦ c.valid hvw (flipColor_injective he))
    have hh : c' u = d u := by
      change flipColor (c u) = d u
      have hc := (c u).isLt
      have hd := (d u).isLt
      have h' : (c u).val ≠ (d u).val := fun hh ↦ h (Fin.ext hh)
      apply Fin.ext
      change 1 - (c u).val = (d u).val
      omega
    intro v
    obtain ⟨p⟩ := hG.preconnected u v
    exact (twoColor_eq_along_walk c' d p hh).symm

namespace EmbeddingFamily
variable {V E : Type} [Fintype V] [Fintype E] (F : RootedGraph.Frame V E)
variable {K : Type*} [Field K]

/-- A parameter outside the fixed bad locus has at most the fixed number of
rational rooted embeddings, by passing to an algebraic closure. -/
theorem fiber_bound_of_not_bad (x : ParamFin F F.a F.b (degree F) → K)
    (hx : x ∉ GeometricPoints (infiniteFiberData (family F)) (Int.castRingHom K)) :
    (GeometricPoints (family F) (MvPolynomial.eval₂Hom (Int.castRingHom K) x)).Finite ∧
    (GeometricPoints (family F) (MvPolynomial.eval₂Hom (Int.castRingHom K) x)).ncard ≤ cutoff F := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom K) x
  let ι := algebraMap K (AlgebraicClosure K)
  apply rational_fiber_bound (family F) φ ι
  by_contra h
  have hh := (infiniteFiberData_spec (family F) (ι.comp φ)).mpr h
  exact hx ((holds_fieldHom _ φ ι).mp hh)

/-- More than the cutoff many distinct rational points force a bad parameter. -/
theorem bad_of_many (x : ParamFin F F.a F.b (degree F) → K) {t : ℕ}
    (ht : cutoff F < t) (ys : Fin t → Fiber F F.b → K) (hi : Function.Injective ys)
    (hy : ∀ i, ys i ∈ GeometricPoints (family F) (MvPolynomial.eval₂Hom (Int.castRingHom K) x)) :
    x ∈ GeometricPoints (infiniteFiberData (family F)) (Int.castRingHom K) := by
  classical
  by_contra hx
  obtain ⟨hfin, hcard⟩ := fiber_bound_of_not_bad F x hx
  let := hfin.fintype
  have hle := Fintype.card_le_of_injective
    (fun i ↦ (⟨ys i, hy i⟩ : GeometricPoints (family F)
      (MvPolynomial.eval₂Hom (Int.castRingHom K) x)))
    (fun i j h ↦ hi (congrArg Subtype.val h))
  rw [Fintype.card_fin, Set.fintypeCard_eq_ncard] at hle
  omega

end EmbeddingFamily
end Erdos571Lower
