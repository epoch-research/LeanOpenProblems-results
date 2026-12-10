import Submission.E101.Weld.TileWeld
import Submission.E101.Weld.TileMenu

/-! # Ordered template placements on a common finite crop

`K` is the template field, `L` the ambient field (e.g. `k₀`). Give one
whole-wire reading in target coordinates, for each good target. The relative
matrix is common to the entire source list. No relationship **between**
targets is needed. `ofFrames` constructs this pairwise interface from one
ordinary ambient name drawing and tile frame matrices. -/
namespace E101.Weld
open Finset Matrix Function Local
open scoped Classical
noncomputable section
variable {K L I τ W P : Type*} [Field K] [Field L] {m : ℕ}

structure Catalogue (τ I K : Type*) (m : ℕ) where
  menu : Finset τ
  slots : τ → Finset I
  col : τ → I → Vec m K

def Catalogue.Broad (C : Catalogue τ I K m) (e : ℕ) : Prop :=
  ∀ t ∈ C.menu, Residue.HyperplaneCap K (C.slots t) (C.col t) e

/-- This works for sublists of ordered templates as well; injectivity of
the slot index on actual wires is essential. -/
structure Labeling (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (C : Catalogue τ I K m) where
  key : Tile → τ
  num : Tile → W → I
  member : ∀ u, G u = true → key u ∈ C.menu
  maps : ∀ u, G u = true → Set.MapsTo (num u) (D.wires A s u) (C.slots (key u))
  inj : ∀ u, G u = true → Set.InjOn (num u) (D.wires A s u)

variable {D : Patch W P} {A : ℝ} {s : ℕ} {G : Tile → Bool} {C : Catalogue τ I K m}

def Labeling.x (J : Labeling D A s G C) (u : Tile) (i : W) := C.col (J.key u) (J.num u i)

omit [Field K] in
theorem Labeling.pull_cap {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (J : Labeling D A s G C)
    {u} (hu : G u = true) (x : I → V) {e : ℕ} (h : Residue.HyperplaneCap k (C.slots (J.key u)) x e) :
    Residue.HyperplaneCap k (D.wires A s u) (x ∘ J.num u) e := by
  intro f hf; apply le_trans _ (h f hf)
  exact card_le_card_of_injOn (J.num u) (fun i hi => mem_filter.mpr ⟨J.maps _ hu (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    ((J.inj u hu).mono (filter_subset ..))

structure Atlas (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (C : Catalogue τ I K m)
    (φ : K →+* L) extends Labeling D A s G C where
  changeTo : Tile → Tile → (Mat m L)ˣ  -- target first
  refl : ∀ w, changeTo w w = 1
  read : Tile → W → Vec m L
  nonzero : ∀ w, G w = true → ∀ i ∈ D.bank, read w i ≠ 0
  placed : ∀ w, G w = true → ∀ u, G u = true → ∀ i ∈ D.wires A s u,
    ∃ a : L, a ≠ 0 ∧ read w i = a • (changeTo w u : Mat m L).mulVec (φ ∘ toLabeling.x u i)

def Atlas.ofFrames (φ : K →+* L) (J : Labeling D A s G C) (B : Tile → (Mat m L)ˣ) (q : W → Vec m L)
    (hq : ∀ i ∈ D.bank, q i ≠ 0) (place : ∀ u, G u = true → ∀ i ∈ D.wires A s u,
      ∃ a : L, a ≠ 0 ∧ q i = a • (B u : Mat m L).mulVec (φ ∘ J.x u i)) : Atlas D A s G C φ where
  toLabeling := J
  changeTo w u := (B w)⁻¹ * B u
  refl w := inv_mul_cancel _
  read w i := (↑((B w)⁻¹) : Mat m L).mulVec (q i)
  nonzero w _ i hi e := hq i hi (mulVec_injective_of_isUnit ((B w)⁻¹).isUnit (e.trans (mulVec_zero _).symm))
  placed w _ u hu i hi := by obtain ⟨a,ha,eqn⟩ := place u hu i hi; exact ⟨a,ha,by rw [eqn,mulVec_smul,mulVec_mulVec]; rfl⟩

end
end E101.Weld
