import Submission.E713.PRVMatch
import Submission.E713.PRVLong

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Expose the two rightmost letters of the length-63 product. For a prefix
of length 61 and one more letter, complete its input/output matching. -/
noncomputable section
open Filter Topology
namespace Erdos713Partial.Prism.PRV
set_option maxRecDepth 5000
set_option maxHeartbeats 300000

def attach (k : ℕ) (X : Type) : Word k X × X ≃ Word (k+1) X :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (k+1) ↦ X))

lemma product_attach {X k} (t : Table X) (p : Word k X × X) :
    product t (attach k X p) = product t p.1 * t.tr p.2 := product_cons t _ _

attribute [local irreducible] product path

lemma prefix_matches {hs : Hosts} (h : Covered hs) (law : LongLaw h) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ σ : ∀ i, (Word 61 (V hs i) × V hs i) → Equiv.Perm (V hs i),
        UA (fun i (s : (Word 61 (V hs i) × V hs i) × V hs i) ↦
          dist (product (h.t i) s.1.1 * (h.t i).tr s.1.2 * (h.t i).tr s.2)
            ((h.t i).tr (σ i s.1 s.2)) ≤ ε i) := by
  obtain ⟨B,hw⟩ := law
  obtain ⟨ε,hn,he,hclose⟩ := hw.fubini
  let e i := (Equiv.prodCongr (attach 61 (V hs i)) (Equiv.refl (V hs i))).trans (attach 62 _)
  let f i (q : Word 61 (V hs i) × V hs i) (z : V hs i) := B i (e i (q,z))
  refine ⟨ε,hn,he,complete_matches h (Q := fun i ↦ Word 61 (V hs i) × V hs i) (fun i q ↦ product (h.t i) q.1 * (h.t i).tr q.2) f he ?_⟩
  apply (hclose.comp_equiv e).mono; intro i s hu
  change dist (product (h.t i) (attach 62 _ (attach 61 _ s.1,s.2))) ((h.t i).tr (f i s.1 s.2)) ≤ ε i at hu
  rw [product_attach (h.t i) (attach 61 _ s.1,s.2)] at hu
  change dist (product (h.t i) (attach 61 _ s.1) * (h.t i).tr s.2) ((h.t i).tr (f i s.1 s.2)) ≤ ε i at hu
  rw [product_attach (h.t i) s.1] at hu; exact hu

end Erdos713Partial.Prism.PRV
