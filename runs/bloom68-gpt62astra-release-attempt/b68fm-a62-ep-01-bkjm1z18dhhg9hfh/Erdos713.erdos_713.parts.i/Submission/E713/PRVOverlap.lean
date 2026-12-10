import Submission.E713.PRVMatch
import Submission.E713.PRVCancel

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Use both matchings on a common random prefix. Composing one completed
matching with the inverse of the other exactly aligns the output indices.
The induced change of input is a row permutation, so preserves uniformity. -/
noncomputable section
open Filter Topology
namespace Erdos713Partial.Prism.PRV
set_option maxHeartbeats 300000

private def leftPair (P X : Type) : (P × X × X) × X ≃ ((P × X) × X) × X where
  toFun p := (((p.1.1,p.1.2.1),p.2),p.1.2.2)
  invFun p := ((p.1.1.1,p.1.1.2,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def rightPair (P X : Type) : (P × X × X) × X ≃ ((P × X) × X) × X where
  toFun p := (((p.1.1,p.1.2.2),p.2),p.1.2.1)
  invFun p := ((p.1.1.1,p.2,p.1.1.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Triple (X : Type) := (X × X) × X
private def reversalCost {X : Type} [Fintype X] (t : Table X) (s : Triple X) :=
  dist (t.tr s.1.1 * t.tr s.1.2 * t.tr s.2) (t.tr s.2 * t.tr s.1.2 * t.tr s.1.1)

/-- Abstract prefix: its distribution is arbitrary. Only the two additional
letters and the remaining input must be independent and uniform. -/
lemma reverse_of_matches {hs : Hosts} (h : Covered hs) {P : ℕ → Type} [∀ i, Finite (P i)]
    (nonempty : ∀ᶠ i in atTop, Nonempty (P i)) (pre : ∀ i, P i → Equiv.Perm (V hs i))
    {ε : ℕ → ℝ} (hn : ∀ i, 0 ≤ ε i) (he : Tendsto ε atTop (𝓝 0))
    (σ : ∀ i, P i × V hs i → Equiv.Perm (V hs i))
    (matchLaw : UA (fun i (s : (P i × V hs i) × V hs i) ↦
      dist (pre i s.1.1 * (h.t i).tr s.1.2 * (h.t i).tr s.2) ((h.t i).tr (σ i s.1 s.2)) ≤ ε i)) : Reverses h := by
  let C i := P i × V hs i × V hs i
  let sx i (c : C i) := σ i (c.1,c.2.1)
  let sy i (c : C i) := σ i (c.1,c.2.2)
  let meet i (c : C i) := (sy i c).trans (sx i c).symm
  have hx : UA (fun i (s : C i × V hs i) ↦ dist (pre i s.1.1 * (h.t i).tr s.1.2.1 * (h.t i).tr s.2)
      ((h.t i).tr (sx i s.1 s.2)) ≤ ε i) :=
    (matchLaw.prod_fst (Y := V hs)).comp_equiv fun _ ↦ leftPair _ _
  have hy : UA (fun i (s : C i × V hs i) ↦ dist (pre i s.1.1 * (h.t i).tr s.1.2.2 * (h.t i).tr s.2)
      ((h.t i).tr (sy i s.1 s.2)) ≤ ε i) :=
    (matchLaw.prod_fst (Y := V hs)).comp_equiv fun _ ↦ rightPair _ _
  have joint : UA (fun i (s : C i × V hs i) ↦ reversalCost (h.t i) (s.1.2,s.2) ≤ 4 * ε i) := by
    apply ((hx.comp_rows meet).and hy).mono
    rintro i ⟨c,z⟩ ⟨a,b⟩
    change dist (pre i c.1 * (h.t i).tr c.2.1 * (h.t i).tr (meet i c z))
      ((h.t i).tr (sx i c (meet i c z))) ≤ ε i at a
    have agree : sx i c (meet i c z) = sy i c z := (sx i c).apply_symm_apply _
    rw [agree] at a; exact cancel_match _ _ _ _ _ _ _ a b
  have typical : UA (fun i s ↦ reversalCost (h.t i) s ≤ 4 * ε i) := by
    apply (ua_prod_snd_iff _ nonempty).mp
    exact joint.comp_equiv fun _ ↦ (Equiv.prodAssoc _ _ _).symm
  let law i (p : Triple (V hs i) × V hs i) :=
    let L := (h.t i).tr
    L p.1.1.1 (L p.1.1.2 (L p.1.2 p.2)) = L p.1.2 (L p.1.1.2 (L p.1.1.1 p.2))
  have eq : UA law := by
    apply UA.of_fubini (r := law) (ε := fun i ↦ 4 * ε i) (fun i ↦ mul_nonneg (by norm_num) (hn i))
    · simpa using he.const_mul 4
    · exact typical
  let rearr (X : Type) : (Triple X × X) ≃ X × X × X × X :=
    (Equiv.prodAssoc (X × X) X X).trans (Equiv.prodAssoc X X (X × X))
  exact eq.comp_equiv fun i ↦ (rearr (V hs i)).symm

end Erdos713Partial.Prism.PRV
