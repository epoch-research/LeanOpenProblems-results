import Submission.CenterDecoder

/-! Proper conjugate scalar snapshots in Cartesian layout, center recovery and uniform
costs of the complete seed chart. -/
namespace Erdos104.PinnedShot
open CoalescentFrame SeedSnapModel CenterDecoder SeedWidths SplitJacobian Filter MvPolynomial ComplexConjugate
noncomputable section
variable {S I J σ : Type*} {inc : I → J → Prop}

def xy (p : Split ℂ) : Pt := (p.z.re,p.z.im)
def actual (A : RealFamily inc) (t : ℕ) : I ⊕ J → Pt := Sum.elim (A.p t) (A.q t)

lemma actual_z (A : RealFamily inc) (t : ℕ) (l : I ⊕ J) : CoalescentFrame.toZ (actual A t l) = A.absZ t l := by cases l <;> rfl

lemma zsub (p q : Pt) : CoalescentFrame.toZ (p-q) = CoalescentFrame.toZ p - CoalescentFrame.toZ q := rfl
lemma zneg (p : Pt) : CoalescentFrame.toZ (-p) = - CoalescentFrame.toZ p := rfl
lemma zxy (p : Split ℂ) : CoalescentFrame.toZ (xy p) = p.z := rfl

variable (A : RealFamily inc) (i₀ i₁ : I) (j₁ : J) (hsp : inc i₁ j₁)

def pinXY (t : ℕ) (l : I⊕J) := xy (A.snap i₀ i₁ j₁ t l)

lemma sub_pinXY (t : ℕ) (l m : I ⊕ J) : CoalescentFrame.toZ (pinXY A i₀ i₁ j₁ t l - pinXY A i₀ i₁ j₁ t m) =
    (A.absZ t l - A.absZ t m) / A.spoke i₁ j₁ t := by
  simp only [zsub,pinXY,zxy,RealFamily.snap,← sub_div]; congr 1; abel

include hsp in
theorem not_opposite (t : ℕ) (l k m : I ⊕ J)
    (h : actual A t l - actual A t m ≠ -(actual A t k - actual A t m)) :
    pinXY A i₀ i₁ j₁ t l - pinXY A i₀ i₁ j₁ t m ≠ -(pinXY A i₀ i₁ j₁ t k - pinXY A i₀ i₁ j₁ t m) := by
  intro he; have hh := congrArg CoalescentFrame.toZ he
  simp only [zneg,sub_pinXY, ← neg_div, div_left_inj' (A.spoke_ne i₁ j₁ hsp t)] at hh
  apply h; apply toZ_injective; simp only [zneg,zsub,actual_z]; exact hh

include hsp in
theorem pin_hit (t : ℕ) {i j} (hij : inc i j) : Collapse.circum (pinXY A i₀ i₁ j₁ t (.inl i)) (pinXY A i₀ i₁ j₁ t (.inr j)) := by
  have h := A.snap_unit i₀ i₁ j₁ hsp t hij
  rw [chord,snap_eq,snap_eq,← map_sub] at h
  have hh := RealFamily.conjugate_product (pinXY A i₀ i₁ j₁ t (.inl i)) (pinXY A i₀ i₁ j₁ t (.inr j))
  simp only [pinXY,zxy,h] at hh
  exact Complex.ofReal_injective hh.symm
where snap_eq (l : I⊕J) := A.snap_real i₀ i₁ j₁ hsp t l

include hsp in
theorem pin_inj_sites (t : ℕ) : Function.Injective (fun i => pinXY A i₀ i₁ j₁ t (.inl i)) := by
  intro i k e; by_contra h; exact A.distinct_z _ _ _ hsp t (A.siteZ t h) (congrArg CoalescentFrame.toZ e)
include hsp in
theorem pin_inj_centers (t : ℕ) : Function.Injective (fun j => pinXY A i₀ i₁ j₁ t (.inr j)) := by
  intro i k e; by_contra h; exact A.distinct_z _ _ _ hsp t (A.centerZ t h) (congrArg CoalescentFrame.toZ e)

def reals (p : S → Split ℂ) : Vars S → ℝ | (i,false) => (p i).z.re | (i,true) => (p i).z.im
def splits (p : S → Split ℂ) : Vars S → ℂ | (i,false) => (p i).z | (i,true) => (p i).w

lemma zw_reals (p : S → Split ℂ) (h : ∀ i, (p i).w = conj (p i).z) : zw (reals p) = splits p := by
  funext ⟨i,b⟩; cases b
  · simpa [zw,reals,splits,mul_comm] using Complex.re_add_im (p i).z
  · have hc := congrArg conj (Complex.re_add_im (p i).z)
    simpa [zw,reals,splits,h,mul_comm,sub_eq_add_neg] using hc

lemma jac_real [Fintype S] {ε R : Type*} [Fintype ε] [CommRing R] (g : R →+* ℝ) (P : ε → SplitJacobian.Poly S R)
    (p : S → Split ℂ) (h : ∀ i, (p i).w = conj (p i).z) :
    (jac g (reals p) P).rank ≤ (jac (RingHom.id ℂ) (splits p) (split g ∘ P)).rank := by
  simpa only [zw_reals p h] using rank_split g (reals p) P

/-- A chart only for the site variables extends canonically to every center via three
chosen true incidences. The index map is allowed to reuse the same site on different rows. -/
def extend (d : I → Split (Expr (SeedSnapModel.Poly σ))) (tri : J → Fin 3 → I) : Chart σ I J :=
  Sum.elim d (fun j => decode (d ∘ tri j))

include hsp in
/-- Site-only matching in the pinned frame suffices, without a gate for centers or any
extra seeds representing them. -/
theorem extend_matches (d : I → Split (Expr (SeedSnapModel.Poly σ))) (tri : J → Fin 3 → I)
    (htri : ∀ j, Function.Injective (tri j)) (hinc : ∀ j b, inc (tri j b) j) (x : ℕ → σ → ℂ) (t : ℕ)
    (hsite : ∀ i, (d i).z.valid (eval (x t)) ∧ (d i).w.valid (eval (x t)) ∧
      splitVal (eval (x t)) (d i) = A.snap i₀ i₁ j₁ t (.inl i)) : matchesAt i₀ i₁ j₁ A (extend d tri) x t := by
  let φ := eval (x t)
  have hq j := decode_valid φ (d ∘ tri j) (fun b => ⟨(hsite _).1,(hsite _).2.1⟩) (A.snap i₀ i₁ j₁ t (.inr j))
    (fun b => by dsimp [φ]; rw [(hsite _).2.2]; exact A.snap_unit _ _ _ hsp t (hinc _ _))
    (fun a b e => by
      change (splitVal _ (d _)).z = (splitVal _ (d _)).z at e
      rw [(hsite _).2.2,(hsite _).2.2] at e
      apply htri j; by_contra hn; exact A.distinct_z _ _ _ hsp t (A.siteZ t hn) e)
  constructor
  · rintro (i|j); exacts [⟨(hsite i).1,(hsite i).2.1⟩,⟨(hq j).1,(hq j).2.1⟩]
  · funext l; cases l with
    | inl i => exact (hsite i).2.2
    | inr j => exact (hq j).2.2

/-- An explicit uniform simultaneous width bound on every actual unit or pin equation of
the center-extended complete seed chart. Sparse rank-testing score rows can be appended. -/
theorem marked_width [Fintype σ] (d : I → Split (Expr (SeedSnapModel.Poly σ))) (tri : J → Fin 3 → I)
    (D : ℕ) (hd : ∀ i, cost (d i).z ≤ D ∧ cost (d i).w ≤ D) (r : Constraint inc) :
    width (row i₀ i₁ j₁ (extend d tri) r) ≤ 640*D := by
  have hfull (l : I⊕J) : cost ((extend d tri) l).z ≤ 80*D ∧ cost ((extend d tri) l).w ≤ 80*D := by
    cases l with
    | inl i => simpa only [extend,Sum.elim_inl] using And.intro ((hd i).1.trans (by omega : D ≤ 80*D)) ((hd i).2.trans (by omega))
    | inr j => exact decoder_cost (d ∘ tri j) D (fun t => hd _)
  have hW := row_width i₀ i₁ j₁ _ _ hfull r; omega

end
end Erdos104.PinnedShot
