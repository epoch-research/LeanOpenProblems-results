import Submission.Proof.Work.SplitRoot32
import Submission.Proof.Work.PositiveScreenTypes11
import Submission.Proof.Work.RQEUniversal

/-! # Uniform original-bin initialization for the positive split induction

An arbitrary subset of the original ordinary graph is covered by four actual
chart packets. Only the two possible ranks of a canonical carrier are used to
assign bins. Both native roots have format two, including the zero guard in
the spanning bin. No clipped-trace hypothesis or endpoint price is required.
-/
noncomputable section
namespace Erdos1083.PositiveInitial22
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 PositiveScreenFold11 MvPolynomial RQE Module
open scoped Classical

abbrev Fam (d e f L : ℕ) := splitFamily RealCanon d e f L
variable {d e f L : ℕ}

/-- One real polynomial contributes just its own sign to a root dictionary. -/
theorem format_zero {ι : Type*} (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ 2) :
    HasFormat (RingHom.id ℝ) {z | eval z p = 0} 2 := by
  refine ⟨{p}, by simp, ?_, ?_⟩
  · simpa using hp
  · intro x y hm
    have h := hm p (Finset.mem_singleton_self p)
    simp only [eval₂_id] at h
    change eval x p = 0 ↔ eval y p = 0
    rw [← (sign_eq_zero_iff (a := eval x p)), h, sign_eq_zero_iff]


/-- The root uses the full endpoint supports, not a bed of isolated marked points.
The sites and eligible masks are sets of original labels. -/
structure Packet (i : SplitInput RealCanon d e f L) (E : Finset ((Fam d e f L).Pair i)) where
  δ : Fin 2
  θ : Fin 2
  X : Finset (Space i.A.V)
  Y : Finset (Space i.A.V)
  T : Charts i X Y δ θ
  eligible : E ⊆ (Fam d e f L).flags i
  ends : E ⊆ X ×ˢ Y
  redFmt : HasFormat (RingHom.id ℝ) T.redRoot 2
  blueFmt : HasFormat (RingHom.id ℝ) T.blueRoot 2
  dims : RealRank.dim T.redRoot + RealRank.dim T.blueRoot ≤ 2*(2*d+1)
  sites : ∀ z ∈ E, T.rx z.1 ∈ T.redRoot ∧ T.by' z.2 ∈ T.blueRoot

private def group {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ)
    (X : Finset (Space V)) (u : Fin 2) : Finset (Space V) :=
  X.filter (fun J => finrank ℝ J = k+1+u)

private theorem tag {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} {k : ℕ} {U : Space V} (hU : RealCanon B k U) :
    ∃ u : Fin 2, finrank ℝ U = k+1+u := by
  rcases hU with h | h
  · exact ⟨0,by simpa using h.2⟩
  · exact ⟨1,by simpa using h.2⟩

variable (he : 2 ≤ d-e) (hf : 2 ≤ d-f) {ε : ℝ} (i : SplitInput RealCanon d e f L)

include he hf in
/-- The exact `Exit` for a selected subset of the original graph. Bounds precede i;
no copy/reweighting of edges, price recursion, or loss at the root. -/
theorem packets (E : Finset ((Fam d e f L).Pair i)) (elig : E ⊆ (Fam d e f L).flags i) :
    Nonempty (Exit (F := Fam d e f L) (fun _ i S => Nonempty (Packet i S)) ε i 2 4 0 E.card) := by
  classical
  let untag : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m:=2) (n:=2)).symm
  let X (k : Fin 4) := group e i.X (untag k).1
  let Y (k : Fin 4) := group f i.Y (untag k).2
  let chunk (k : Fin 4) := E.filter (fun z => z.1 ∈ X k ∧ z.2 ∈ Y k)
  have ranked (k : Fin 4) : Nonempty (Packet i (chunk k)) := by
    let K := RealRank.PointField ℚ (fun _ : Unit => (0 : ℝ))
    let : Countable K.toSubfield := RealRank.countable_pointField (K:=ℚ) _
    have hx : X k ⊆ i.X := Finset.filter_subset ..
    have hy : Y k ⊆ i.Y := Finset.filter_subset ..
    have hr : ∀ J ∈ X k, finrank ℝ J = e+1+(untag k).1 := fun _ h => (Finset.mem_filter.mp h).2
    have hb : ∀ J ∈ Y k, finrank ℝ J = f+1+(untag k).2 := fun _ h => (Finset.mem_filter.mp h).2
    have h1 (u : Fin 2) : u.val ≤ 1 := by omega
    obtain ⟨T, -⟩ := exists_charts K.toSubfield (finBasis ℝ i.A.V) he hf (h1 _) (h1 _) hx hy hr hb
    have en : chunk k ⊆ X k ×ˢ Y k := fun _ h => Finset.mem_product.mpr (Finset.mem_filter.mp h).2
    obtain ⟨hd1,hd2⟩ := T.dim_roots he hf (h1 _) (h1 _)
    exact ⟨⟨_,_,_,_,T,fun _ h => elig (Finset.mem_filter.mp h).1,en,
      format_zero _ (guard_degree ..),format_zero _ (guard_degree ..),by omega,
      fun _ h => ⟨T.red_mem (Finset.mem_product.mp (en h)).1,T.blue_mem (Finset.mem_product.mp (en h)).2⟩⟩⟩
  refine ⟨Exit.ofCover (direct:=∅) chunk (le_refl _) (fun _ _ h => elig (Finset.mem_filter.mp h).1)
    ranked (by simp) (fun z hz => Or.inr ?_)⟩
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp ((Fam d e f L).flags_sub i (elig hz))
  obtain ⟨u,hu⟩ := tag (i.hX.mem_carrier _ hx)
  obtain ⟨v,hv⟩ := tag (i.hY.mem_carrier _ hy)
  refine ⟨untag.symm (u,v),Finset.mem_filter.mpr ⟨hz,?_,?_⟩⟩
  · simp [X,group,hu,hx]
  · simp [Y,group,hv,hy]

variable {M : ℕ → SourceMask (Fam d e f L)}

include he hf in
/-- Uniform initialization from the constructor for full native roots. All nontrivial
format, rank, original-roster, and mask facts for that constructor are in `Packet`. -/
theorem initial
    (register : ∀ (i : SplitInput RealCanon d e f L) (T : Finset ((Fam d e f L).Pair i)),
      Packet i T → M (2*(2*d+1)) 2 i T) : Initial M ε := by
  refine ⟨2*(2*d+1),2,4,0,0,le_rfl,fun i _ => ?_⟩
  obtain ⟨p⟩ := packets (ε:=ε) he hf i ((Fam d e f L).flags i) (fun _ h => h)
  exact ⟨p.reroute (fun T _ ⟨r⟩ => ⟨⟨2*(2*d+1),by omega⟩,register i T r⟩)⟩

end Erdos1083.PositiveInitial22
