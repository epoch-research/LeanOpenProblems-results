import Submission.ComponentStars
open Filter Polynomial Erdos104.UnaryCurve Erdos104.RealSplit Erdos104.StableFactors
open Erdos104.PhysicalTags Erdos104.DictReceiver Erdos104.ScalarAxis Erdos104.TaggedScalar
open scoped ComplexConjugate
namespace Erdos104.ThickDictionary
noncomputable section
variable {μ : Type*}
structure PacketInput (E : Finset μ) (p : μ → Fin 3 → ℂ) (D n : ℕ) (extra : (Fin 3 → Poly) → ℝ → Prop) where
  f : Fin 3 → Poly
  thick : ∀i, Thick D (f i)
  t : ℝ
  tests : extra f t
  inj : Set.InjOn (fun x : ℂ ↦ x.re+t*x.im) (Finset.univ.biUnion fun i ↦ E.image (p · i))
  y : Tag f (generic 0) (generic 1)
  eqn : Equation ℂ (TaggedScalar.read (fun _ ↦ a t) (fun _ ↦ b t) (generic 0) (generic 1) y.val) D
  A : Finset μ
  sub : A ⊆ E
  populated : A.Nonempty
  supported : ∀e ∈ A, ∀i, OnCurve (f i) (p e i) (conj (p e i))
  vanish : ∀e ∈ A, MvPolynomial.eval (fun i ↦ (((p e i).re+t*(p e i).im:ℝ):ℂ)) eqn.H=0
  mass : E.card ≤ 12*D^3*n + 6*D^4 + (D^3*(2*D)^3)*A.card
theorem one_tag (E : Finset μ) (p : μ → Fin 3 → ℂ) (q : μ → ℂ) (F : Fin 3 → P ℝ)
    (inj : Set.InjOn q E) (dist : ∀ e ∈ E, Function.Injective (p e))
    (unit : ∀ e ∈ E, ∀ i, ‖p e i-q e‖=1) {n D : ℕ} (cap : ∀i,(E.image (p · i)).card ≤ n)
    (hn : ∀i, F i ≠ 0) (hd : ∀i, (F i).totalDegree ≤ D)
    (hz : ∀e ∈ E, ∀i, MvPolynomial.eval ![(p e i).re,(p e i).im] (F i)=0)
    {extra : (Fin 3 → Poly) → ℝ → Prop} (hTest : ∀ f, (∀i, Thick D (f i)) → ∀ᶠ t in cofinite, extra f t) :
    E.card ≤ 12*D^3*n + 6*D^4 ∨ Nonempty (PacketInput E p D n extra) := by
  classical
  rcases ComponentStars.select E p q F inj dist unit cap hn hd hz with h | ⟨f,hf,A,AE,_,hA,hfA⟩
  · exact .inl (by omega)
  obtain ⟨hfin,hcard,B,hB,t,ht,hinj,eq,cover⟩ := scalar_dictionary f (fun i ↦ (hf i).irr) (fun i ↦ (hf i).positive) (fun i ↦ (hf i).degree_le) (hTest _ hf) (Finset.univ.biUnion fun i ↦ E.image (p · i))
  let exc := A.filter (fun e ↦ q e ∈ B)
  let G := A \ exc
  have cexc : exc.card ≤ 6*D := by
    apply le_trans _ hB; apply Finset.card_le_card_of_injOn q (fun _ h ↦ (Finset.mem_filter.mp h).2)
    exact inj.mono (by intro e he; exact AE (Finset.mem_filter.mp he).1)
  have mass : A.card ≤ G.card + 6*D := (Finset.card_le_card_sdiff_add_card (s := A) (t := exc)).trans (Nat.add_le_add_left cexc _)
  have final_mass : E.card ≤ 12*D^3*n + 6*D^4 + D^3*G.card := calc
    _ ≤ 12*D^3*n + D^3 * (G.card+6*D) := hA.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ mass) _)
    _ = _ := by ring
  by_cases hG : G.Nonempty
  · right
    let hit := fun (y : Tag f (generic 0) (generic 1)) e ↦ MvPolynomial.eval (fun i ↦ (((p e i).re+t*(p e i).im:ℝ):ℂ)) (eq y).H=0
    have cov : ∀e∈G, ∃y, hit y e := by
      intro e he
      obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp he
      exact cover _ (fun hh ↦ hn (Finset.mem_filter.mpr ⟨ha,hh⟩)) _ (dist e (AE ha)) (unit e (AE ha)) (hfA e ha)
    obtain ⟨y,hy⟩ := ComponentStars.color G hit hG cov
    let U := G.filter (hit y)
    have UG : U ⊆ G := Finset.filter_subset ..
    have UA : U ⊆ A := UG.trans Finset.sdiff_subset
    refine ⟨⟨f,hf,t,ht,hinj,y,eq y,U,UA.trans AE,?_,fun e hu ↦ hfA e (UA hu),fun _ hu ↦ (Finset.mem_filter.mp hu).2,?_⟩⟩
    · by_contra! H; change G.card ≤ Nat.card _ * U.card at hy; rw [H,Finset.card_empty,Nat.mul_zero] at hy
      exact (not_le_of_gt (Finset.card_pos.mpr hG)) hy
    · have h := hy.trans (Nat.mul_le_mul_right U.card hcard)
      exact final_mass.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left (D^3) h).trans_eq (Nat.mul_assoc ..).symm) _)
  · exact .inl (by simpa only [Finset.not_nonempty_iff_eq_empty.mp hG,Finset.card_empty,Nat.mul_zero,Nat.add_zero] using final_mass)
theorem of_centers {Q : Finset ℂ} (p : Q → Fin 3 → ℂ) (F : Fin 3 → P ℝ)
    (diff : ∀q, Function.Injective (p q)) (bars : ∀q i, dist q.val (p q i) = 1)
    {n D : ℕ} (cap : ∀i,(Finset.univ.image (p · i)).card ≤ n)
    (hn : ∀i, F i ≠ 0) (hd : ∀i, (F i).totalDegree ≤ D)
    (hz : ∀q i, MvPolynomial.eval ![(p q i).re,(p q i).im] (F i)=0)
    {extra : (Fin 3 → Poly) → ℝ → Prop} (hTest : ∀f, (∀i, Thick D (f i)) → ∀ᶠ t in cofinite, extra f t) :
    Q.card ≤ 12*D^3*n + 6*D^4 ∨ Nonempty (PacketInput Finset.univ p D n extra) := by
  have h := one_tag Finset.univ p Subtype.val F Subtype.val_injective.injOn (fun q _ ↦ diff q)
    (fun q _ i ↦ by rw [← dist_eq_norm,dist_comm]; exact bars q i) cap hn hd (fun q _ ↦ hz q) hTest
  simpa using h
end
end Erdos104.ThickDictionary
