import Submission.StableFactors
import Submission.DictReceiver
open Polynomial Erdos104.UnaryCurve Erdos104.RealSplit Erdos104.StableFactors
open scoped ComplexConjugate
namespace Erdos104.ComponentStars
noncomputable section
variable {μ : Type*}
theorem unitc (t : ℂ) (h : ‖t‖ = 1) : t*conj t=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; norm_num
theorem centers {u v : ℂ} (hne : u ≠ v) : ∃ C : Finset ℂ, C.card ≤ 2 ∧
    ∀ q : ℂ, ‖u-q‖ = 1 → ‖v-q‖=1 → q ∈ C := by
  classical
  let d := v-u
  have hd : conj d ≠ 0 := (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hne.symm)
  let p : ℂ[X] := Polynomial.C (conj d)*X^2 - Polynomial.C (d*conj d)*X + Polynomial.C d
  have hp : p ≠ 0 := by
    intro h; exact hd (by simpa [p,coeff_C_mul,coeff_X_pow] using congrArg (coeff · 2) h)
  refine ⟨p.roots.toFinset.image (u+·),Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)),?_⟩
  · dsimp [p]; compute_degree!
  · intro q hu hv
    let t := q-u
    have h1 := unitc t (by dsimp [t]; rw [norm_sub_rev]; exact hu)
    have h2 := unitc (t-d) (by dsimp [t,d]; rw [sub_sub_sub_cancel_right,norm_sub_rev]; exact hv)
    rw [map_sub] at h2
    refine Finset.mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ?_),by simp [t]⟩
    dsimp [Polynomial.IsRoot]; simp only [p,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    linear_combination (t-d)*h1 - t*h2
lemma color {I : Type*} [Finite I] (A : Finset μ) (p : I → μ → Prop) [∀ i, DecidablePred (p i)]
    (hn : A.Nonempty) (h : ∀e ∈ A, ∃ i, p i e) : ∃ i, A.card ≤ Nat.card I*(A.filter (p i)).card := by
  classical
  obtain ⟨e,he⟩ := hn
  have : Nonempty I := ⟨(h e he).choose⟩
  let : Fintype I := Fintype.ofFinite _
  let B := fun i ↦ A.filter (p i)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i ↦ (B i).card) Finset.univ_nonempty
  refine ⟨i,?_⟩
  calc
    _ ≤ (Finset.univ.biUnion B).card := Finset.card_le_card (fun x hx ↦ by
      obtain ⟨i,he⟩ := h x hx; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,he⟩⟩)
    _ ≤ ∑ i, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : I, (B i).card := Finset.sum_le_sum hi
    _ = _ := by simp [B,Nat.card_eq_fintype_card]
lemma pair_cap (E : Finset μ) {p : μ → Fin 3 → ℂ} {q : μ → ℂ}
    (inj : Set.InjOn q E) (dist : ∀ e ∈ E, Function.Injective (p e))
    (unit : ∀ e ∈ E, ∀ i, ‖p e i-q e‖=1) (i j : Fin 3) (ij : i≠j) (xy : ℂ × ℂ) :
    (E.filter (fun e ↦ (p e i,p e j)=xy)).card ≤ 2 := by
  classical
  let A := E.filter (fun e ↦ (p e i,p e j)=xy)
  by_cases h : A.Nonempty
  · obtain ⟨e,he⟩ := h
    have hm := Finset.mem_filter.mp he
    have hh : xy.1 ≠ xy.2 := hm.2 ▸ (dist e hm.1).ne ij
    obtain ⟨C,hC,hmem⟩ := centers hh
    apply le_trans _ hC
    apply Finset.card_le_card_of_injOn q
    · intro a ha
      obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
      exact hmem _ (congrArg Prod.fst h ▸ unit a ha i) (congrArg Prod.snd h ▸ unit a ha j)
    · exact inj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  · simpa only [show E.filter (fun e ↦ (p e i,p e j)=xy) = ∅ from Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty] using (Nat.zero_le 2)
theorem card_bad (E : Finset μ) {p : μ → Fin 3 → ℂ} {q : μ → ℂ}
    (inj : Set.InjOn q E) (dist : ∀ e ∈ E, Function.Injective (p e))
    (unit : ∀ e ∈ E, ∀ i, ‖p e i-q e‖=1) {n : ℕ} (cap : ∀i,(E.image (p · i)).card ≤ n)
    (i : Fin 3) (B : Finset ℂ) : (E.filter (fun e ↦ p e i ∈ B)).card ≤ 2*B.card*n := by
  classical
  let j := i+1
  have ij : i ≠ j := by fin_cases i <;> decide
  let A := E.filter (fun e ↦ p e i ∈ B)
  let f := fun e ↦ (p e i,p e j)
  let S := B ×ˢ E.image (p · j)
  have maps : ∀ e∈A, f e ∈ S := fun e he ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2,Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1⟩
  calc
    _ ≤ 2*S.card := Finset.card_le_mul_card_image_of_maps_to maps 2 (fun xy _ ↦ (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset ..))).trans (pair_cap E inj dist unit i j ij xy))
    _ = 2*(B.card*(E.image (p · j)).card) := by dsimp only [S]; rw [Finset.card_product]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact cap _
theorem select (E : Finset μ) (p : μ → Fin 3 → ℂ) (q : μ → ℂ) (F : Fin 3 → P ℝ)
    (inj : Set.InjOn q E) (dist : ∀ e ∈ E, Function.Injective (p e))
    (unit : ∀ e ∈ E, ∀ i, ‖p e i-q e‖=1) {n D : ℕ} (cap : ∀i,(E.image (p · i)).card ≤ n)
    (hn : ∀i, F i ≠ 0) (hd : ∀i, (F i).totalDegree ≤ D)
    (hz : ∀e ∈ E, ∀i, MvPolynomial.eval ![(p e i).re,(p e i).im] (F i)=0) :
    E.card ≤ 12*D^3*n ∨ ∃ f : Fin 3 → Poly, (∀ i, Thick D (f i)) ∧
      ∃ A ⊆ E, A.Nonempty ∧ E.card ≤ 12*D^3*n + D^3*A.card ∧
        ∀e ∈ A, ∀i, OnCurve (f i) (p e i) (conj (p e i)) := by
  classical
  choose S B hS hB thick hcomp using (fun i ↦ components (F i) (hn i) (hd i))
  let Bad := Finset.univ.biUnion (fun i : Fin 3 ↦ E.filter (fun e ↦ p e i ∈ B i))
  let A := E \ Bad
  have bd : Bad.card ≤ 12*D^3*n := calc
    _ ≤ ∑ i, (E.filter (fun e ↦ p e i ∈ B i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin 3, 2*(2*D^3)*n := Finset.sum_le_sum fun i _ ↦ (card_bad E inj dist unit cap i _).trans (by gcongr; exact hB i)
    _ = _ := by simp; ring
  have mass : E.card ≤ A.card+Bad.card := Finset.card_le_card_sdiff_add_card
  by_cases ha : A.Nonempty
  · right
    let I := (i : Fin 3) → ↥(S i)
    let hits := fun (σ : I) e ↦ ∀i, OnCurve (σ i).val (p e i) (conj (p e i))
    have cover : ∀ e∈A,∃ i, hits i e := by
      intro e he
      have ok i : p e i ∉ B i := fun hh ↦ (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1,hh⟩⟩)
      choose f hf h using fun i ↦ (hcomp i _ (ok i)).mp (hz e (Finset.mem_sdiff.mp he).1 i)
      exact ⟨fun i ↦ ⟨f i,hf i⟩,h⟩
    obtain ⟨i,hi⟩ := color A hits ha cover
    have hs : Nat.card I ≤ D^3 := by
      dsimp only [I]; rw [Nat.card_pi]
      calc
        _ ≤ ∏ _ : Fin 3, D := Finset.prod_le_prod' fun i _ ↦ by simpa [Nat.card_eq_fintype_card] using hS i
        _ = _ := by simp
    refine ⟨fun j ↦ (i j).val,fun j ↦ thick j _ (i j).2,A.filter (hits i),(Finset.filter_subset ..).trans Finset.sdiff_subset,?_,?_,fun _ h ↦ (Finset.mem_filter.mp h).2⟩
    · by_contra! h; rw [h,Finset.card_empty,Nat.mul_zero] at hi; exact (not_le_of_gt (Finset.card_pos.mpr ha)) hi
    · have h := hi.trans (Nat.mul_le_mul_right _ hs); omega
  · left; rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.card_empty] at mass; omega
end
end Erdos104.ComponentStars
