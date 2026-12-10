import Submission.Proof.PacketChoices
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-! # The field of the sites of a proper chord packet

The endpoints and their complex conjugates are in a common base field. We
count embeddings, without assuming that an embedding commutes with complex
conjugation. Three different sites recover the common pin rationally.
-/

namespace Audit104.PairRoots
namespace PacketField

open Polynomial
open scoped ComplexConjugate
noncomputable section

private theorem bar_eq {u v : ℂ} (h : ‖u-v‖ = 1) :
    (u-v)*(conj u-conj v) = 1 := by
  rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

private theorem unit_of_bar {u v : ℂ} (h : (u-v)*(conj u-conj v) = 1) :
    ‖u-v‖ = 1 := by
  rw [← map_sub] at h
  have hn := congrArg norm h
  rw [Complex.norm_mul, Complex.norm_conj, norm_one] at hn
  nlinarith [norm_nonneg (u-v)]

/-- The three-center decoder, with the two coordinates in each slot initially
independent. For physical data the capitalized coordinates are conjugates. -/
private def readThree (u v t U V T : ℂ) : ℂ :=
  u + ((u-v)/(U-V) - (u-t)/(U-T))/(v-t)

private lemma ratio {z w u U v V : ℂ} (hUV : U ≠ V)
    (hu : (z-u)*(w-U) = 1) (hv : (z-v)*(w-V) = 1) :
    (u-v)/(U-V) = -(z-u)*(z-v) := by
  apply (div_eq_iff (sub_ne_zero.mpr hUV)).2
  linear_combination (z-u)*hv - (z-v)*hu

private lemma read_eq {z w u v t U V T : ℂ} (huv : U ≠ V) (hut : U ≠ T) (hvt : v ≠ t)
    (hu : (z-u)*(w-U) = 1) (hv : (z-v)*(w-V) = 1) (ht : (z-t)*(w-T) = 1) :
    readThree u v t U V T = z := by
  rw [readThree, ratio huv hu hv, ratio hut hu ht]
  field_simp
  ring

private lemma real_dual {k : ℕ} (hk : 3 ≤ k) (s : Fin k ↪ ℂ) (z w : ℂ)
    (hu : ∀ i, (z-s i)*(w-conj (s i))=1) : w = conj z := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  have A := (starRingEnd ℂ).injective.ne (s.injective.ne (show i ≠ j from ne_of_apply_ne Fin.val (by decide : (0:ℕ) ≠ 1)))
  have B := (starRingEnd ℂ).injective.ne (s.injective.ne (show i ≠ l from ne_of_apply_ne Fin.val (by decide : (0:ℕ) ≠ 2)))
  have C := s.injective.ne (show j ≠ l from ne_of_apply_ne Fin.val (by decide : (1:ℕ) ≠ 2))
  have hv (d) : (conj w-s d)*(conj z-conj (s d))=1 := by
    simpa only [map_mul, map_sub, starRingEnd_self_apply, map_one, mul_comm] using
      congrArg (starRingEnd ℂ) (hu d)
  have eq := (read_eq A B C (hv i) (hv j) (hv l)).symm.trans (read_eq A B C (hu i) (hu j) (hu l))
  simpa only [starRingEnd_self_apply] using congrArg (starRingEnd ℂ) eq

private lemma isIntegral_site (K : Subfield ℂ) {a b z : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) (hA : conj a ∈ K) (hB : conj b ∈ K)
    (hab : a ≠ b) (haz : ‖a-z‖ = 1) (hbz : ‖b-z‖ = 1) : IsIntegral K z := by
  let A : K := ⟨a,ha⟩
  let B : K := ⟨b,hb⟩
  let d : K := ⟨(a-b)/(conj a-conj b), K.div_mem (K.sub_mem ha hb) (K.sub_mem hA hB)⟩
  let f : K[X] := (X - C A)*(X - C B) + C d
  refine ⟨f, ?_, ?_⟩
  · apply ((monic_X_sub_C A).mul (monic_X_sub_C B)).add_of_left
    refine degree_C_le.trans_lt ?_
    rw [degree_mul, degree_X_sub_C, degree_X_sub_C]
    decide
  · have he := isRoot_chord_of_unit hab haz hbz
    simp [f]
    change (z-a)*(z-b)+(a-b)/(conj a-conj b) = 0
    simpa only [chord, IsRoot, eval_add, eval_mul, eval_sub, eval_C, eval_X] using he

private lemma dual_mem (K : Subfield ℂ) {z u : ℂ} (hz : z ∈ K) (hu : u ∈ K)
    (hU : conj u ∈ K) (hzu : ‖z-u‖ = 1) : conj z ∈ K := by
  have he := eq_inv_of_mul_eq_one_right (bar_eq hzu)
  rw [show conj z = (z-u)⁻¹ + conj u from sub_eq_iff_eq_add.mp he]
  exact K.add_mem (K.inv_mem (K.sub_mem hz hu)) hU

private lemma pin_mem (K : Subfield ℂ) {k : ℕ} (hk : 3 ≤ k) (s : Fin k ↪ ℂ) (z : ℂ)
    (hs : ∀ i, s i ∈ K) (hS : ∀ i, conj (s i) ∈ K) (hu : ∀ i, ‖z-s i‖ = 1) : z ∈ K := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  have A := (starRingEnd ℂ).injective.ne (s.injective.ne
    (show i ≠ j from ne_of_apply_ne Fin.val (by decide : (0:ℕ) ≠ 1)))
  have B := (starRingEnd ℂ).injective.ne (s.injective.ne
    (show i ≠ l from ne_of_apply_ne Fin.val (by decide : (0:ℕ) ≠ 2)))
  have C := s.injective.ne (show j ≠ l from ne_of_apply_ne Fin.val (by decide : (1:ℕ) ≠ 2))
  rw [← read_eq A B C (bar_eq (hu i)) (bar_eq (hu j)) (bar_eq (hu l))]
  exact K.add_mem (hs i) (K.div_mem (K.sub_mem
    (K.div_mem (K.sub_mem (hs i) (hs j)) (K.sub_mem (hS i) (hS j)))
    (K.div_mem (K.sub_mem (hs i) (hs l)) (K.sub_mem (hS i) (hS l)))) (K.sub_mem (hs j) (hs l)))

/-- A transported bilinear solution at the two endpoints of an eligible chord
is again a *physical* unit center. Its second coordinate was not assumed real-dual. -/
private lemma transport_pair {a b z w : ℂ} (hab : a ≠ b) (hd : ‖a-b‖ ≤ 2)
    (ha : (z-a)*(w-conj a) = 1) (hb : (z-b)*(w-conj b) = 1) :
    (‖a-z‖ = 1 ∧ ‖b-z‖ = 1) ∧ w = conj z := by
  have hu : (chord a b).IsRoot z := by
    simp only [chord, IsRoot, eval_add, eval_sub, eval_mul, eval_X, eval_C]
    rw [ratio ((starRingEnd ℂ).injective.ne hab) ha hb]
    ring
  have hu' := (isRoot_chord_iff hab hd z).mp hu
  refine ⟨hu', (sub_left_inj (a := conj a)).mp (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ha) ?_)⟩
  exact ha.trans (bar_eq ((norm_sub_rev z a).trans hu'.1)).symm

private lemma transport_bar {K : Subfield ℂ} {E : IntermediateField K ℂ} (σ : E →ₐ[K] ℂ)
    {z w u U : ℂ} (hz : z ∈ E) (hw : w ∈ E) (hu : u ∈ E) (hU : U ∈ E)
    (he : (z-u)*(w-U)=1) :
    (σ ⟨z,hz⟩-σ ⟨u,hu⟩)*(σ ⟨w,hw⟩-σ ⟨U,hU⟩) = 1 := by
  have h : ((⟨z,hz⟩ : E) - ⟨u,hu⟩)*((⟨w,hw⟩ : E)-⟨U,hU⟩) = 1 := Subtype.ext he
  simpa only [map_mul, map_sub, map_one] using congrArg σ h

private lemma ext_site {a b c z w : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haz : ‖a-z‖ = 1) (hbz : ‖b-z‖ = 1) (hcz : ‖c-z‖ = 1)
    (haw : ‖a-w‖ = 1) (hbw : ‖b-w‖ = 1) (hcw : ‖c-w‖ = 1) : z = w := by
  have ru {x y : ℂ} (h : ‖x-y‖ = 1) := bar_eq ((norm_sub_rev y x).trans h)
  exact (read_eq ((starRingEnd ℂ).injective.ne hab) ((starRingEnd ℂ).injective.ne hac)
    hbc (ru haz) (ru hbz) (ru hcz)).symm.trans (read_eq ((starRingEnd ℂ).injective.ne hab)
    ((starRingEnd ℂ).injective.ne hac) hbc (ru haw) (ru hbw) (ru hcw))

variable {k : ℕ} {a b : Fin k → ℂ} {c : ℂ}

/-- A packet with endpoints (and their conjugates) in `K` generates a finite
field of degree at most the size of the witness list. The field contains all
its sites, the common pin, and their conjugates. Properness is needed to read
an entire embedding back from the one image of the common pin. -/
theorem matching_field (K : Subfield ℂ) (M : Matching a b c) (hk : 3 ≤ k)
    (hab : ∀ i, a i ≠ b i) (ha : ∀ i, a i ≠ c) (hb : ∀ i, b i ≠ c)
    (hK : ∀ i, a i ∈ K ∧ conj (a i) ∈ K ∧ b i ∈ K ∧ conj (b i) ∈ K) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧
      Module.finrank K E ≤ (witnesses a b).ncard ∧ c ∈ E ∧ conj c ∈ E ∧
      ∀ i, M.site i ∈ E ∧ conj (M.site i) ∈ E := by
  classical
  let E := IntermediateField.adjoin K (Set.range M.site)
  have hs (i) : M.site i ∈ E := IntermediateField.subset_adjoin K _ ⟨i,rfl⟩
  have base {x : ℂ} (hx : x ∈ K) : x ∈ E := E.algebraMap_mem (⟨x,hx⟩ : K)
  have fix (σ : E →ₐ[K] ℂ) {x : ℂ} (hx : x ∈ K) : σ ⟨x,base hx⟩ = x := σ.commutes (⟨x,hx⟩ : K)
  have hS (i) : conj (M.site i) ∈ E := dual_mem E.toSubfield (hs i) (base (hK i).1)
    (base (hK i).2.1) ((norm_sub_rev ..).trans (M.left_unit i))
  have hc : c ∈ E := pin_mem E.toSubfield hk M.site c hs hS M.common_unit
  let i0 : Fin k := ⟨0, by omega⟩
  have hC : conj c ∈ E := dual_mem E.toSubfield hc (hs i0) (hS i0) (M.common_unit i0)
  let : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin (fun z hz ↦ by
    obtain ⟨i,rfl⟩ := hz
    exact isIntegral_site K (hK i).1 (hK i).2.2.1 (hK i).2.1 (hK i).2.2.2 (hab i)
      (M.left_unit i) (M.right_unit i))
  let val (σ : E →ₐ[K] ℂ) := σ (⟨c,hc⟩ : E)
  let site (σ : E →ₐ[K] ℂ) : Fin k ↪ ℂ :=
    ⟨fun i ↦ σ ⟨M.site i,hs i⟩, fun i j he ↦ M.site.injective (Subtype.mk.inj (σ.toRingHom.injective he))⟩
  have bar (σ : E →ₐ[K] ℂ) (i : Fin k) :
      (‖a i - site σ i‖ = 1 ∧ ‖b i - site σ i‖ = 1) ∧ σ ⟨conj (M.site i), hS i⟩ = conj (site σ i) := by
    apply transport_pair (hab i)
    · simpa only [dist_eq_norm, M.left_unit i, M.right_unit i, one_add_one_eq_two] using
        dist_triangle_right (a i) (b i) (M.site i)
    · have hw := transport_bar σ (hs i) (hS i) (base (hK i).1) (base (hK i).2.1)
        (bar_eq ((norm_sub_rev ..).trans (M.left_unit i)))
      rwa [fix σ (hK i).1, fix σ (hK i).2.1] at hw
    · have hw := transport_bar σ (hs i) (hS i) (base (hK i).2.2.1) (base (hK i).2.2.2)
        (bar_eq ((norm_sub_rev ..).trans (M.right_unit i)))
      rwa [fix σ (hK i).2.2.1, fix σ (hK i).2.2.2] at hw
  have common (σ : E →ₐ[K] ℂ) (i : Fin k) : ‖val σ - site σ i‖ = 1 := by
    have h (j) := transport_bar σ hc hC (hs j) (hS j) (bar_eq (M.common_unit j))
    have h' (j) : (val σ-site σ j)*(σ ⟨conj c,hC⟩-conj (site σ j))=1 := (bar σ j).2 ▸ h j
    exact unit_of_bar ((real_dual hk (site σ) _ _ h') ▸ h' i)
  have mem (σ) : val σ ∈ witnesses a b := ⟨⟨site σ,fun i ↦ (bar σ i).1.1,
    fun i ↦ (bar σ i).1.2,common σ⟩⟩
  have inj : Function.Injective val := by
    intro σ τ he
    apply IntermediateField.adjoin_algHom_ext K
    rintro z ⟨i,rfl⟩
    have non (x : ℂ) (hx : x ∈ K) (hne : x ≠ c) : x ≠ val σ := by
      intro heq
      exact hne (Subtype.mk.inj (σ.toRingHom.injective ((fix σ hx).trans heq)))
    apply ext_site (hab i) (non _ (hK i).1 (ha i)) (non _ (hK i).2.2.1 (hb i))
      (bar σ i).1.1 (bar σ i).1.2 (common σ i) (bar τ i).1.1 (bar τ i).1.2
    exact he ▸ common τ i
  have hf : Finite (witnesses a b) := (witnesses_finite_eight hab (by omega)).1
  refine ⟨E,inferInstance,?_,hc,hC,fun i ↦ ⟨hs i,hS i⟩⟩
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable, Field.finSepDegree_eq_of_isAlgClosed K E ℂ]
  exact Nat.card_le_card_of_injective (fun σ ↦ (⟨val σ, mem σ⟩ : witnesses a b))
    (fun _ _ h ↦ inj (Subtype.mk.inj h))

end
end PacketField
end Audit104.PairRoots
