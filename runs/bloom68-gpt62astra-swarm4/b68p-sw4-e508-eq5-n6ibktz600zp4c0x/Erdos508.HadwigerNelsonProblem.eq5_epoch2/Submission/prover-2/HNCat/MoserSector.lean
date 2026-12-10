import Submission.HNCat.SeamCore
import Submission.HNCat.MoserCoords

/-!
# Alternating spare sectors exclude a Moser spindle

The bit closures give actual *support* on entire open sectors. Thus both
spares are forbidden at each rotated spindle site by single-parent exclusion.
The coloring selected by the model is proper and belongs to those supports.
-/

namespace HNCat

open Set Filter
open scoped Topology Real

local notation "γ" => circleMap 0 1

/-- The interface of `HNCat.BasicGeom`'s `regular_parent_exclusion`. -/
abbrev RegularParentExclusion (M : OpenModel) : Prop :=
  ∀ {i : Digit} {o v : ℂ} {t : ℝ},
    (∀ᶠ s in 𝓝 t, i ∈ allowed M (circleMap o 1 s)) → ‖v‖ = 1 →
    v ≠ γ t → v ≠ -γ t → i ∉ allowed M (circleMap o 1 t + v)

/-- Membership in a bit closure still gives membership in the corresponding
closed support, including at angles outside the regular set. -/
theorem TriangleTrace.closure_B_subset_allowed {M : OpenModel} {o : ℂ} {l m : Digit}
    (T : TriangleTrace M o l m) (b : Bool) :
    closure (T.B b) ⊆ {t | TriangleTrace.digit l m b ∈ allowed M (circleMap o 1 t)} := by
  change closure (T.B b) ⊆ (circleMap o 1) ⁻¹' closure (M.part (TriangleTrace.digit l m b))
  exact closure_minimal (fun _ ht => ht.2) (isClosed_closure.preimage (continuous_circleMap o 1))

private theorem rotated_exclusion {M : OpenModel} (parent : RegularParentExclusion M)
    {i : Digit} {o : ℂ} {φ a b : ℝ}
    (localSupport : ∀ᶠ s in 𝓝 (φ+a), i ∈ allowed M (circleMap o 1 s))
    (hne : γ b ≠ γ a) (hanti : γ b ≠ -γ a) :
    i ∉ allowed M (o + γ φ * (γ a + γ b)) := by
  have rot (t : ℝ) : γ (φ+t) = γ φ * γ t := by simpa using (circleMap_zero_mul 1 1 φ t).symm
  have hinj := mul_right_injective₀ (circleMap_ne_center (θ := φ) (c := 0) one_ne_zero)
  have hn : γ (φ+b) ≠ γ (φ+a) := fun he => hne (hinj (by simpa only [rot] using he))
  have ha : γ (φ+b) ≠ -γ (φ+a) := fun he => hanti (hinj (by simpa only [rot, mul_neg] using he))
  have hp := parent (v := γ (φ+b)) localSupport (by simp) hn ha
  have hc : circleMap o 1 (φ+a) = o + γ (φ+a) := by simp [circleMap]
  simpa only [hc, rot, add_assoc, mul_add] using hp

/-- At every rotated and translated spindle site both spare digits are absent
from the allowed list. The sector endpoints are never used. -/
theorem moser_spares_forbidden {M : OpenModel} {o : ℂ} {l m : Digit}
    (T : TriangleTrace M o l m) {φ : ℝ} {b : Bool}
    (pos : ∀ t, 0 < Real.sin (3*(t-φ)) → t ∈ closure (T.B b))
    (neg : ∀ t, Real.sin (3*(t-φ)) < 0 → t ∈ closure (T.B (!b)))
    (parent : RegularParentExclusion M) (n : Moser.Site) :
    l ∉ allowed M (o + γ φ * Moser.vertex n) ∧ m ∉ allowed M (o + γ φ * Moser.vertex n) := by
  obtain ⟨a, d, sum, diff, anti, ha, hd⟩ := Moser.parents n
  let σ (t : ℝ) := Real.sin (3*(t-φ))
  have cont : Continuous σ := by dsimp [σ]; fun_prop
  have hp : 0 < σ (φ+a) := by simpa [σ] using ha
  have hm : σ (φ+d) < 0 := by simpa [σ] using hd
  have H₁ : ∀ᶠ s in 𝓝 (φ+a), TriangleTrace.digit l m b ∈ allowed M (circleMap o 1 s) := by
    filter_upwards [(isOpen_lt continuous_const cont).mem_nhds hp] with s hs
    exact T.closure_B_subset_allowed b (pos s hs)
  have H₂ : ∀ᶠ s in 𝓝 (φ+d), TriangleTrace.digit l m (!b) ∈ allowed M (circleMap o 1 s) := by
    filter_upwards [(isOpen_lt cont continuous_const).mem_nhds hm] with s hs
    exact T.closure_B_subset_allowed (!b) (neg s hs)
  have e₁ := rotated_exclusion parent H₁ diff.symm (fun he => anti (by rw [he, neg_neg]))
  have e₂ := rotated_exclusion parent H₂ diff anti
  rw [sum] at e₁
  rw [add_comm (γ d) (γ a), sum] at e₂
  cases b with
  | false => exact ⟨e₁, e₂⟩
  | true => exact ⟨e₂, e₁⟩

namespace Moser

/-- The two vertices opposite the shared edge in a three-colored diamond
have the same color. This does not require the palette entries to be distinct. -/
private theorem diamond {α : Type*} {i j k h p q t : α}
    (H : h = i ∨ h = j ∨ h = k) (P : p = i ∨ p = j ∨ p = k)
    (Q : q = i ∨ q = j ∨ q = k) (T : t = i ∨ t = j ∨ t = k)
    (a : h ≠ p) (b : h ≠ q) (c : p ≠ q) (d : p ≠ t) (e : q ≠ t) : h = t := by
  grind

/-- The two diamonds identify both tips with the hub's color, contradicting
properness of the tip-to-tip edge. -/
theorem no_three_coloring {α : Type*} {i j k : α} (c : Site → α)
    (palette : ∀ n, c n ∈ ({i,j,k} : Set α)) (proper : ∀ {a b}, Edge a b → c a ≠ c b) : False := by
  have collapse {u v t : Site} (a : Edge .hub u) (b : Edge .hub v) (e : Edge u v)
      (f : Edge u t) (g : Edge v t) : c .hub = c t :=
    diamond (palette _) (palette _) (palette _) (palette _) (proper a) (proper b)
      (proper e) (proper f) (proper g)
  exact proper .bridge ((collapse .hp .hq .pq .pt .qt).symm.trans (collapse .hp' .hq' .pq' .pt' .qt'))

end Moser

/-- An alternating pair of closed spare traces cannot occur at a triangle
center. Supply `regular_parent_exclusion` for the last argument. -/
theorem moser_sector_false {M : OpenModel} {o : ℂ} {i j k l m : Digit}
    (T : TriangleTrace M o l m) (P : TriangleSpares i j k l m)
    (sp : ∃ φ : ℝ, ∃ b : Bool,
      (∀ t, 0 < Real.sin (3*(t-φ)) → t ∈ closure (T.B b)) ∧
      (∀ t, Real.sin (3*(t-φ)) < 0 → t ∈ closure (T.B (!b))))
    (parent : RegularParentExclusion M) : False := by
  obtain ⟨φ, b, hp, hm⟩ := sp
  let f (n : Moser.Site) := o + γ φ * Moser.vertex n
  apply Moser.no_three_coloring (i := i) (j := j) (k := k) (fun n => M.col (f n))
  · intro n
    have hc : M.col (f n) ∈ allowed M (f n) := M.in_support _
    have h := moser_spares_forbidden T hp hm parent n
    apply notMem_compl_iff.mp
    rw [P.compl_eq]
    change ¬ (M.col (f n) = l ∨ M.col (f n) = m)
    rintro (e | e)
    · exact h.1 (e ▸ hc)
    · exact h.2 (e ▸ hc)
  · intro a d edge
    apply M.proper
    dsimp only [f]
    rw [dist_add_left, dist_eq_norm, ← mul_sub, norm_mul]
    simpa [dist_eq_norm] using Moser.edge_dist edge

end HNCat
