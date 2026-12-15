import Mathlib

/-!
# The five-coordinate Wenger graph is C₁₀-free

Four explicit incidence equations yield a bipartite graph with `2q⁵` vertices
and `q⁶` edges over every finite field. A five-moment Vandermonde argument
proves `C₁₀`-freeness in every characteristic. No girth-12 claim is made.
-/

namespace E571WengerPentagon

variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
/-- If five weighted moments vanish, a nonzero weight cannot occur at a unique abscissa. -/
lemma first_repeats
    (x₁ x₂ x₃ x₄ x₅ t₁ t₂ t₃ t₄ t₅ : K)
    (ht₁ : t₁ ≠ 0)
    (h₀ : t₁+t₂+t₃+t₄+t₅ = 0)
    (h₁ : x₁*t₁+x₂*t₂+x₃*t₃+x₄*t₄+x₅*t₅ = 0)
    (h₂ : x₁^2*t₁+x₂^2*t₂+x₃^2*t₃+x₄^2*t₄+x₅^2*t₅ = 0)
    (h₃ : x₁^3*t₁+x₂^3*t₂+x₃^3*t₃+x₄^3*t₄+x₅^3*t₅ = 0)
    (h₄ : x₁^4*t₁+x₂^4*t₂+x₃^4*t₃+x₄^4*t₄+x₅^4*t₅ = 0) :
    x₁=x₂ ∨ x₁=x₃ ∨ x₁=x₄ ∨ x₁=x₅ := by
  by_contra hn
  have h12 : x₁ ≠ x₂ := fun h => hn (Or.inl h)
  have h13 : x₁ ≠ x₃ := fun h => hn (Or.inr (Or.inl h))
  have h14 : x₁ ≠ x₄ := fun h => hn (Or.inr (Or.inr (Or.inl h)))
  have h15 : x₁ ≠ x₅ := fun h => hn (Or.inr (Or.inr (Or.inr h)))
  have hprod : (x₁-x₂)*(x₁-x₃)*(x₁-x₄)*(x₁-x₅)*t₁ = 0 := by
    linear_combination h₄ - (x₂+x₃+x₄+x₅)*h₃ +
      (x₂*x₃+x₂*x₄+x₂*x₅+x₃*x₄+x₃*x₅+x₄*x₅)*h₂ -
      (x₂*x₃*x₄+x₂*x₃*x₅+x₂*x₄*x₅+x₃*x₄*x₅)*h₁ +
      (x₂*x₃*x₄*x₅)*h₀
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13))
      (sub_ne_zero.mpr h14)) (sub_ne_zero.mpr h15)) ht₁ hprod


set_option maxHeartbeats 3000000 in
/-- Five nonzero weights with vanishing moments cannot sit on a properly
    coloured cyclic sequence of five abscissae. -/
theorem five_moments_no_odd_cycle
    (x₁ x₂ x₃ x₄ x₅ t₁ t₂ t₃ t₄ t₅ : K)
    (hx₁₂ : x₁ ≠ x₂) (hx₂₃ : x₂ ≠ x₃) (hx₃₄ : x₃ ≠ x₄)
    (hx₄₅ : x₄ ≠ x₅) (hx₅₁ : x₅ ≠ x₁)
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : t₃ ≠ 0) (ht₄ : t₄ ≠ 0) (ht₅ : t₅ ≠ 0)
    (h₀ : t₁+t₂+t₃+t₄+t₅ = 0)
    (h₁ : x₁*t₁+x₂*t₂+x₃*t₃+x₄*t₄+x₅*t₅ = 0)
    (h₂ : x₁^2*t₁+x₂^2*t₂+x₃^2*t₃+x₄^2*t₄+x₅^2*t₅ = 0)
    (h₃ : x₁^3*t₁+x₂^3*t₂+x₃^3*t₃+x₄^3*t₄+x₅^3*t₅ = 0)
    (h₄ : x₁^4*t₁+x₂^4*t₂+x₃^4*t₃+x₄^4*t₄+x₅^4*t₅ = 0) : False := by
  have r₁ := first_repeats x₁ x₂ x₃ x₄ x₅ t₁ t₂ t₃ t₄ t₅ ht₁ h₀ h₁ h₂ h₃ h₄
  have r₂ : x₂=x₃ ∨ x₂=x₄ ∨ x₂=x₅ ∨ x₂=x₁ := by
    apply first_repeats x₂ x₃ x₄ x₅ x₁ t₂ t₃ t₄ t₅ t₁ ht₂
    all_goals first | linear_combination h₀ | linear_combination h₁ | linear_combination h₂ |
      linear_combination h₃ | linear_combination h₄
  have r₃ : x₃=x₄ ∨ x₃=x₅ ∨ x₃=x₁ ∨ x₃=x₂ := by
    apply first_repeats x₃ x₄ x₅ x₁ x₂ t₃ t₄ t₅ t₁ t₂ ht₃
    all_goals first | linear_combination h₀ | linear_combination h₁ | linear_combination h₂ |
      linear_combination h₃ | linear_combination h₄
  have r₄ : x₄=x₅ ∨ x₄=x₁ ∨ x₄=x₂ ∨ x₄=x₃ := by
    apply first_repeats x₄ x₅ x₁ x₂ x₃ t₄ t₅ t₁ t₂ t₃ ht₄
    all_goals first | linear_combination h₀ | linear_combination h₁ | linear_combination h₂ |
      linear_combination h₃ | linear_combination h₄
  have r₅ : x₅=x₁ ∨ x₅=x₂ ∨ x₅=x₃ ∨ x₅=x₄ := by
    apply first_repeats x₅ x₁ x₂ x₃ x₄ t₅ t₁ t₂ t₃ t₄ ht₅
    all_goals first | linear_combination h₀ | linear_combination h₁ | linear_combination h₂ |
      linear_combination h₃ | linear_combination h₄
  aesop


/-- A point or line has one parameter and four remaining coordinates. -/
abbrev Vertex (K : Type*) := K × (Fin 4 → K)

/-- The four-equation Wenger incidence relation. -/
def Incidence (p l : Vertex K) : Prop :=
  ∀ i : Fin 4, p.2 i + l.2 i = p.1 ^ (i.val+1) * l.1

lemma point_eq_of_param_eq (p p' l : Vertex K)
    (hp : Incidence p l) (hp' : Incidence p' l) (h : p.1=p'.1) : p=p' := by
  apply Prod.ext h
  funext i
  apply add_right_cancel (b := l.2 i)
  calc
    p.2 i+l.2 i = p.1^(i.val+1)*l.1 := hp i
    _ = p'.1^(i.val+1)*l.1 := by rw [h]
    _ = p'.2 i+l.2 i := (hp' i).symm

lemma line_eq_of_param_eq (p l l' : Vertex K)
    (hl : Incidence p l) (hl' : Incidence p l') (h : l.1=l'.1) : l=l' := by
  apply Prod.ext h
  funext i
  apply add_left_cancel (a := p.2 i)
  calc
    p.2 i+l.2 i = p.1^(i.val+1)*l.1 := hl i
    _ = p.1^(i.val+1)*l'.1 := by rw [h]
    _ = p.2 i+l'.2 i := (hl' i).symm

set_option maxHeartbeats 3000000 in
/-- There is no simple ten-cycle in the four-equation incidence relation. -/
theorem no_decagon (p₁ p₂ p₃ p₄ p₅ l₁ l₂ l₃ l₄ l₅ : Vertex K)
    (hp₁₂ : p₁≠p₂) (hp₂₃ : p₂≠p₃) (hp₃₄ : p₃≠p₄)
    (hp₄₅ : p₄≠p₅) (hp₅₁ : p₅≠p₁)
    (hl₁₅ : l₁≠l₅) (hl₂₁ : l₂≠l₁) (hl₃₂ : l₃≠l₂)
    (hl₄₃ : l₄≠l₃) (hl₅₄ : l₅≠l₄)
    (h₁₁ : Incidence p₁ l₁) (h₁₅ : Incidence p₁ l₅)
    (h₂₂ : Incidence p₂ l₂) (h₂₁ : Incidence p₂ l₁)
    (h₃₃ : Incidence p₃ l₃) (h₃₂ : Incidence p₃ l₂)
    (h₄₄ : Incidence p₄ l₄) (h₄₃ : Incidence p₄ l₃)
    (h₅₅ : Incidence p₅ l₅) (h₅₄ : Incidence p₅ l₄) : False := by
  have hx₁₂ : p₁.1≠p₂.1 := fun he => hp₁₂ (point_eq_of_param_eq p₁ p₂ l₁ h₁₁ h₂₁ he)
  have hx₂₃ : p₂.1≠p₃.1 := fun he => hp₂₃ (point_eq_of_param_eq p₂ p₃ l₂ h₂₂ h₃₂ he)
  have hx₃₄ : p₃.1≠p₄.1 := fun he => hp₃₄ (point_eq_of_param_eq p₃ p₄ l₃ h₃₃ h₄₃ he)
  have hx₄₅ : p₄.1≠p₅.1 := fun he => hp₄₅ (point_eq_of_param_eq p₄ p₅ l₄ h₄₄ h₅₄ he)
  have hx₅₁ : p₅.1≠p₁.1 := fun he => hp₅₁ (point_eq_of_param_eq p₅ p₁ l₅ h₅₅ h₁₅ he)
  have hu₁₅ : l₁.1≠l₅.1 := fun he => hl₁₅ (line_eq_of_param_eq p₁ l₁ l₅ h₁₁ h₁₅ he)
  have hu₂₁ : l₂.1≠l₁.1 := fun he => hl₂₁ (line_eq_of_param_eq p₂ l₂ l₁ h₂₂ h₂₁ he)
  have hu₃₂ : l₃.1≠l₂.1 := fun he => hl₃₂ (line_eq_of_param_eq p₃ l₃ l₂ h₃₃ h₃₂ he)
  have hu₄₃ : l₄.1≠l₃.1 := fun he => hl₄₃ (line_eq_of_param_eq p₄ l₄ l₃ h₄₄ h₄₃ he)
  have hu₅₄ : l₅.1≠l₄.1 := fun he => hl₅₄ (line_eq_of_param_eq p₅ l₅ l₄ h₅₅ h₅₄ he)
  have hm (i : Fin 4) :
      p₁.1^(i.val+1)*(l₁.1-l₅.1) + p₂.1^(i.val+1)*(l₂.1-l₁.1) +
      p₃.1^(i.val+1)*(l₃.1-l₂.1) + p₄.1^(i.val+1)*(l₄.1-l₃.1) +
      p₅.1^(i.val+1)*(l₅.1-l₄.1) = 0 := by
    have a₁ := h₁₁ i; have b₁ := h₁₅ i
    have a₂ := h₂₂ i; have b₂ := h₂₁ i
    have a₃ := h₃₃ i; have b₃ := h₃₂ i
    have a₄ := h₄₄ i; have b₄ := h₄₃ i
    have a₅ := h₅₅ i; have b₅ := h₅₄ i
    linear_combination -a₁+b₁-a₂+b₂-a₃+b₃-a₄+b₄-a₅+b₅
  have h₀ : (l₁.1-l₅.1)+(l₂.1-l₁.1)+(l₃.1-l₂.1)+(l₄.1-l₃.1)+(l₅.1-l₄.1)=0 := by ring
  apply five_moments_no_odd_cycle p₁.1 p₂.1 p₃.1 p₄.1 p₅.1
    (l₁.1-l₅.1) (l₂.1-l₁.1) (l₃.1-l₂.1) (l₄.1-l₃.1) (l₅.1-l₄.1)
    hx₁₂ hx₂₃ hx₃₄ hx₄₅ hx₅₁ (sub_ne_zero.mpr hu₁₅) (sub_ne_zero.mpr hu₂₁)
    (sub_ne_zero.mpr hu₃₂) (sub_ne_zero.mpr hu₄₃) (sub_ne_zero.mpr hu₅₄) h₀
  · simpa using hm 0
  · simpa using hm 1
  · simpa using hm 2
  · simpa using hm 3

abbrev Vertices (K : Type*) := Vertex K ⊕ Vertex K

def incidenceRel : Vertices K → Vertices K → Prop
  | .inl p, .inr l => Incidence p l
  | .inr l, .inl p => Incidence p l
  | _, _ => False

def incidenceGraph (K : Type*) [Field K] : SimpleGraph (Vertices K) where
  Adj := incidenceRel
  symm.symm := by intro a b h; cases a <;> cases b <;> exact h
  loopless.irrefl := by intro a; cases a <;> simp [incidenceRel]

lemma line_of_point_adj (p : Vertex K) (v : Vertices K)
    (h : (incidenceGraph K).Adj (.inl p) v) : ∃ l, v = .inr l := by
  cases v with
  | inl p' => exact h.elim
  | inr l => exact ⟨l,rfl⟩

lemma point_of_line_adj (l : Vertex K) (v : Vertices K)
    (h : (incidenceGraph K).Adj (.inr l) v) : ∃ p, v = .inl p := by
  cases v with
  | inr l' => exact h.elim
  | inl p => exact ⟨p,rfl⟩

set_option maxHeartbeats 3000000 in
lemma no_decagon_copy_starting_point
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 10) (incidenceGraph K))
    (p₁ : Vertex K) (hp₁ : f 0 = .inl p₁) : False := by
  have h01 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 0 1)
  have h12 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 1 2)
  have h23 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 2 3)
  have h34 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 3 4)
  have h45 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 4 5)
  have h56 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 5 6)
  have h67 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 6 7)
  have h78 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 7 8)
  have h89 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 8 9)
  have h90 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 9 0)
  change (incidenceGraph K).Adj (f 0) (f 1) at h01
  change (incidenceGraph K).Adj (f 1) (f 2) at h12
  change (incidenceGraph K).Adj (f 2) (f 3) at h23
  change (incidenceGraph K).Adj (f 3) (f 4) at h34
  change (incidenceGraph K).Adj (f 4) (f 5) at h45
  change (incidenceGraph K).Adj (f 5) (f 6) at h56
  change (incidenceGraph K).Adj (f 6) (f 7) at h67
  change (incidenceGraph K).Adj (f 7) (f 8) at h78
  change (incidenceGraph K).Adj (f 8) (f 9) at h89
  change (incidenceGraph K).Adj (f 9) (f 0) at h90
  obtain ⟨l₁,hl₁⟩ := line_of_point_adj p₁ (f 1) (by simpa [hp₁] using h01)
  obtain ⟨p₂,hp₂⟩ := point_of_line_adj l₁ (f 2) (by simpa [hl₁] using h12)
  obtain ⟨l₂,hl₂⟩ := line_of_point_adj p₂ (f 3) (by simpa [hp₂] using h23)
  obtain ⟨p₃,hp₃⟩ := point_of_line_adj l₂ (f 4) (by simpa [hl₂] using h34)
  obtain ⟨l₃,hl₃⟩ := line_of_point_adj p₃ (f 5) (by simpa [hp₃] using h45)
  obtain ⟨p₄,hp₄⟩ := point_of_line_adj l₃ (f 6) (by simpa [hl₃] using h56)
  obtain ⟨l₄,hl₄⟩ := line_of_point_adj p₄ (f 7) (by simpa [hp₄] using h67)
  obtain ⟨p₅,hp₅⟩ := point_of_line_adj l₄ (f 8) (by simpa [hl₄] using h78)
  obtain ⟨l₅,hl₅⟩ := line_of_point_adj p₅ (f 9) (by simpa [hp₅] using h89)
  have hi₁₁ : Incidence p₁ l₁ := by rw [hp₁,hl₁] at h01; exact h01
  have hi₁₅ : Incidence p₁ l₅ := by rw [hp₁,hl₅] at h90; exact h90
  have hi₂₁ : Incidence p₂ l₁ := by rw [hp₂,hl₁] at h12; exact h12
  have hi₂₂ : Incidence p₂ l₂ := by rw [hp₂,hl₂] at h23; exact h23
  have hi₃₂ : Incidence p₃ l₂ := by rw [hp₃,hl₂] at h34; exact h34
  have hi₃₃ : Incidence p₃ l₃ := by rw [hp₃,hl₃] at h45; exact h45
  have hi₄₃ : Incidence p₄ l₃ := by rw [hp₄,hl₃] at h56; exact h56
  have hi₄₄ : Incidence p₄ l₄ := by rw [hp₄,hl₄] at h67; exact h67
  have hi₅₄ : Incidence p₅ l₄ := by rw [hp₅,hl₄] at h78; exact h78
  have hi₅₅ : Incidence p₅ l₅ := by rw [hp₅,hl₅] at h89; exact h89
  apply no_decagon p₁ p₂ p₃ p₄ p₅ l₁ l₂ l₃ l₄ l₅
  · have h : f 0 ≠ f 2 := f.injective.ne (by decide); simpa only [hp₁,hp₂,ne_eq,Sum.inl.injEq] using h
  · have h : f 2 ≠ f 4 := f.injective.ne (by decide); simpa only [hp₂,hp₃,ne_eq,Sum.inl.injEq] using h
  · have h : f 4 ≠ f 6 := f.injective.ne (by decide); simpa only [hp₃,hp₄,ne_eq,Sum.inl.injEq] using h
  · have h : f 6 ≠ f 8 := f.injective.ne (by decide); simpa only [hp₄,hp₅,ne_eq,Sum.inl.injEq] using h
  · have h : f 8 ≠ f 0 := f.injective.ne (by decide); simpa only [hp₅,hp₁,ne_eq,Sum.inl.injEq] using h
  · have h : f 1 ≠ f 9 := f.injective.ne (by decide); simpa only [hl₁,hl₅,ne_eq,Sum.inr.injEq] using h
  · have h : f 3 ≠ f 1 := f.injective.ne (by decide); simpa only [hl₂,hl₁,ne_eq,Sum.inr.injEq] using h
  · have h : f 5 ≠ f 3 := f.injective.ne (by decide); simpa only [hl₃,hl₂,ne_eq,Sum.inr.injEq] using h
  · have h : f 7 ≠ f 5 := f.injective.ne (by decide); simpa only [hl₄,hl₃,ne_eq,Sum.inr.injEq] using h
  · have h : f 9 ≠ f 7 := f.injective.ne (by decide); simpa only [hl₅,hl₄,ne_eq,Sum.inr.injEq] using h
  · exact hi₁₁
  · exact hi₁₅
  · exact hi₂₂
  · exact hi₂₁
  · exact hi₃₃
  · exact hi₃₂
  · exact hi₄₄
  · exact hi₄₃
  · exact hi₅₅
  · exact hi₅₄

/-- Rotate a labeled 10-cycle copy by one position. -/
def rotateCopy {V : Type*} (G : SimpleGraph V)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 10) G) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph 10) G := by
  have hrot : ∀ i j : Fin 10, (SimpleGraph.cycleGraph 10).Adj i j →
      (SimpleGraph.cycleGraph 10).Adj (i+1) (j+1) := by decide
  have hinj : Function.Injective (fun i : Fin 10 => i+1) := by decide
  refine ⟨⟨fun i => f (i+1), ?_⟩, f.injective.comp hinj⟩
  intro i j hij
  exact f.toHom.map_adj (hrot i j hij)

/-- The five-coordinate Wenger graph is C₁₀-free, over every field. -/
theorem incidenceGraph_decagon_free (K : Type*) [Field K] :
    (SimpleGraph.cycleGraph 10).Free (incidenceGraph K) := by
  rintro ⟨f⟩
  cases h0 : f 0 with
  | inl p => exact no_decagon_copy_starting_point f p h0
  | inr l =>
    have h01 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 0 1)
    obtain ⟨p,h1⟩ := point_of_line_adj l (f 1) (by simpa [h0] using h01)
    apply no_decagon_copy_starting_point (rotateCopy (incidenceGraph K) f) p
    simpa [rotateCopy] using h1


open Finset

open Classical in
/-- Every point has one neighbor for each line parameter. -/
theorem degree_point {F : Type*} [Field F] [Fintype F] (p : Vertex F) :
    (incidenceGraph F).degree (.inl p) = Fintype.card F := by
  classical
  rw [← (incidenceGraph F).card_neighborFinset_eq_degree]
  have hset : (incidenceGraph F).neighborFinset (.inl p) =
      Finset.univ.image (fun u : F =>
        (Sum.inr (u, fun i => p.1^(i.val+1)*u - p.2 i) : Vertices F)) := by
    ext vertex
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    cases vertex with
    | inl p' =>
      change False ↔ ∃ u : F,
        Sum.inr (u, fun i => p.1^(i.val+1)*u-p.2 i) = Sum.inl p'
      simp
    | inr l =>
      change Incidence p l ↔ ∃ u : F,
        Sum.inr (u, fun i => p.1^(i.val+1)*u-p.2 i) = Sum.inr l
      constructor
      · intro hi
        refine ⟨l.1, ?_⟩
        apply congrArg Sum.inr
        apply Prod.ext
        · rfl
        · funext i
          have hh := hi i
          linear_combination -hh
      · rintro ⟨u, hu⟩
        have he := Sum.inr.inj hu
        have hu₁ : u=l.1 := congrArg Prod.fst he
        have hu₂ : (fun i => p.1^(i.val+1)*u-p.2 i)=l.2 := congrArg Prod.snd he
        intro i
        have hh := congrFun hu₂ i
        rw [hu₁] at hh
        linear_combination -hh
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro u v he
    exact congrArg Prod.fst (Sum.inr.inj he)

open Classical in
/-- Every line has one neighbor for each point parameter. -/
theorem degree_line {F : Type*} [Field F] [Fintype F] (l : Vertex F) :
    (incidenceGraph F).degree (.inr l) = Fintype.card F := by
  classical
  rw [← (incidenceGraph F).card_neighborFinset_eq_degree]
  have hset : (incidenceGraph F).neighborFinset (.inr l) =
      Finset.univ.image (fun x : F =>
        (Sum.inl (x, fun i => x^(i.val+1)*l.1 - l.2 i) : Vertices F)) := by
    ext vertex
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    cases vertex with
    | inr l' =>
      change False ↔ ∃ x : F,
        Sum.inl (x, fun i => x^(i.val+1)*l.1-l.2 i) = Sum.inr l'
      simp
    | inl p =>
      change Incidence p l ↔ ∃ x : F,
        Sum.inl (x, fun i => x^(i.val+1)*l.1-l.2 i) = Sum.inl p
      constructor
      · intro hi
        refine ⟨p.1, ?_⟩
        apply congrArg Sum.inl
        apply Prod.ext
        · rfl
        · funext i
          have hh := hi i
          linear_combination -hh
      · rintro ⟨x, hx⟩
        have he := Sum.inl.inj hx
        have hx₁ : x=p.1 := congrArg Prod.fst he
        have hx₂ : (fun i => x^(i.val+1)*l.1-l.2 i)=p.2 := congrArg Prod.snd he
        intro i
        have hh := congrFun hx₂ i
        rw [hx₁] at hh
        linear_combination -hh
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro x y he
    exact congrArg Prod.fst (Sum.inl.inj he)

/-- There are two parts of size q⁵. -/
theorem card_vertices (F : Type*) [Fintype F] :
    Fintype.card (Vertices F) = 2 * (Fintype.card F)^5 := by
  simp only [Vertices, Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  ring

open Classical in
/-- There are exactly q⁶ edges. -/
theorem card_edges (F : Type*) [Field F] [Fintype F] :
    #((incidenceGraph F).edgeFinset) = (Fintype.card F)^6 := by
  classical
  have hdeg : ∀ v, (incidenceGraph F).degree v = Fintype.card F := by
    intro v
    cases v with
    | inl p => exact degree_point p
    | inr l => exact degree_line l
  have h : 2 * (Fintype.card F)^6 = 2 * #((incidenceGraph F).edgeFinset) := by
    calc
      2 * (Fintype.card F)^6 = Fintype.card (Vertices F) * Fintype.card F := by
        rw [card_vertices]; ring
      _ = ∑ v, (incidenceGraph F).degree v := by simp [hdeg]
      _ = 2 * #((incidenceGraph F).edgeFinset) :=
        (incidenceGraph F).sum_degrees_eq_twice_card_edges
  omega

theorem incidenceGraph_isBipartite (F : Type*) [Field F] :
    (incidenceGraph F).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1) ?_⟩
  intro u v huv heq
  cases u <;> cases v <;> simp_all [incidenceGraph, incidenceRel]

open Classical in
/-- Explicit `C₁₀`-free finite-field construction with exact vertex and edge counts. -/
theorem finite_field_construction (F : Type*) [Field F] [Fintype F] :
    (incidenceGraph F).IsBipartite ∧
    (SimpleGraph.cycleGraph 10).Free (incidenceGraph F) ∧
    Fintype.card (Vertices F) = 2 * (Fintype.card F)^5 ∧
    #((incidenceGraph F).edgeFinset) = (Fintype.card F)^6 :=
  ⟨incidenceGraph_isBipartite F, incidenceGraph_decagon_free F, card_vertices F, card_edges F⟩


#print axioms E571WengerPentagon.first_repeats
#print axioms E571WengerPentagon.five_moments_no_odd_cycle
#print axioms E571WengerPentagon.incidenceGraph_decagon_free
#print axioms E571WengerPentagon.finite_field_construction

end E571WengerPentagon
