import FormalConjecturesUtil

/-! # Averages for discrete abelian groups

These apply to arbitrary bounded functions, with no measurability
condition. We take ultralimits of the ordinary Cesàro means along each
element separately, then combine the means and take a second limit.
-/

namespace Erdos508.Average
open Filter Topology Finset
noncomputable section

variable {α β : Type*}

def Bnd (f : α → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

variable {f g : α → ℝ}

lemma Bnd.const (c : ℝ) : Bnd (fun _ : α => c) := ⟨_,fun _ => le_rfl⟩

lemma Bnd.add (hf : Bnd f) (hg : Bnd g) : Bnd (fun x => f x + g x) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  exact ⟨s+t, fun x => le_trans (abs_add_le _ _) (add_le_add (hs x) (ht x))⟩

lemma Bnd.sub (hf : Bnd f) (hg : Bnd g) : Bnd (fun x => f x - g x) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  exact ⟨s+t, fun x => le_trans (abs_sub _ _) (add_le_add (hs x) (ht x))⟩

lemma Bnd.mul (hf : Bnd f) (hg : Bnd g) : Bnd (fun x => f x * g x) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨s*t, ?_⟩
  intro x
  rw [abs_mul]
  exact mul_le_mul (hs x) (ht x) (abs_nonneg _) (le_trans (abs_nonneg _) (hs x))

lemma Bnd.scale (c : ℝ) (hf : Bnd f) : Bnd (fun x => c * f x) := (Bnd.const c).mul hf

lemma Bnd.comp (hf : Bnd f) (k : β → α) : Bnd (fun x => f (k x)) := by
  obtain ⟨s,hs⟩ := hf
  exact ⟨s,fun x => hs _⟩

lemma Bnd.sum (s : Finset β) {F : β → α → ℝ} (hs : ∀ b ∈ s, Bnd (F b)) :
    Bnd (fun x => ∑ b ∈ s, F b x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Bnd.const (α := α) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hs a (by simp)).add (ih fun b hb => hs b (by simp [hb]))

/-- Only the restriction of `eval` to bounded inputs is used. -/
structure Mean (α : Type*) where
  eval : (α → ℝ) → ℝ
  add : ∀ {f g : α → ℝ}, Bnd f → Bnd g → eval (fun x => f x + g x) = eval f + eval g
  scale : ∀ (c : ℝ) {f : α → ℝ}, Bnd f → eval (fun x => c * f x) = c * eval f
  const : ∀ c, eval (fun _ => c) = c
  bound : ∀ {f : α → ℝ} {C}, (∀ x, |f x| ≤ C) → |eval f| ≤ C

namespace Mean
variable (M : Mean α)

instance : CoeFun (Mean α) (fun _ => (α → ℝ) → ℝ) := ⟨eval⟩

lemma cong (h : ∀ x, f x = g x) : M f = M g := congrArg M.eval (funext h)

lemma sub (hf : Bnd f) (hg : Bnd g) : M (fun x => f x - g x) = M f - M g := by
  simpa [sub_eq_add_neg] using
    (M.add hf (Bnd.scale (-1) hg)).trans (congrArg (M f + ·) (M.scale _ hg))

lemma nonneg (hf : Bnd f) (h : ∀ x, 0 ≤ f x) : 0 ≤ M f := by
  obtain ⟨c,hc⟩ := hf
  have t : |M (fun x => c - f x)| ≤ c := by
    apply M.bound
    intro x
    rw [abs_le]
    have := abs_le.mp (hc x)
    constructor <;> linarith [h x]
  rw [M.sub (Bnd.const c) ⟨c,hc⟩, M.const,abs_le] at t
  linarith

lemma mono (hf : Bnd f) (hg : Bnd g) (h : ∀ x, f x ≤ g x) : M f ≤ M g := by
  have := M.nonneg (hg.sub hf) (fun x => sub_nonneg.mpr (h x))
  rwa [M.sub hg hf,sub_nonneg] at this

lemma sum (s : Finset β) {F : β → α → ℝ} (hs : ∀ b ∈ s, Bnd (F b)) :
    M (fun x => ∑ b ∈ s, F b x) = ∑ b ∈ s, M (F b) := by
  classical
  induction s using Finset.induction with
  | empty => simp [M.const]
  | @insert a s ha ih =>
    have h : ∀ b ∈ s, Bnd (F b) := fun b hb => hs b (by simp [hb])
    simp only [sum_insert ha]
    rw [M.add (hs a (by simp)) (Bnd.sum s h), ih h]

/-- A pointwise limit along an ultrafilter. -/
lemma converges (u : Ultrafilter β) (A : β → Mean α) (h : Bnd f) :
    Tendsto (fun b => A b f) (u : Filter β) (𝓝 ((u : Filter β).limUnder fun b => A b f)) := by
  obtain ⟨c,hc⟩ := h
  let B (b : β) := A b f
  have e : ↑(u.map B) ≤ 𝓟 (Set.Icc (-c) c) := by
    rw [Ultrafilter.coe_map]
    exact tendsto_principal.mpr (Eventually.of_forall fun b => abs_le.mp ((A b).bound hc))
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ e
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩

def limit (u : Ultrafilter β) (A : β → Mean α) : Mean α where
  eval f := (u : Filter β).limUnder fun b => A b f
  add := by
    intro f g hf hg
    apply tendsto_nhds_unique (converges u A (hf.add hg))
    exact ((converges u A hf).add (converges u A hg)).congr' (Eventually.of_forall
      (fun b => ((A b).add hf hg).symm))
  scale := by
    intro c f hf
    apply tendsto_nhds_unique (converges u A (Bnd.scale c hf))
    exact (tendsto_const_nhds.mul (converges u A hf)).congr'
      (Eventually.of_forall fun b => ((A b).scale c hf).symm)
  const c := (tendsto_const_nhds.congr'
    (f₂ := fun b => A b (fun _ => c)) (Eventually.of_forall (fun b => ((A b).const c).symm))).limUnder_eq
  bound h := le_of_tendsto (converges u A ⟨_,h⟩).abs (Eventually.of_forall (fun b => (A b).bound h))

lemma to_limit (u : Ultrafilter β) (A : β → Mean α) (h : Bnd f) :
    Tendsto (fun b => A b f) (u : Filter β) (𝓝 (limit u A f)) := converges u A h

lemma limit_eq {u : Ultrafilter β} {A : β → Mean α} (hf : Bnd f) (hg : Bnd g)
    (h : ∀ᶠ b in (u : Filter β), A b f = A b g) : limit u A f = limit u A g :=
  tendsto_nhds_unique ((to_limit u A hf).congr' h) (to_limit u A hg)

def point (a : α) : Mean α where
  eval f := f a
  add _ _ := rfl
  scale _ {_} _ := rfl
  const _ := rfl
  bound h := h a

def along (φ : α → β) : Mean β where
  eval f := M (fun x => f (φ x))
  add hf hg := M.add (hf.comp φ) (hg.comp φ)
  scale c {_} hf := M.scale c (hf.comp φ)
  const c := M.const c
  bound h := M.bound (fun x => h (φ x))

end Mean
end
end Erdos508.Average
