import Submission.Basic

/-! # Deterministically discarding reciprocal proposals

Give each sender `t` demand slots. An unordered edge can be proposed only by
its two endpoints, so `2*t` distinct proposals at every sender imply Hall's
condition from demand slots to unordered edges. No selection made by one
sender can then be made in reverse by another.
-/
namespace EG.Candidate
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- Enumerate a sender's proposals as *undirected* edges. -/
private def offered (d : V → Finset V) (x : V) : Finset (Sym2 V) :=
  (d x).image fun y => s(x,y)

/-- The union over a test `X` counts each offered edge at most twice. -/
private theorem offered_hall (X : Finset V) (d : V → Finset V) {t : ℕ}
    (hd : ∀ x ∈ X, 2*t ≤ (d x).card) :
    X.card * t ≤ (X.biUnion (offered d)).card := by
  classical
  let U := X.biUnion (offered d)
  let R (x : V) (e : Sym2 V) := e ∈ offered d x
  have hlow (x : V) (hx : x ∈ X) : 2*t ≤ (U.bipartiteAbove R x).card := by
    calc 2*t ≤ (d x).card := hd x hx
         _ = (offered d x).card := (card_image_of_injective _ fun _ _ => Sym2.congr_right.mp).symm
         _ ≤ _ := card_le_card fun e he => mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,he⟩,he⟩
  have hhigh (e : Sym2 V) (_ : e ∈ U) : (X.bipartiteBelow R e).card ≤ 2 := by
    calc _ ≤ e.toFinset.card := card_le_card (by
           intro x hx
           obtain ⟨y, _, rfl⟩ := mem_image.mp (show e ∈ offered d x from (mem_filter.mp hx).2)
           exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..))
         _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
  have h : X.card * t * 2 ≤ U.card * 2 := calc
    _ = X.card * (2*t) := by ring
    _ ≤ _ := card_mul_le_card_mul R hlow hhigh
  change X.card * t ≤ U.card; omega

/-- Hall for `t` copies of each member of a finset of senders. -/
private theorem fill_demand {W : Type*} [DecidableEq W] (C : Finset V) (A : V → Finset W)
    (t : ℕ) (hall : ∀ X ⊆ C, X.card * t ≤ (X.biUnion A).card) :
    ∃ f : C × Fin t → W, Function.Injective f ∧ ∀ z, f z ∈ A z.1.1 := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun z : C × Fin t => A z.1.1)).mp
  intro T
  let X := T.image fun z => z.1.1
  have hXC : X ⊆ C := by
    intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact z.1.2
  have hsub : X.biUnion A ⊆ T.biUnion fun z => A z.1.1 := by
    intro u hu; obtain ⟨x,hx,hux⟩ := mem_biUnion.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx; exact mem_biUnion.mpr ⟨z,hz,hux⟩
  calc T.card ≤ (X ×ˢ (univ : Finset (Fin t))).card :=
         card_le_card_of_injOn (fun z : C × Fin t => (z.1.1,z.2))
           (fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩)
           (fun _ _ _ _ he => Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : V × Fin t => z.2) he))
       _ = X.card * t := by simp
       _ ≤ _ := (hall X hXC).trans (card_le_card hsub)

/-- Select exactly `t` entries per sender, retaining only proposals, and never
select any undirected edge twice. `hne` rules out the self-reciprocal loop. -/
theorem orient_lists (C : Finset V) (d : V → Finset V) (t : ℕ)
    (hd : ∀ x ∈ C, 2*t ≤ (d x).card) (hC : ∀ x ∈ C, d x ⊆ C)
    (hne : ∀ x ∈ C, ∀ y ∈ d x, x ≠ y) :
    ∃ p : V → Finset V, (∀ x ∈ C, p x ⊆ d x ∧ (p x).card = t) ∧
      ∀ x ∈ C, ∀ y ∈ p x, x ∉ p y := by
  classical
  obtain ⟨f, hf, hm⟩ := fill_demand C (offered d) t fun X hX =>
    offered_hall X d fun x hx => hd x (hX hx)
  have hh (z : C × Fin t) : ∃ y ∈ d z.1.1, s(z.1.1,y) = f z := mem_image.mp (hm z)
  choose g hg he using hh
  have inj (x : C) : Function.Injective (fun i : Fin t => g (x,i)) := by
    intro i j hij
    change g (x,i) = g (x,j) at hij
    have h : f (x,i) = f (x,j) := by rw [← he (x,i), ← he (x,j), hij]
    exact congrArg Prod.snd (hf h)
  let p (x : V) := if hx : x ∈ C then (univ : Finset (Fin t)).image (fun i => g (⟨x,hx⟩,i)) else ∅
  have mem {x y : V} (hx : x ∈ C) : y ∈ p x ↔ ∃ i : Fin t, g (⟨x,hx⟩,i) = y := by simp [p,hx]
  have hsub (x : V) (hx : x ∈ C) : p x ⊆ d x := by
    intro y hy; obtain ⟨i,rfl⟩ := (mem hx).mp hy; exact hg (⟨x,hx⟩,i)
  refine ⟨p, fun x hx => ⟨hsub x hx, ?_⟩, ?_⟩
  · simp only [p, dif_pos hx, card_image_of_injective _ (inj ⟨x,hx⟩), card_univ, Fintype.card_fin]
  · intro x hx y hy hr
    have hyC := hC x hx (hsub x hx hy)
    obtain ⟨i,hi⟩ := (mem hx).mp hy
    obtain ⟨j,hj⟩ := (mem hyC).mp hr
    have hsame : f (⟨x,hx⟩,i) = f (⟨y,hyC⟩,j) := by
      rw [← he (⟨x,hx⟩,i), ← he (⟨y,hyC⟩,j), hi, hj]; exact Sym2.eq_swap
    exact hne x hx y (hsub x hx hy) (congrArg (fun z : C × Fin t => z.1.1) (hf hsame))

end
end EG.Candidate
