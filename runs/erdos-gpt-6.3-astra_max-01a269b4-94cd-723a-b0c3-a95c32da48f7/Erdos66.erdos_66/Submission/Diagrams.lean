import Submission.Dictionary
import Submission.Carry
import Submission.Palettes

/-! # Counting diagrams and simultaneous codes for near blocks -/
namespace Erdos66.Book
open Real Finset Filter

open scoped Classical in
/-- Each common column needs only the pairs of tags occurring on its routes.
The same finite set of carries works for every column and target. -/
theorem diagram_count (q : Params) : ∀ᶠ b : ℕ in atTop, ∀ {B : Book} {a : ℕ},
    B.Adjacent q a b → ∀ (τ u : Table) (f : Bool),
    (((targets b).image (B.diagram τ u f a b)).card : ℝ) ≤ exp (5*q.slack*(q.L+1 : ℝ)*b) := by
  obtain ⟨K, hK⟩ := delta_values q
  filter_upwards [palettes q, dictionary_count q K] with b hp hc
  intro B a h τ u f
  obtain ⟨V, hV, hv⟩ := hK h
  have p := hp h τ u
  refine hc (I := B.common a b) (J := B.load (B.band a b)) (U := B.palette a b)
    (V := V) ⟨h.win.len h.win.common_sub, p.load_le, hV, ?_, ?_⟩ (targets b)
  · intro i hi
    simpa only [Nat.cast_add, Nat.cast_one] using p.cap i hi
  intro n
  refine ⟨fun i ↦ (B.routes τ f a b n).image (B.bothTags τ u a b n i), p.tags f n, ?_⟩
  intro r hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
  refine ⟨(indexOf_lt hx).trans_le (p.routes_le f n), ?_, ?_⟩
  · intro i hi
    simp only [record, if_pos hi]
    exact ⟨mem_image_of_mem _ hx, hv i hi n x⟩
  · intro i hi
    simp only [record, if_neg hi]

open scoped Classical in
/-- A target has just one header, shared by the diagrams of all near blocks.
Any function determined by this code has at most as many values as there are codes. -/
theorem code_count {q : Params} {b : ℕ} {I : Finset ℕ} {X : Type} [DecidableEq X]
    (hI : Near q b I) (H : ℤ → Header) (D : ℕ → ℤ → Diagram) (g : ℤ → X)
    (hh : (((targets b).image H).card : ℝ) ≤ exp (10*q.β*b))
    (hd : ∀ a ∈ I, (((targets b).image (D a)).card : ℝ) ≤ exp (5*q.slack*(q.L+1 : ℝ)*b))
    (hf : ∀ n n', H n = H n' → (∀ a ∈ I, D a n = D a n') → g n = g n') :
    (((targets b).image g).card : ℝ) ≤ exp (50*q.β*b) := by
  let code (n : ℤ) : Header × (∀ a ∈ I, Diagram) := (H n, fun a _ ↦ D a n)
  have hfact : Function.FactorsThrough g code := by
    intro n n' he
    exact hf n n' (congrArg Prod.fst he) fun a ha ↦ congrArg (fun p ↦ p.2 a ha) he
  have hc : ((targets b).image g).card ≤
      ((targets b).image H ×ˢ I.pi fun a ↦ (targets b).image (D a)).card := by
    refine card_le_card_of_surjOn (Function.extend code g (fun _ ↦ g 0)) ?_
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact ⟨code n, mem_product.mpr
      ⟨mem_image_of_mem _ hn, mem_pi.mpr fun _ _ ↦ mem_image_of_mem _ hn⟩,
      hfact.extend_apply _ n⟩
  have hp : (∏ a ∈ I, (((targets b).image (D a)).card : ℝ)) ≤
      exp (I.card * (5*q.slack*(q.L+1 : ℝ)*b)) := by
    rw [exp_nat_mul, ← prod_const]
    exact prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) hd
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [card_product, card_pi, Nat.cast_mul, Nat.cast_prod]
  refine (mul_le_mul hh hp (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (I.card : ℝ) ≤ q.R + 1 := by
    have hsub : I ⊆ Icc (b - q.R) b := fun a ha ↦ mem_Icc.mpr
      ⟨tsub_le_iff_tsub_le.mp (hI.2 a ha), (mem_neighborhood.mp (hI.1 ha)).1⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast show I.card ≤ q.R + 1 by omega
  have hs : 0 ≤ 5*q.slack*(q.L+1 : ℝ) := by have := q.hs; positivity
  have hslack : q.slack * (10000 * (q.L+1:ℝ) * (q.R+1:ℝ)) = q.β :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hcard hs, hslack, q.hb]

end Erdos66.Book
