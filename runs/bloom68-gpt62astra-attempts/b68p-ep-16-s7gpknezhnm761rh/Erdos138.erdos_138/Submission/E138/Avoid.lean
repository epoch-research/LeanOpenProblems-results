import Submission.E138.CoarseMask
import Submission.E138.Elliptic
import Submission.E138.ShortRows

/-! # An avoiding word at every fixed exponential rate

A single coloring reads a balanced coarse-cell table and flips its bit using a
shared fine-key table.  Without a short return one tests the actual trace; with
a short return one tests a compressed prediction of it.  In particular it is
not necessary to choose either table separately for different steps.
-/

namespace E138
open Filter ModPath
noncomputable section

private theorem anchored_price {m k : ℕ} (hk : 2 ≤ k) :
    k^2 * (16*k^4)^m ≤ (k+1)^(2+8*m) := by
  have h16 : 16 ≤ (k+1)^4 := calc
    16 = 2^4 := by decide
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ (k+1)^2 * ((k+1)^4 * (k+1)^4)^m := by gcongr <;> omega
    _ = _ := by rw [← pow_add, ← pow_mul, ← pow_add]

/-- The uncompressed tests, indexed by fitting positive-step blocks that have
no short coarse return. -/
private def longParams {m : ℕ} (q : Fin m → ℕ) (k M N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range N) ×ˢ (Finset.range N)).filter (fun p => 0 < p.2 ∧
    (∀ i : Fin k, p.1+i.val*p.2 < N) ∧ NoShort k.sqrt (coarseWord q k M p.1 p.2))

private theorem mem_longParams {m k M N x d : ℕ} {q : Fin m → ℕ} (hk : 2 ≤ k) :
    (x,d) ∈ longParams q k M N ↔ 0 < d ∧ (∀ i : Fin k, x+i.val*d < N) ∧
      NoShort k.sqrt (coarseWord q k M x d) := by
  classical
  simp only [longParams, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have h1 := h.2.1 ⟨1,by omega⟩
  dsimp only at h1
  rw [one_mul] at h1
  omega

private theorem card_longParams {m : ℕ} (q : Fin m → ℕ) (k M N : ℕ) :
    (longParams q k M N).card ≤ N^2 := by
  classical
  exact (Finset.card_filter_le ..).trans (show ((Finset.range N) ×ˢ (Finset.range N)).card ≤ N^2 by
    simp [sq])

/-- For any fixed `A`, eventually a two-color word on `[0,ceil(exp(A*k)))`
separates some two slots of **every** fitting positive-step `k`-AP. -/
theorem avoid (A : ℝ) (hA : 0 ≤ A) : ∀ᶠ k : ℕ in atTop, ∃ word : ℕ → Bool,
    ∀ x d : ℕ, 0 < d → (∀ i : Fin k, x+i.val*d < ⌈Real.exp (A*k)⌉₊) →
      ∃ i j : Fin k, word (x+i.val*d) ≠ word (x+j.val*d) := by
  classical
  -- Coarse and fine rate budgets are picked *before* the Taylor order,
  -- periods, or dimension are chosen.
  obtain ⟨b, hb, hcoarse⟩ := eventually_coarseMask_of_card.{0}
  obtain ⟨f, hf, hsparse⟩ := eventually_sparseMask A hA
  obtain ⟨θ, γ, m, r⟩ := exists_rates hA hb hf
  let P := ellipticPair m
  filter_upwards [hcoarse (2+8*m), hsparse, r.eventually_grid, r.eventually_setup,
    eventually_shortRows r P] with k coarse sparse grid ⟨q, H⟩ shortRows
  let M := sides (θ*γ) k
  let N := ⌈Real.exp (A*k)⌉₊
  have hM : 2 ≤ M := H.two_le_sides
  have hk := H.two_le_k
  have hglobal : ((coarseWords m k M).card : ℝ) ≤ Real.exp (b*k) :=
    (Nat.cast_le.mpr (card_coarseWords ..)).trans grid.le
  have hlocal (v : Fin m → ℤ) : (anchoredRepeatedWords k M v).card ≤ (k+1)^(2+8*m) :=
    (card_anchoredRepeatedWords hk hM v).trans (anchored_price hk)
  obtain ⟨D, hD⟩ := coarse (Fin m → ℤ) (coarseWords m k M) hglobal (fun v =>
    (Finset.card_le_card (fun w hw => by simpa only [Finset.mem_filter, mem_anchoredRepeatedWords] using hw)).trans (hlocal v))
  obtain ⟨Short, hSnum, hScap, hScovers⟩ := shortRows q H D
  let row (p : ℕ × ℕ) : Sparse.Row m k :=
    (D ∘ coarseWord q k M p.1 p.2, fun i => FineCap.fineKey P k q (p.1+(i.val:ℤ)*p.2))
  let Long := (longParams q k M N).image row
  have hLnum : Long.card ≤ N^2 := Finset.card_image_le.trans (card_longParams ..)
  have hLgood (u) (hu : u ∈ Long) : Balanced u.1 ∧ Sparse.CapTwo u.2 := by
    obtain ⟨⟨x,d⟩, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hd, hfit, hn⟩ := (mem_longParams hk).mp hp
    have hw : coarseWord q k M x d ∈ coarseWords m k M := by
      rw [coarseWord_eq_cellWord q (by omega : 0 < M)]
      apply cellWord_mem_coarseWords hk hM
    exact ⟨hD _ hw hn, FineCap.cap P H hd hfit⟩
  obtain ⟨E, hlong, hshort⟩ := sparse m Long Short hLnum hSnum hLgood hScap
  let word (y : ℕ) := D (coarseCell q M y) ^^ E (FineCap.fineKey P k q y)
  refine ⟨word, fun x d hd hfit => ?_⟩
  have split : Sparse.Nonconstant (fun i => (row (x,d)).1 i ^^ E ((row (x,d)).2 i)) := by
    by_cases hn : NoShort k.sqrt (coarseWord q k M x d)
    · exact hlong _ (Finset.mem_image.mpr ⟨(x,d), (mem_longParams hk).mpr ⟨hd, hfit, hn⟩, rfl⟩)
    · obtain ⟨p, hp, hnear⟩ := hScovers x d hd hfit hn
      exact hshort _ hp _ hnear
  obtain ⟨i,j,hij⟩ := split
  exact ⟨i, j, by simpa only [word, row, Function.comp_apply, coarseWord, Nat.cast_add, Nat.cast_mul] using hij⟩

end
end E138
