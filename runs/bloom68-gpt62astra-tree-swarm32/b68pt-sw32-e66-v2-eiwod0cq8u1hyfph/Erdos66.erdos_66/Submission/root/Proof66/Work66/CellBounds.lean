import Submission.Proof66.Work66.FarShell

/-! The cell-state packing and fixed-late estimates in the concrete finite
candidate-pair API. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout

namespace Cells
/-- Fst is an injective coordinate on an integer antidiagonal, also after
restricting it to any predicate. -/
theorem fst_inj {T : Finset (ℕ×ℕ)} {n : ℕ} (h : ∀q∈T,q.1+q.2=n) :
    Set.InjOn Prod.fst (T:Set (ℕ×ℕ)) := by
  intro q hq q' hq' eq
  have s1 := h q hq
  have s2 := h q' hq'
  exact Prod.ext eq (by omega)

/-- The later state and early/later cell indexes are fixed; left requirements
are independent of coordinates not seen in that state. -/
def bothSlice (L : Layout) (i j : ℕ) (T : Finset (ℕ×ℕ)) (h g : ℕ) (w : L.State i) (v : L.State j) : Finset (ℕ×ℕ) :=
  T.filter fun q => L.cell i q.1=h ∧ L.cell j q.2=g ∧ L.want i q.1=w ∧ L.want j q.2=v

/-- Select just the later cell and pin; this set indexes the early
conditional first moments, and is deterministic once the later state is known. -/
def rightSlice (L : Layout) (j : ℕ) (T : Finset (ℕ×ℕ)) (g : ℕ) (v : L.State j) : Finset (ℕ×ℕ) :=
  T.filter fun q => L.cell j q.2=g ∧ L.want j q.2=v

abbrev upperRootBound (L : Layout) (i j : ℕ) :=
  ∀s∈L.active i ∩ L.active j,∀u<L.J i,∀v<L.J j,∀x y,((L.slot s).roots u v x y).card≤2

private theorem kernels_fit (L : Layout) {T : Finset (ℕ×ℕ)} {i j n : ℕ} (hT : T ⊆ L.truePairs i j n)
    (h g : ℕ) (w : L.State i) (v : L.State j) :
    ∀a∈(bothSlice L i j T h g w v).image Prod.fst, PairCell.Fit L i j n h w v a := by
  rintro a ha
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ha
  obtain ⟨hp,hc,_,h1,h2⟩ := mem_filter.mp hab
  rcases (L.mem_truePairs).mp (hT hp) with ⟨hs,_,_,he1,he2⟩
  have rb : n-a=b := by omega
  exact ⟨by omega,hc,h1,by simpa [rb] using h2,he1,by simpa [rb] using he2⟩

private theorem kernel_as_sites (L : Layout) {T : Finset (ℕ×ℕ)} {i j n : ℕ} (hT : T ⊆ L.truePairs i j n)
    (h g : ℕ) (w : L.State i) (v : L.State j) :
    L.pairKernel i j T h g w v = ((bothSlice L i j T h g w v).image Prod.fst).card := by
  classical
  symm
  apply card_image_of_injOn
  apply fst_inj (n:=n)
  intro q hq
  exact ((L.mem_truePairs).mp (hT (mem_filter.mp hq).1)).1

theorem kernel_le_pow (L : Layout) {T : Finset (ℕ×ℕ)} {i j n : ℕ} (hij : i ≤ j)
    (hi : L.J i ∣ L.D i) (hj : L.J j ∣ L.D j) (hT : T ⊆ L.truePairs i j n)
    (cap : upperRootBound L i j) (h g : ℕ) (w : L.State i) (v : L.State j) :
    L.pairKernel i j T h g w v ≤ 2 ^ (L.active i ∩ L.active j).card := by
  rw [kernel_as_sites L hT]
  exact PairCell.card_le_pow hij hi hj _ (kernels_fit L hT h g w v) cap

theorem kernel_le_one (L : Layout) {T : Finset (ℕ×ℕ)} {i j n : ℕ} (hij : i ≤ j)
    (hi : L.J i ∣ L.D i) (hj : L.J j ∣ L.D j) (hT : T ⊆ L.truePairs i j n)
    (hgood : ∀q∈T, L.regularPair i j q.1 q.2) (h g : ℕ) (w : L.State i) (v : L.State j) :
    L.pairKernel i j T h g w v ≤ 1 := by
  rw [kernel_as_sites L hT]
  apply PairCell.card_le_one hij hi hj _ (kernels_fit L hT h g w v)
  intro a ha
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ha
  have hq := (mem_filter.mp hab).1
  have e := ((L.mem_truePairs).mp (hT hq)).1
  change a+b=n at e
  change L.regularPair i j a (n-a)
  rw [show n-a=b by omega]
  exact hgood (a,b) hq

/-- All early sites with a compatible fixed later state. -/
def earlySites (L : Layout) {j : ℕ} (T : Finset (ℕ×ℕ)) (g : ℕ) (v : L.State j) :=
  (rightSlice L j T g v).image Prod.fst

theorem mem_earlySites {L : Layout} {j i n g a : ℕ} {T : Finset (ℕ×ℕ)} {v : L.State j}
    (hT : T ⊆ L.truePairs i j n) :
    a ∈ earlySites L T g v ↔ (a,n-a)∈T ∧ L.cell j (n-a)=g ∧ L.want j (n-a)=v := by
  constructor
  · intro ha
    obtain ⟨⟨x,b⟩,hab,rfl⟩ := mem_image.mp ha
    obtain ⟨hp,hc,hv⟩ := mem_filter.mp hab
    have hsum := ((L.mem_truePairs).mp (hT hp)).1
    change (x,n-x) ∈ T ∧ _
    rw [show n-x=b by omega]
    exact ⟨hp,hc,hv⟩
  · rintro ⟨h1,h2,h3⟩; exact mem_image.mpr ⟨(a,n-a),mem_filter.mpr ⟨h1,h2,h3⟩,rfl⟩

/-- Aggregation to an early-site sum compatible with a fixed upper cell.
This is the conditional mean before the later-cell average. -/
theorem sum_rightSlice {L : Layout} {i j n g : ℕ} {T : Finset (ℕ×ℕ)} {v : L.State j}
    (hT : T ⊆ L.truePairs i j n) (f : ℕ→ℝ) :
    (∑ q∈rightSlice L j T g v, f q.1) = ∑a∈earlySites L T g v,f a := by
  classical
  symm
  apply sum_image
  intro x hx y hy eq
  apply (fst_inj (n:=n) (T:=T) (fun p hp => ((L.mem_truePairs).mp (hT hp)).1)) (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq

/-- Uniform dyadic conditional candidate estimate. -/
theorem earlySites_shell_le (L : Layout) {i j n g X : ℕ} {T : Finset (ℕ×ℕ)} (v : L.State j)
    (hT : T ⊆ L.truePairs i j n) (ij : i ≤ j) (hh : L.bot i ≤ L.bot j)
    (hi : L.J i ∣ L.D j) (hj : L.J j ∣ L.D j) (hcap : upperRootBound L i j) (hself : upperRootBound L j j)
    (E : Finset ℕ) (hE : E ⊆ earlySites L T g v) (hX : ∀a∈E,X≤a∧a≤2*X) :
    (E.card:ℝ) ≤ 2 * 8^(Far.Common L i j).card * 2^(L.active j).card * Real.sqrt (1+(X:ℝ)/L.M i) := by
  have fit (a) (h : a∈E) : Far.Fits L i j n v a ∧ L.cell j (n-a)=g := by
    obtain ⟨hp,hc,hv⟩ := (mem_earlySites hT).mp (hE h)
    obtain ⟨hs,_,_,h1,h2⟩ := (L.mem_truePairs).mp (hT hp)
    exact ⟨⟨by omega,h1,h2,hv⟩,hc⟩
  apply Far.card_shell v ij hh hi hj _ _ E (fun a h => (fit a h).1) (fun a h => (fit a h).2) hX
  · intro s hs
    have ht : L.bot j ≤ s ∧ s < max (L.bot j) i := mem_Ico.mp hs
    have := L.bot_le j
    apply hcap s (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_Ico.mpr ⟨ht.1,by omega⟩⟩)
  · intro s hs; apply hself s (mem_inter.mpr ⟨hs,hs⟩)

end Cells
end E66.Layout
