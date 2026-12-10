import Submission.E773.TimeMultiplicity14
import Submission.E773.SyncPigeon14

/-! # Simultaneous selection of three synchronized pieces

At each stage we first take a transversal of the time fibers of the live labels for
that slot. Energy and Balog--Szemerédi--Gowers need only be applied to its image,
on which the time coordinate is injective. Taking the preimage of the BSG piece
retains exactly that many labels; all previous pieces are kept, not replaced by
arbitrary subsets on which their doubling estimate might be lost.
-/
namespace E773.Selection14

noncomputable section
open Finset
set_option linter.style.openClassical false
open scoped Classical Pointwise
set_option exponentiation.threshold 1024
set_option maxRecDepth 4000

abbrev Label := Ang × ℤ

def placed (c : Ang → ℤ) (v : Label → T) (y : Label) : Plane := (c y.1 * y.2, v y)

/-- Division-free form of the inherited Wigner energy bound for a rounded slot. -/
def Hereditary (N K : ℕ) (R : Finset Label) (v : Label → Plane) : Prop :=
  ∀ S ⊆ R.image v, S.card ^ 4 ≤ K^5 * N * S.addEnergy S

/-- Exact statement supplied by `E773.bsg_of_energy` (the E773.BSG component). -/
def EnergyBSG : Prop := ∀ (S : Finset Plane) (J : ℕ), 0 < J → S.card^3 ≤ J * S.addEnergy S →
  ∃ X ⊆ S, S.card ≤ 8*J*X.card ∧ (X-X).card ≤ 2^26 * J^10 * X.card

structure Slot (l K P : ℕ) (R : Finset Label) (c : Ang → ℤ) (t : Label → T) where
  freq : Label → T
  time_mem : ∀ y ∈ R, c y.1 * y.2 ∈ box (bigN l)
  close : ∀ y ∈ R, ‖freq y - c y.1 • t y‖ ≤ 1 / (P:ℝ)
  energy : Hereditary (bigN l) K R (placed c freq)

/-- One slot with live-set density `N ≤ K^b #live`. The output exponent for its remaining
labels is `2*b+12`; invoking at b=1,14,40 gives respectively 14,40,92. -/
theorem select_one {N K b : ℕ} {R live : Finset Label} {v : Label → Plane}
    (bsg : EnergyBSG) (hN : 0 < N) (hK : 2 ≤ K) (hb : b ≤ 40)
    (hlive : live ⊆ R) (hdens : N ≤ K^b * live.card)
    (hmem : ∀ y ∈ R, (v y).1 ∈ box N)
    (hmult : ∀ h : ℤ, (R.filter fun y => (v y).1 = h).card ≤ K^2)
    (hener : Hereditary N K R v) :
    ∃ X : Piece N (K^500), X.pts ⊆ R.image v ∧ ∃ next ⊆ live,
      N ≤ K^(2*b+12) * next.card ∧ next.image v = X.pts := by
  classical
  let f := fun y => (v y).1
  have hbound := card_le_mul_card_image (f:=f) live (K^2) (fun h _ =>
    (card_le_card (filter_subset_filter _ hlive)).trans (hmult h))
  obtain ⟨s,hs,hinj,him⟩ := exists_subset_injOn_image_eq_of_surjOn (live : Set Label) (live.image f)
    (by rw [coe_image]; exact (live : Set Label).surjOn_image _)
  have hsl := coe_subset.mp hs
  rw [← him,card_image_of_injOn hinj] at hbound
  have hv : Set.InjOn v (s:Set Label) := fun _ hx _ hy hxy => hinj hx hy (congrArg Prod.fst hxy)
  let A := s.image v
  have hA : A.card = s.card := card_image_of_injOn hv
  have hAR : A ⊆ R.image v := image_subset_image (hsl.trans hlive)
  have htime : Set.InjOn Prod.fst (A:Set Plane) := by
    intro x hx y hy h
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    exact congrArg v (hinj hx' hy' h)
  have hNA : N ≤ K^(b+2) * A.card := calc
    N ≤ K^b * (K^2*s.card) := hdens.trans (Nat.mul_le_mul_left _ hbound)
    _ = _ := by rw [pow_add,hA]; ring
  have hpos : 0<A.card := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at hNA
    omega
  have henergy : A.card^3 ≤ K^(b+7) * A.addEnergy A := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      A.card^3 * A.card = A.card^4 := by ring
      _ ≤ K^5 * N * A.addEnergy A := hener A hAR
      _ ≤ K^5 * (K^(b+2) * A.card) * A.addEnergy A := by gcongr
      _ = _ := by rw [pow_add,pow_add]; ring
  obtain ⟨X,hXA,hXlarge,hdbl⟩ := bsg A (K^(b+7)) (pow_pos (by omega) _) henergy
  let next := s.filter (fun y => v y ∈ X)
  have hns : next ⊆ s := filter_subset ..
  have hnX : next.image v = X := by
    ext z
    constructor
    · rintro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hy).2
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hXA hz)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hz⟩,rfl⟩
  have hXn : X.card = next.card := hnX ▸ card_image_of_injOn (hv.mono (coe_subset.mpr hns))
  have h8 : 8 ≤ K^3 := (show 8=2^3 by decide) ▸ Nat.pow_le_pow_left hK 3
  have hnd : N ≤ K^(2*b+12) * X.card := calc
    N ≤ K^(b+2) * (8*K^(b+7)*X.card) := hNA.trans (Nat.mul_le_mul_left _ hXlarge)
    _ ≤ K^(b+2) * (K^3*K^(b+7)*X.card) := by gcongr
    _ = _ := by ring
  have htd : timeCard X = X.card := card_image_of_injOn (htime.mono (coe_subset.mpr hXA))
  have htime_mem : ∀ z ∈ X, z.1 ∈ box N := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hXA hz)
    exact hmem y (hlive (hsl hy))
  have hcbox : X.card ≤ (box N).card := card_le_card_of_injOn Prod.fst htime_mem
    (htime.mono (coe_subset.mpr hXA))
  rw [box,Int.card_Icc] at hcbox
  have hsz : X.card ≤ K^500 * N := calc
    _ ≤ 3*N := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by decide : 3 ≤ 8) (h8.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  have hKd : 2^26 * (K^(b+7))^10 ≤ K^500 := calc
    _ ≤ K^26 * (K^(b+7))^10 := by gcongr
    _ = K^(26+(b+7)*10) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hBt : K^(2*b+12) ≤ K^500 := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨⟨X,htime_mem,hsz,hdbl.trans (Nat.mul_le_mul_right _ hKd),
    hnd.trans (by rw [htd]; gcongr)⟩,hXA.trans hAR,next,hns.trans hsl,?_,hnX⟩
  simpa only [hXn] using hnd

/-- Produce all three actual pieces and a common retained set of ≥N/K⁹² labels.
No pre-existing time injection, uniform upper bound on frequency fibers, or fourth
point in the synchronization is needed. -/
theorem three_slots {l K P : ℕ} (B : PrimeBand l) (R : Finset Label) (t : Label → T)
    (bsg : EnergyBSG) (hl : 2 ≤ l) (hK : 2 ≤ K) (hR : R ⊆ B.angles ×ˢ kBox l)
    (hnk : ∀ y ∈ R, y.2 ≠ 0) (hd : bigN l ≤ K * R.card)
    (hdiv : ∀ n : ℕ, n ≤ 100*(bigN l)^10 → n.divisors.card ≤ K)
    (d : Slot l K P R D t) (u : Slot l K P R U t) (v : Slot l K P R V t) :
    ∃ X Y Z : Piece (bigN l) (K^500),
      X.pts ⊆ R.image (placed D d.freq) ∧ Y.pts ⊆ R.image (placed U u.freq) ∧
      Z.pts ⊆ R.image (placed V v.freq) ∧ ∃ Q ⊆ R, bigN l ≤ K^92 * Q.card ∧
        ∀ y ∈ Q, placed D d.freq y ∈ X.pts ∧ placed U u.freq y ∈ Y.pts ∧
          placed V v.freq y ∈ Z.pts := by
  classical
  have hN : 0 < bigN l := pow_pos (by omega : 0<l) _
  obtain ⟨X,hX,r₁,hr₁,hsize₁,him₁⟩ := select_one (b:=1) bsg hN hK (by decide) (show R ⊆ R from Subset.rfl)
    (by simpa only [pow_one] using hd) d.time_mem (TimeMultiplicity14.card_le_budget_sq B R hR hnk hdiv (Or.inl rfl)) d.energy
  obtain ⟨Y,hY,r₂,hr₂,hsize₂,him₂⟩ := select_one (b:=14) bsg hN hK (by decide) hr₁
    hsize₁ u.time_mem (TimeMultiplicity14.card_le_budget_sq B R hR hnk hdiv (Or.inr (Or.inl rfl))) u.energy
  obtain ⟨Z,hZ,r₃,hr₃,hsize₃,him₃⟩ := select_one (b:=40) bsg hN hK (by decide) (hr₂.trans hr₁)
    hsize₂ v.time_mem (TimeMultiplicity14.card_le_budget_sq B R hR hnk hdiv (Or.inr (Or.inr rfl))) v.energy
  refine ⟨X,Y,Z,hX,hY,hZ,r₃,(hr₃.trans hr₂).trans hr₁,hsize₃,fun y hy => ?_⟩
  rw [← him₁, ← him₂, ← him₃]
  exact ⟨mem_image_of_mem _ (hr₂ (hr₃ hy)),mem_image_of_mem _ (hr₃ hy),mem_image_of_mem _ hy⟩

/-- Complete assembly up to the explicit hereditary-energy input. The selected pieces
are subsets of their respective original rounded rich spectra, not merely difference
sets or arbitrary small-doubling sets. -/
theorem pieces_and_sync {l K P : ℕ} (B : PrimeBand l) (R : Finset Label) (t : Label → T)
    (bsg : EnergyBSG) (hl : 2 ≤ l) (hK : 2 ≤ K) (hR : R ⊆ B.angles ×ˢ kBox l)
    (hnk : ∀ y ∈ R, y.2 ≠ 0) (hd : bigN l ≤ K * R.card)
    (hdiv : ∀ n : ℕ, n ≤ 100*(bigN l)^10 → n.divisors.card ≤ K)
    (hg : ∀ y ∈ R, 0<y.1.2 ∧ y.1.2<y.1.1 ∧ y.1.1≤(short l:ℤ) ∧
        (height l:ℤ)≤(K:ℤ)*U y.1 ∧ (height l:ℤ)≤(K:ℤ)*V y.1 ∧ IsCoprime (U y.1) (V y.1))
    (d : Slot l K P R D t) (u : Slot l K P R U t) (v : Slot l K P R V t) :
    ∃ X Y Z : Piece (bigN l) (K^500), syncData l (K^500) P X.pts Y.pts Z.pts ∧
      X.pts ⊆ R.image (placed D d.freq) ∧ Y.pts ⊆ R.image (placed U u.freq) ∧
      Z.pts ⊆ R.image (placed V v.freq) := by
  classical
  obtain ⟨X,Y,Z,hX,hY,hZ,Q,hQR,hsize,hall⟩ := three_slots B R t bsg hl hK hR hnk hd hdiv d u v
  have hlarge : K ≤ K^92 := Nat.le_self_pow (by decide) _
  have hlargeZ : (K:ℤ) ≤ (K^92:ℕ) := by exact_mod_cast hlarge
  have hgc : ∀ y ∈ Q, 0<y.1.2 ∧ y.1.2<y.1.1 ∧ y.1.1≤(short l:ℤ) ∧
      (height l:ℤ)≤((K^92:ℕ):ℤ)*U y.1 ∧ (height l:ℤ)≤((K^92:ℕ):ℤ)*V y.1 ∧ IsCoprime (U y.1) (V y.1) := by
    intro y hy
    have hq := hQR hy
    obtain ⟨he,hl',hs,hu,hv,hc⟩ := hg y hq
    have ha := (mem_product.mp (hR hq)).1
    exact ⟨he,hl',hs,hu.trans (by gcongr; exact (TimeMultiplicity14.slot_pos B ha (.inr (.inl rfl))).le),
      hv.trans (by gcongr; exact (TimeMultiplicity14.slot_pos B ha (.inr (.inr rfl))).le),hc⟩
  have hh : ∀ y ∈ Q, hit P y.1 y.2 X.pts Y.pts Z.pts := by
    intro y hy
    have hq := hQR hy
    rcases hall y hy with ⟨hd',hu',hv'⟩
    exact ⟨t y,⟨_,hd',d.close y hq⟩,⟨_,hu',u.close y hq⟩,⟨_,hv',v.close y hq⟩⟩
  have hj : 130*(K^92) ≤ K^500 := calc
    _ ≤ (K^8)*(K^92) := Nat.mul_le_mul_right _ ((show 130≤2^8 by decide).trans (Nat.pow_le_pow_left hK 8))
    _ = K^100 := by rw [←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨X,Y,Z,syncData_of_many_labels_of_linear_loss Q hl (hK.trans hlarge) hsize hgc
    (fun _ hy => (mem_product.mp (hR (hQR hy))).2) hh hj,hX,hY,hZ⟩

end
end E773.Selection14
