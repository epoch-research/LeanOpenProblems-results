import Submission.LightCounting

/-! # Pinning paths and selecting private interiors -/

namespace E571.Light

abbrev Full (V : Type) (s : ℕ) := Seq V (s + 3)
abbrev Pos (s : ℕ) := Fin (s + 4)

def pinIdx (s : ℕ) : Bool → Pos s
  | false => 0
  | true => ⟨s+3, by omega⟩

def branchIdx (s : ℕ) : Bool → Pos s
  | false => ⟨1, by omega⟩
  | true => ⟨s+2, by omega⟩

def midIdx {s : ℕ} (i : Fin s) : Pos s := ⟨i.val + 2, by omega⟩

private def pair {s : ℕ} {V : Type} (p : Full V s) : V × V :=
  (p (branchIdx s false), p (branchIdx s true))

/-- All roles and private interiors in one pinned packing. -/
structure Packing {V : Type} (G : SimpleGraph V) (s : ℕ) where
  family : Finset (Full V s)
  ne : family.Nonempty
  pin : Bool → V
  label : V → Pos s
  isPath : ∀ p ∈ family, IsPath G p
  pinned : ∀ p ∈ family, ∀ b, p (pinIdx s b) = pin b
  labeled : ∀ p ∈ family, Function.LeftInverse label p
  pair_inj : ∀ p ∈ family, ∀ q ∈ family, p (branchIdx s false) = q (branchIdx s false) →
    p (branchIdx s true) = q (branchIdx s true) → p = q
  mid_inj : ∀ p ∈ family, ∀ q ∈ family, ∀ i j : Fin s, p (midIdx i) = q (midIdx j) → p = q ∧ i = j

private theorem seg_mem {V : Type} {n i l : ℕ} {F : Finset (Seq V n)} {p : Seq V n}
    (hp : p ∈ F) (h : i + l ≤ n) :
    seg p i l h ∈ endsFiber (segments F i l h) (p ⟨i, by omega⟩) (p ⟨i+l, by omega⟩) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, rfl, rfl⟩

/-- With both pins fixed, the single segment *between the branch vertices* determines the path. -/
private theorem pair_count {V : Type} {s f : ℕ} {F A : Finset (Full V s)} (sub : A ⊆ F)
    (hb : SegBound F (s+1) f) {pin : Bool → V} (hpins : ∀ p ∈ A, ∀ b, p (pinIdx s b) = pin b)
    {z : V × V} (hpair : ∀ p ∈ A, pair p = z) : A.card ≤ f := by
  classical
  have hs : 1 + (s+1) ≤ s+3 := by omega
  let S := endsFiber (segments F 1 (s+1) hs) z.1 z.2
  apply le_trans (b := S.card) _ (hb 1 (s+1) hs (by omega) le_rfl _ _)
  apply Finset.card_le_card_of_injOn (fun p => seg p 1 (s+1) hs)
  · intro p hp
    have h₁ := congrArg Prod.fst (hpair p hp)
    have h₂ := congrArg Prod.snd (hpair p hp)
    change p (branchIdx s false) = z.1 at h₁
    change p (branchIdx s true) = z.2 at h₂
    have hi : (⟨1+(s+1), by omega⟩ : Pos s) = branchIdx s true := Fin.ext (by simp [branchIdx]; omega)
    change seg p 1 (s+1) hs ∈ endsFiber _ z.1 z.2
    rw [← h₁, ← h₂, ← hi]
    exact seg_mem (sub hp) hs
  · intro p hp q hq he
    funext j
    by_cases h0 : j.val = 0
    · rw [show j = pinIdx s false from Fin.ext h0, hpins p hp, hpins q hq]
    by_cases hN : j.val = s+3
    · rw [show j = pinIdx s true from Fin.ext hN, hpins p hp, hpins q hq]
    let t : Fin (s+1+1) := ⟨j.val-1, by omega⟩
    have hi : (⟨1+t.val, by omega⟩ : Pos s) = j := Fin.ext (by dsimp [t]; omega)
    simpa only [seg, hi] using congrFun he t

/-- For paths with a prescribed vertex in an interior position, split there. Each of the
prefix and suffix is a bounded segment, and together they determine the entire sequence. -/
private theorem mid_count {V : Type} {s f : ℕ} {F A : Finset (Full V s)} (sub : A ⊆ F)
    (hb : SegBound F (s+1) f) {pin : Bool → V} (hpins : ∀ p ∈ A, ∀ b, p (pinIdx s b) = pin b)
    (i : Fin s) {z : V} (hz : ∀ p ∈ A, p (midIdx i) = z) : A.card ≤ f^2 := by
  classical
  let a := i.val + 2
  let b := s+3-a
  have h0 : 0+a ≤ s+3 := by dsimp [a]; omega
  have hab : a+b = s+3 := by dsimp [a,b]; omega
  let S := endsFiber (segments F 0 a h0) (pin false) z
  let T := endsFiber (segments F a b hab.le) z (pin true)
  have hS : S.card ≤ f := hb 0 a h0 (by dsimp [a]; omega) (by dsimp [a]; omega) _ _
  have hT : T.card ≤ f := hb a b hab.le (by dsimp [b,a]; omega) (by dsimp [b,a]; omega) _ _
  have hc : (S ×ˢ T).card ≤ f^2 := by rw [Finset.card_product, sq]; exact Nat.mul_le_mul hS hT
  apply le_trans _ hc
  apply Finset.card_le_card_of_injOn (fun p => (seg p 0 a h0, seg p a b hab.le))
  · intro p hp
    apply Finset.mem_product.mpr
    have he : (⟨a+b, by omega⟩ : Pos s) = pinIdx s true := Fin.ext hab
    have hm : (⟨0+a, by omega⟩ : Pos s) = midIdx i := Fin.ext (Nat.zero_add a)
    constructor
    · change seg p 0 a h0 ∈ endsFiber _ (pin false) z
      rw [← hpins p hp false, ← hz p hp, ← hm]
      exact seg_mem (sub hp) h0
    · change seg p a b hab.le ∈ endsFiber _ z (pin true)
      rw [← hpins p hp true, ← hz p hp, ← he]
      exact seg_mem (sub hp) hab.le
  · intro p _ q _ he
    funext j
    by_cases hj : j.val ≤ a
    · let k : Fin (a+1) := ⟨j.val, by omega⟩
      have hi : (⟨0+k.val, by omega⟩ : Pos s) = j := Fin.ext (Nat.zero_add j.val)
      simpa only [seg, hi] using congrFun (congrArg Prod.fst he) k
    · let k : Fin (b+1) := ⟨j.val-a, by omega⟩
      have hi : (⟨a+k.val, by omega⟩ : Pos s) = j := Fin.ext (by dsimp [k]; omega)
      simpa only [seg, hi] using congrFun (congrArg Prod.snd he) k

/-- The loss after pinning, independent of the host. -/
def loss (s f : ℕ) := (s+4)^(s+4) * (f + s * f^2 + 1)

theorem loss_pos (s f : ℕ) : 0 < loss s f := by unfold loss; positivity

/-- Pin the two endpoints, separate roles, then delete conflicts. A chosen path
costs at most `f + s*f^2` paths once the roles are separated. -/
theorem select_packing {V : Type} [Fintype V] {G : SimpleGraph V} {s f : ℕ}
    {F : Finset (Full V s)} (hne : F.Nonempty) (hF : F ⊆ paths G (s+3)) (hb : SegBound F (s+1) f) :
    ∃ P : Packing G s, F.card ≤ (Fintype.card V)^2 * loss s f * P.family.card := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  let : Nonempty V := ⟨p₀ 0⟩
  let key (p : Full V s) := (p (pinIdx s false), p (pinIdx s true))
  obtain ⟨pins, A, hAF, hkey, hA⟩ := pin_key F key
  let pin : Bool → V := fun b => if b then pins.2 else pins.1
  have hpins (p) (hp : p ∈ A) (b : Bool) : p (pinIdx s b) = pin b := by
    cases b
    · exact congrArg Prod.fst (hkey p hp)
    · exact congrArg Prod.snd (hkey p hp)
  have hpath (p) (hp : p ∈ F) : IsPath G p := (Finset.mem_filter.mp (hF hp)).2
  obtain ⟨c, D, hDA, hc, hD⟩ := label_many A fun p hp => (hpath p (hAF hp)).1
  let R (p q : Full V s) := pair q = pair p ∨ ∃ i : Fin s, q (midIdx i) = p (midIdx i)
  let block (p : Full V s) := D.filter (R p)
  have symm (p q : Full V s) (h : R p q) : R q p := by
    rcases h with h | ⟨i,h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨i,h.symm⟩
  have hblock (p) (_ : p ∈ D) : (block p).card ≤ f + s * f^2 + 1 := by
    let E := D.filter (fun q => pair q = pair p)
    let M (i : Fin s) := D.filter (fun q => q (midIdx i) = p (midIdx i))
    have hE : E.card ≤ f := by
      apply pair_count (F := F) (fun q h => hAF (hDA (Finset.mem_filter.mp h).1)) hb
        (fun q h => hpins q (hDA (Finset.mem_filter.mp h).1)) (fun q h => (Finset.mem_filter.mp h).2)
    have hM (i : Fin s) : (M i).card ≤ f^2 := by
      apply mid_count (F := F) (fun q h => hAF (hDA (Finset.mem_filter.mp h).1)) hb
        (fun q h => hpins q (hDA (Finset.mem_filter.mp h).1)) i (fun q h => (Finset.mem_filter.mp h).2)
    have hcov : block p ⊆ E ∪ Finset.univ.biUnion M := by
      intro q hq
      obtain ⟨hq, hr⟩ := Finset.mem_filter.mp hq
      rcases hr with h | ⟨i,h⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq,h⟩⟩)
    have hm : (Finset.univ.biUnion M).card ≤ s * f^2 := by
      calc _ ≤ ∑ i, (M i).card := Finset.card_biUnion_le
           _ ≤ ∑ _i : Fin s, f^2 := Finset.sum_le_sum fun i _ => hM i
           _ = _ := by simp
    have hh := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨T, hTD, hsep, hT⟩ := pack_blocks D block _
    (fun p hp => Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩)
    (fun p _ q hq h => Finset.mem_filter.mpr ⟨hq,
      symm q p (Finset.mem_filter.mp h).2⟩) hblock
  have hcard : F.card ≤ (Fintype.card V)^2 * loss s f * T.card := calc
    F.card ≤ Fintype.card (V × V) * A.card := hA
    _ ≤ Fintype.card (V × V) * (Fintype.card (Pos s) ^ Fintype.card (Pos s) *
          ((f + s * f^2 + 1) * T.card)) := by gcongr; exact hD.trans (Nat.mul_le_mul_left _ hT)
    _ = _ := by simp [loss, sq, mul_assoc]
  refine ⟨{ family := T, ne := ?_, pin := pin, label := c,
            isPath := fun p hp => hpath p (hAF (hDA (hTD hp))),
            pinned := fun p hp => hpins p (hDA (hTD hp)), labeled := fun p hp => hc p (hTD hp),
            pair_inj := ?_, mid_inj := ?_ }, hcard⟩
  · by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hcard
    simp [hcard] at hp₀
  · intro p hp q hq hl hr
    exact hsep p hp q hq (Finset.mem_filter.mpr ⟨hTD hq, Or.inl (Prod.ext hl.symm hr.symm)⟩)
  · intro p hp q hq i j h
    have he := congrArg c h
    rw [hc p (hTD hp) _, hc q (hTD hq) _] at he
    have hij : i = j := Fin.ext (by have := congrArg Fin.val he; simpa [midIdx] using this)
    subst j
    exact ⟨hsep p hp q hq (Finset.mem_filter.mpr ⟨hTD hq, Or.inr ⟨i,h.symm⟩⟩), rfl⟩

end E571.Light
