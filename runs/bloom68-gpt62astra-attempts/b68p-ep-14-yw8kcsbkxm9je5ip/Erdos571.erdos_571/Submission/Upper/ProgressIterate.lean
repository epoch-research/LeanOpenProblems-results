import Submission.Upper.ProgressRound

/-! # Backward budgets for a strictly growing marked set

At depth `d` (the actual number of unmarked hubs), the whole current family
certifies amplitude `amp d`. A round is paid for depth `d-1`; if more than one
hub is marked, both the mass and the amplitude suffice for the smaller depth.
-/

namespace Erdos571.Hub.Mark
open Finset SimpleGraph Batch

variable {h k : ℕ} {a : Hubs h → ℕ}

private theorem shrink_cert {V : Type} {G : SimpleGraph V} {M : Finset (Hubs h)}
    {lab : Root a → Role a k} {f : Role a k → V} {t old : ℕ}
    (cert : Cert G M lab f old) (le : t ≤ old) : Cert G M lab f t := by
  obtain ⟨draw,anchor,clean,edge⟩ := cert
  let ix := Fin.castLEEmb le
  refine ⟨fun z ↦ draw (ix z),fun z ↦ anchor _,?_,fun z ↦ edge _⟩
  intro z w x y hx hy he
  obtain ⟨eq,hs⟩ := clean (ix z) (ix w) x y hx hy he
  exact ⟨eq,hs.imp_right (fun e ↦ ix.injective e)⟩

/-- More than the reservation cost for the next amplitude. -/
private def amp (r t : ℕ) : ℕ → ℕ
  | 0 => t
  | d+1 => (2*amp r t d + 1)*r + 1 + amp r t d

private theorem amp_mono (r t : ℕ) : Monotone (amp r t) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_left ..

/-- Coefficient of `L` needed to pay the binned loss and retain one subfamily. -/
private def mass (loss colors : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => loss + colors * mass loss colors d

private theorem mass_mono (loss colors : ℕ) : Monotone (mass loss colors) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => exact Nat.add_le_add_left (Nat.mul_le_mul_left colors ih) loss

private theorem depth_le (M : Finset (Hubs h)) : Mᶜ.card ≤ h+1 :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Uniform mass and amplitude suffice from any legal initial state. The
terminal certificate still belongs to a row of the original family. -/
theorem full_certificate {hk : 2 ≤ k} (moves : HasMoves a hk) (joins : Joins a hk) (s t : ℕ) :
    ∃ c old : ℕ, ∀ (n D L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (O : Finset (Interval.Row a k G)) (M : Finset (Hubs h)) (lab : Root a → Role a k),
      Legal M lab → TypedOn O (fun g ↦ ⇑g) → (∀ g ∈ O, Light (template a k) G k s g) →
      (∀ v, G.degree v ≤ D) → (∀ B : Interval h, n^(1+B.Y a)*D^(Interval.b a k-(k*B.Y a+B.u)) ≤ L) →
      c*L < O.card → (∀ g ∈ O, Cert G M lab g old) →
      ∃ f ∈ O, ∃ lab', Legal univ lab' ∧ Cert G univ lab' f t := by
  let R := Fintype.card (Role a k)
  let A := amp R t
  let P := max (max 2 s) (A (h+1))
  let loss := roundLoss a k s P
  let colors := 2^(h+1)
  let b := mass loss colors
  have hA : Monotone A := amp_mono ..
  have hb : Monotone b := mass_mono ..
  have hs : s ≤ P := (le_max_right 2 s).trans (le_max_left ..)
  have htwo : 2 ≤ P := (le_max_left 2 s).trans (le_max_left ..)
  refine ⟨b (h+1),A (h+1),?_⟩
  intro n D L G _ O M lab legal typed light deg budget large old
  have go : ∀ d (N : Finset (Hubs h)) (names : Root a → Role a k), Nᶜ.card = d → Legal N names →
      ∀ Z ⊆ O, b d * L < Z.card → (∀ g ∈ Z, Cert G N names g (A d)) →
      ∃ f ∈ Z, ∃ lab', Legal univ lab' ∧ Cert G univ lab' f t := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro N names depth ok Z sub big cert
      cases d with
      | zero =>
        obtain rfl : N = univ := (compl_eq_empty_iff N).mp (card_eq_zero.mp depth)
        obtain ⟨f,hf⟩ := card_pos.mp ((Nat.zero_le _).trans_lt big)
        exact ⟨f,hf,names,ok,cert f hf⟩
      | succ d =>
        have notDone : N ≠ univ := by rintro rfl; simp at depth
        have hd : d ≤ h+1 := by have := depth_le N; omega
        have power_le : A d ≤ P := (hA hd).trans (le_max_right ..)
        have room : (2*A d+1)*R < A (d+1) := Nat.lt_add_right (A d) (Nat.lt_succ_self _)
        have paid : loss * L + colors * (b d * L) < Z.card := by
          change (loss + colors * b d) * L < Z.card at big
          rwa [Nat.add_mul,Nat.mul_assoc] at big
        obtain ⟨N',names',ok',less,Z',sub',big',cert'⟩ := certified_round moves joins ok notDone
          (fun _ hi _ hj _ _ he ↦ typed (sub hi) (sub hj) he) (fun f hf ↦ light f (sub hf))
          deg budget hs htwo power_le room paid cert
        have next : N'ᶜ.card < d+1 := less.trans_eq depth
        obtain ⟨f,hf,l,w⟩ := ih _ next N' names' rfl ok' Z' (sub'.trans sub)
          ((Nat.mul_le_mul_right L (hb (Nat.le_of_lt_succ next))).trans_lt big')
          (fun g hg ↦ shrink_cert (cert' g hg) (hA (Nat.le_of_lt_succ next)))
        exact ⟨f,sub' hf,l,w⟩
  exact go _ M lab rfl legal O Subset.rfl
    ((Nat.mul_le_mul_right L (hb (depth_le M))).trans_lt large)
    (fun g hg ↦ shrink_cert (old g hg) (hA (depth_le M)))

end Erdos571.Hub.Mark
