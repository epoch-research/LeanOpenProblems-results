import Submission.Proof.Group127Budget
import Submission.Proof.Group127Loss
import Submission.Proof.Group127Pool
import Submission.Proof.Group127Unit

/-! # One group for many actual owners; scheduled score supply

`Selected` retains the signed orientation as well as the two triangle
inequality versions. In particular the stronger unsplit test can be used
without charging the number of owners or privately maximizing any key. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126 Real Filter
open scoped BigOperators Classical Topology
noncomputable section
variable (F : Family)

structure Selected (N b k H R : ℕ) (O : Finset ℕ) (δ : ℝ) (g : Key F.r) (I : Finset ℕ) : Prop where
  group : g ∈ groups F H
  sub : I ⊆ O
  ne : I.Nonempty
  count : δ * O.card ≤ (I.card:ℝ)
  pool : 8*δ < 𝔼 p ∈ O, signedScore F N b k H p R g
  signed : ∀ p ∈ I, 6*δ ≤ signedScore F N b k H p R g
  unsplit : ∀ p ∈ I, 6*δ ≤ ‖joint F N b k H p R g‖
  absolute : ∀ p ∈ I, 6*δ ≤ qscore F N b k H p R g

theorem select (N b k H R : ℕ) (O : Finset ℕ) (ne : O.Nonempty) {δ : ℝ} (dt : 0<δ)
    (sep : ∀ p ∈ O, 2*H<p) (high : 8*δ*(∑ g ∈ groups F H, prefactor F g) < 𝔼 p ∈ O, F.retainedSum N b k H p R) :
    ∃ g I, Selected F N b k H R O δ g I := by
  obtain ⟨g,hg,pool⟩ := select_signed F N b k H R O high
  let y := fun p => signedScore F N b k H p R g
  let I := O.filter fun p => 6*δ ≤ y p
  have u p : y p ≤ ‖joint F N b k H p R g‖ := signed_le ..
  have q p := joint_le F N b k H p R g
  have many' := many ne y dt (fun p hp => (u p).trans ((q p).trans (qscore_unit F _ _ _ _ _ _ (sep p hp) hg))) pool
  have s (p) (h : p ∈ I) : 6*δ ≤ y p := (mem_filter.mp h).2
  exact ⟨g,I,⟨hg,filter_subset ..,many'.2,many'.1,pool,s,fun p h => (s p h).trans (u p),fun p h => (s p h).trans ((u p).trans (q p))⟩⟩

/-- End-to-end extraction from the retained-sum interface. A uniform `T`
per owner suffices (`X²=T`); the `T loglog N` lower bound has slack.
`N` need not vary continuously. The threshold for `L` is independent of
all masks, numerical groups, installed symbols and owner sets. -/
theorem scheduled (r : ℕ) {A β E : ℝ} (gap : 6*A+5 < β) (hE : 0≤E) : ∀ᶠ L : ℝ in atTop,
    ∀ (F : Family) (N b k H R : ℕ) (O : Finset ℕ), F.r = r → L = log N → F.W = L^A → F.cap ≤ N →
      (H:ℝ) ≤ F.W^4 → (∀ q ∈ F.Q, (q:ℝ) ≤ L^E) → (∀ s ∈ F.S, (s:ℝ) ≤ L^E) →
      O.Nonempty → (∀ p ∈ O, 2*H < p) → 0 < F.X → (∀ p ∈ O, F.X^2 ≤ F.retainedSum N b k H p R) →
      ∃ g I, Selected F N b k H R O (L^(-β)) g I := by
  obtain ⟨C,hC,budget⟩ := budget_uniform
  let K := C*2^(r+1)*(1+E/log 2)^(r+1)
  have hK : 0<K := by dsimp [K]; positivity
  filter_upwards [charge_margin r (C:=K) hK gap,eventually_ge_atTop (1:ℝ)] with L loss hL
  intro F N b k H R O hr hN hw cap cut hq hs ne sep xpos retained
  subst L
  have pos := zero_lt_one.trans_le hL
  have dt := rpow_pos_of_pos pos (-β)
  apply select F N b k H R O ne dt sep
  have bud := budget F N H E cap hL cut hE hq hs
  conv at bud => rhs; rw [hw,hr,mul_pow]
  calc _ ≤ 8*(log N)^(-β) * (C*2^(r+1)*F.X^2*((log N)^A)^6*(log N)^5*((1+E/log 2)^(r+1)*(1+log (log N))^(r+1))) := mul_le_mul_of_nonneg_left bud (by positivity)
       _ = F.X^2*(8*(log N)^(-β)*(K*((log N)^A)^6*(log N)^5*(1+log (log N))^(r+1))) := by dsimp [K]; ring
       _ < F.X^2 := by simpa only [mul_one] using mul_lt_mul_of_pos_left loss (sq_pos_of_pos xpos)
       _ ≤ _ := le_expect ne retained

/-- The retained lower bound of `Surplus127.eight_box` exceeds the input
of `scheduled` on the owner dyad as soon as `ℓ/2 - fraction ≥ 1`. -/
theorem retained_scale {N p : ℕ} {P ℓ err x : ℝ} (hP : 0<P) (hp : 0<p) (hi : (p:ℝ)<2*P)
    (scale : F.X = sqrt (N/P)) (lpos : 0≤ℓ) (slack : 1 ≤ ℓ/2-err)
    (h : ((N:ℝ)/p)*ℓ-F.X^2*err ≤ x) : F.X^2 ≤ x := by
  have T : F.X^2 = N/P := scale ▸ sq_sqrt (by positivity)
  have lower : F.X^2/2 ≤ (N:ℝ)/p := by
    rw [T,div_div]; apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hp); linarith
  have hh := mul_le_mul_of_nonneg_right lower lpos
  have ss := mul_le_mul_of_nonneg_left slack (sq_nonneg F.X)
  linarith only [ss,hh,h]

end
end Erdos970.Research.Group127
