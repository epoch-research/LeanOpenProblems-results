import Submission.Proof.PacketStrataPower
import Submission.Proof.PacketStrataExtract

/-! # Uniform moving input walls and the one-sided prediction adapter -/
namespace PacketStrata.Physical
noncomputable section
open Finset MvPolynomial Audit104 MesoPack
open scoped Classical
variable {k : ℕ} {m b : Type} [Fintype m] [Fintype b]

/-- A common coefficient box for ALL plane polynomials of degree at most `d`. -/
def powers (d : ℕ) : Finset (Fin 2 →₀ ℕ) := (univ : Finset (HamPartition.Box 2 (d+1))).image HamPartition.exponent

theorem support_box {d : ℕ} (W : PlanePoly) (hd : W.totalDegree ≤ d) : W.support ⊆ powers d := by
  intro u hu; let t (i : Fin 2) : Fin (d+1) := ⟨u i,Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i hu).trans ((degreeOf_le_totalDegree ..).trans hd))⟩
  exact mem_image.mpr ⟨t,mem_univ _,DFunLike.ext _ _ fun _ ↦ rfl⟩

abbrev WallParams (m : Type) (d : ℕ) := m × ↥(powers d)
def wallCode (d : ℕ) (i : m) : Code (WallParams m d) (Fin 2) := ⟨powers d,fun a ↦ .var (i,a)⟩
def wallParams (d : ℕ) (W : m → PlanePoly) : WallParams m d → ℝ := fun a ↦ coeff a.2.val (W a.1)

omit [Fintype m] in
theorem wall_specializes (d : ℕ) (W : m → PlanePoly) (hd : ∀ i, (W i).totalDegree ≤ d) (i : m) :
    (wallCode d i).poly (wallParams d W) = W i := by
  change (∑ j : powers d, monomial j.val (coeff j.val (W i))) = W i
  calc _ = ∑ j ∈ powers d, monomial j (coeff j (W i)) := sum_attach (powers d) _
       _ = ∑ j ∈ (W i).support, monomial j (coeff j (W i)) := by
         symm; apply sum_subset (support_box _ (hd i)); intro j _ hn
         rw [notMem_support_iff.mp hn,map_zero]
       _ = _ := (W i).as_sum.symm

def CarrierRanks (a : m → Role) (j : m → Fin k) (K : IntermediateField ℚ ℝ) (w : Row k) :=
  ∀ i, ¬ AlgebraicIndependent K (coord (pin w (a i) (j i)))

omit [Fintype m] in
theorem carrierRanks_up (a : m → Role) (j : m → Fin k) {A B : IntermediateField ℚ ℝ}
    (le : A ≤ B) (w : Row k) (h : CarrierRanks a j A w) : CarrierRanks a j B w := by
  intro i hi; exact h i (AlgebraicIndependent.of_ringHom_of_comp_eq (IntermediateField.inclusion le)
    (RingHom.id ℝ) (by simpa using hi) (IntermediateField.inclusion le).injective rfl)

/-- Any fixed list of role/position requirements (`m=Unit`, `Fin 2`, etc.).
The generic input only tests packets satisfying the corresponding rank caps,
not packets on independent planes. The `W`s are quantified AFTER the price. -/
theorem carrier_power (d : ℕ) (a : m → Role) (j : m → Fin k) (gen : Generic k (CarrierRanks a j)) :
    ∃ C : ℕ, ∀ (W : m → PlanePoly), (∀ l, W l ≠ 0) → (∀ l, (W l).totalDegree ≤ d) →
      ∀ (G : Graph k), Marked G → ∀ S ⊆ G.rows, (∀ i ∈ S, ∀ l, ThreeCarriers.On (W l) (pin (G.w i) (a l) (j l))) →
        (S.card:ℝ) ≤ C*mass (4*k+2) G.n := by
  let H (z : WallParams m d ⊕ Slot k → ℝ) := ∀ l, (wallCode d l).Hit (z ∘ Sum.inl) (coord (pin (z ∘ Sum.inr) (a l) (j l)))
  have reg : Regular H := by
    apply Regular.all; intro l; apply (wallCode d l).regular
    · intro i; exact Read.var _
    · intro q; fin_cases q <;> exact Read.var _
  obtain ⟨C,hC⟩ := on_chart (carrierRanks_up a j) gen H reg (fun _ _ h l ↦ Code.dependent (h l))
  refine ⟨C,fun W nw hd G hg S sub hit ↦ hC G hg (wallParams d W) S sub (fun i hi l ↦ ?_)⟩
  change (wallCode d l).Hit (wallParams d W) (coord (pin (G.w i) (a l) (j l)))
  rw [Code.Hit,wall_specializes _ W hd]; exact ⟨nw l,hit i hi l⟩

/-- Two known physical walls at one mark. The remaining pin is only predicted
on the fiber over one opposite state. No common wall for the whole list and
no bound on occupations of any degree-`d` curve is required. -/
theorem two_walls_of_prediction (d : ℕ) (s t : Role) (ne : s ≠ t) (j : Fin k)
    (H : (b ⊕ Slot k → ℝ) → Prop) (reg : Regular H)
    (rank : ∀ p w, H (Sum.elim p w) → ¬AlgebraicIndependent (Base (Sum.elim p (state (full k) w s))) (coord (pin w t j))) :
    ∃ C : ℕ, ∀ (G : Graph k), Marked G → 0 < G.n → ∀ (U : ThreeCarriers.Walls),
      (∀ a ≠ t, U a ≠ 0 ∧ (U a).totalDegree ≤ d) → ∀ p S, S ⊆ G.rows →
      (∀ i ∈ S, H (Sum.elim p (G.w i)) ∧ ∀ a ≠ t, ThreeCarriers.On (U a) (pin (G.w i) a j)) →
      (S.card:ℝ) ≤ C*mass 1 G.n := by
  obtain ⟨K,d',hK⟩ := anchored_wall s t ne j H reg rank
  refine ⟨K*ThreeCarriers.price (max d d')+1,?_⟩; intro G hg hn U old p S sub ok
  rcases S.eq_empty_or_nonempty with h|hs
  · subst S; simp only [card_empty,Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨_,_,W,nw,hd,T,incl,ret,wall⟩ := hK G p S hs sub (fun i hi ↦ (ok i hi).1)
  let V a := if a=t then W else U a
  have laws (a) : V a ≠ 0 ∧ (V a).totalDegree ≤ max d d' := by
    dsimp [V]; split_ifs with h
    · exact ⟨nw,hd.trans (le_max_right ..)⟩
    · exact ⟨(old a h).1,(old a h).2.trans (le_max_left ..)⟩
  let P a := T.image fun i ↦ pin (G.w i) a j
  let h i := hub (G.w i) j
  have used : ∀ z ∈ T.image h, ThreeCarriers.Admits V P z := by
    intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz; have g := hg.1 i (sub (incl hi))
    refine ⟨fun a ↦ pin (G.w i) a j,g.2.1 j,fun a ↦ ⟨mem_image_of_mem _ hi,?_,g.1 a j⟩⟩
    dsimp [V]; split_ifs with e
    · exact e ▸ (wall i hi).1
    · exact (ok i (incl hi)).2 _ e
  have out := ThreeCarriers.admitting_subset V (fun a ↦ (laws a).1) (fun a ↦ (laws a).2) P (fun a ↦ pin_size G T (incl.trans sub) j a) _ used
  rw [card_image_of_injOn ((hg.2 j).mono (incl.trans sub))] at out
  exact anchor_power (D := 0) hn ret (by simpa only [mass,show rate 0=(11:ℝ)/6 by norm_num [rate]] using out)

end
end PacketStrata.Physical
