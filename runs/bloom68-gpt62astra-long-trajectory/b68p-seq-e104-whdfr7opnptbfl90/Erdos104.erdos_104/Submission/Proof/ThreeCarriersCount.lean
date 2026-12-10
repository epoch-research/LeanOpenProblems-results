import Submission.Proof.ThreeCarriersNoWeb

/-! # Counting different physical centers
Only the roles of the chosen witnesses are prescribed. Extra unit neighbors,
coincident input lists, unused pins and nongeneric finite data are allowed. -/
namespace Audit104.ThreeCarriers
noncomputable section
open MesoPack Finset RectangleIncidence
open scoped Classical ComplexConjugate

/-- A uniform natural constant, with the last summand reserving the centers
of entire unit-circle components of any of the three walls. -/
def price (d : ℕ) := formatPrice 11 (18+3*d) (max d 2)+1+3*d

theorem center_unique {w : Fin 3 → ℂ} (inj : Function.Injective w) {h k : ℂ}
    (a : ∀ i, dist (w i) h=1) (b : ∀ i, dist (w i) k=1) : h=k := by
  have dec (z : ℂ) (q : ∀ i, dist (w i) z=1) := decode_eq
    ((starRingEnd ℂ).injective.ne (inj.ne (show (0:Fin 3) ≠ 1 by decide)))
    ((starRingEnd ℂ).injective.ne (inj.ne (show (0:Fin 3) ≠ 2 by decide))) (inj.ne (show (1:Fin 3) ≠ 2 by decide))
    ((unit_iff ..).mp (q 0)) ((unit_iff ..).mp (q 1)) ((unit_iff ..).mp (q 2))
  exact (dec h a).symm.trans (dec k b)

/-- Unconditional bound on **distinct sites** with an arbitrary choice of one
proper triple per site. The wall tests need only hold on used assignments. -/
theorem assigned_centers {d n : ℕ} (W : Walls) (nw : ∀ i, W i ≠ 0) (deg : ∀ i, (W i).totalDegree ≤ d)
    (P : Fin 3 → Finset ℂ) (size : ∀ i, (P i).card ≤ n) (S : Finset ℂ) (w : ℂ → Fin 3 → ℂ)
    (used : ∀ h ∈ S, ∀ i, w h i ∈ P i) (wall : ∀ h ∈ S, ∀ i, On (W i) (w h i))
    (proper : ∀ h ∈ S, Function.Injective (w h)) (unit : ∀ h ∈ S, ∀ i, dist (w h i) h=1) :
    (S.card:ℝ) ≤ (price d:ℝ)*(n:ℝ)^((11:ℝ)/6) := by
  obtain he | ⟨h₀,hh₀⟩ := S.eq_empty_or_nonempty
  · subst S; simp only [card_empty,Nat.cast_zero]; positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (card_pos.mpr ⟨_,used h₀ hh₀ 0⟩).trans_le (size 0)
  choose m hm inj using fun i ↦ choose_direction (W i) (nw i) (P i)
  obtain ⟨k,cnt,C,eqC,cA,cD⟩ := small_chart W nw m deg
  let X i := (P i).image (scalar (m i)); let read i h := scalar (m i) (w h i)
  let E := excluded W nw; let T := S \ E
  have input (i) : (X i).card ≤ n := card_image_le.trans (size i)
  have good (t) (ht : t∈T) : Genuine W (w t) t := by
    obtain ⟨hs,he⟩ := mem_sdiff.mp ht
    exact ⟨wall t hs,unit t hs,proper t hs,fun i e ↦ he (mem_biUnion.mpr ⟨i,mem_univ _,(mem_bad ..).mpr e⟩)⟩
  have assigned (t) (ht : t∈T) : read 0 t ∈ X 0 ∧ read 1 t ∈ X 1 ∧ read 2 t ∈ X 2 ∧ Success W m (read 0 t) (read 1 t) (read 2 t) := by
    have mem (i) : read i t ∈ X i := mem_image_of_mem _ (used t (mem_sdiff.mp ht).1 i)
    exact ⟨mem 0,mem 1,mem 2,w t,t,good t ht,fun i ↦ by fin_cases i <;> rfl⟩
  have mult (a b c : ℝ) : (T.filter fun t ↦ read 0 t=a ∧ read 1 t=b ∧ read 2 t=c).card ≤ 1 := by
    apply card_le_one.mpr; intro v hv t ht
    obtain ⟨hv,va,vb,vc⟩ := mem_filter.mp hv; obtain ⟨ht,ta,tb,tc⟩ := mem_filter.mp ht
    have sv := (mem_sdiff.mp hv).1; have st := (mem_sdiff.mp ht).1
    have same (i) : w v i = w t i := inj i (used v sv i) (used t st i) (by
      change read i v=read i t; fin_cases i; exact va.trans ta.symm; exact vb.trans tb.symm; exact vc.trans tc.symm)
    exact center_unique (proper v sv) (unit v sv) (fun i ↦ same i ▸ unit t st i)
  have bound := C.carrier_count (finitePairs W m hm) (physical_rank W m hm C eqC)
    (V := 11) (by simp [Slot]) cA (max d 2) cD (input 0) (input 1) (input 2) T (read 0) (read 1) (read 2) assigned
    (M := 1) (fun a _ b _ c _ ↦ mult a b c)
  rw [one_mul] at bound
  have ex : (E.card:ℝ) ≤ (3*d:ℕ) := by exact_mod_cast excluded_card W nw deg
  have absorb : ((3*d:ℕ):ℝ) ≤ (3*d:ℕ)*(n:ℝ)^((11:ℝ)/6) := le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hn (by norm_num))
  have sum : (S.card:ℝ) ≤ (T.card:ℝ)+E.card := by exact_mod_cast card_le_card_sdiff_add_card (s := S) (t := E)
  exact sum.trans ((add_le_add bound (ex.trans absorb)).trans_eq (by rw [← add_mul,← Nat.cast_add]; rfl))

/-- A physical triple, not an algebraic test on the three names. -/
def Admits (W : Walls) (P : Fin 3 → Finset ℂ) (h : ℂ) := ∃ w : Fin 3 → ℂ, Function.Injective w ∧
  ∀ i, w i ∈ P i ∧ On (W i) (w i) ∧ dist (w i) h=1

theorem admitting_subset {d n : ℕ} (W : Walls) (nw : ∀ i, W i ≠ 0) (deg : ∀ i, (W i).totalDegree ≤ d)
    (P : Fin 3 → Finset ℂ) (size : ∀ i, (P i).card ≤ n) (S : Finset ℂ) (hs : ∀ h∈S, Admits W P h) :
    (S.card:ℝ) ≤ (price d:ℝ)*(n:ℝ)^((11:ℝ)/6) := by
  choose w inj spec using fun h : S ↦ hs h h.2
  let f (h : ℂ) := if hh : h∈S then w ⟨h,hh⟩ else 0
  have eq (h) (hh : h∈S) : f h=w ⟨h,hh⟩ := dif_pos hh
  exact assigned_centers W nw deg P size S f (fun h hh i ↦ eq h hh ▸ (spec ⟨h,hh⟩ i).1)
    (fun h hh i ↦ eq h hh ▸ (spec ⟨h,hh⟩ i).2.1) (fun h hh ↦ eq h hh ▸ inj ⟨h,hh⟩)
    (fun h hh i ↦ eq h hh ▸ (spec ⟨h,hh⟩ i).2.2)

theorem admits_finite (W : Walls) (P : Fin 3 → Finset ℂ) : {h | Admits W P h}.Finite := by
  apply ((P 0).finite_toSet.biUnion fun a _ ↦ (P 1).finite_toSet.biUnion fun b _ ↦ centers_finite a b).subset
  rintro h ⟨w,inj,g⟩; exact Set.mem_iUnion₂.mpr ⟨w 0,(g 0).1,Set.mem_iUnion₂.mpr ⟨w 1,(g 1).1,inj.ne (by decide),(g 0).2.2,(g 1).2.2⟩⟩

/-- All distinct radius-one centers admitting a proper ordered triple. -/
def centers (W : Walls) (P : Fin 3 → Finset ℂ) := (admits_finite W P).toFinset
@[simp] theorem mem_centers {W : Walls} {P : Fin 3 → Finset ℂ} {h : ℂ} : h ∈ centers W P ↔ Admits W P h := Set.Finite.mem_toFinset _

theorem centers_count {d n : ℕ} (W : Walls) (nw : ∀ i, W i ≠ 0) (deg : ∀ i, (W i).totalDegree ≤ d)
    (P : Fin 3 → Finset ℂ) (size : ∀ i, (P i).card ≤ n) :
    ((centers W P).card:ℝ) ≤ (price d:ℝ)*(n:ℝ)^((11:ℝ)/6) :=
  admitting_subset W nw deg P size _ (fun _ h ↦ mem_centers.mp h)

/-- Three-carrier theorem with the constant quantified **before all data**. -/
theorem three_carriers_on_walls (d : ℕ) : ∃ C > (0:ℝ), ∀ (n : ℕ) (W : Walls), (∀ i, W i ≠ 0) → (∀ i, (W i).totalDegree ≤ d) →
    ∀ P : Fin 3 → Finset ℂ, (∀ i, (P i).card ≤ n) → ((centers W P).card:ℝ) ≤ C*(n:ℝ)^((11:ℝ)/6) := by
  refine ⟨price d,?_,fun _ W nw deg P sz ↦ centers_count W nw deg P sz⟩; unfold price; positivity

end
end Audit104.ThreeCarriers
