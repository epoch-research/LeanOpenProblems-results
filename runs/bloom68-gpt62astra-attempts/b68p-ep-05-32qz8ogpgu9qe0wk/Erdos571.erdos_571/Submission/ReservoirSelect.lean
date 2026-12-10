import Submission.PathBase

/-! Popular endpoints and a repeated, without-replacement common-neighbor count. -/
namespace Ex571.ResCount
open Finset
open scoped Classical
noncomputable section

/-- At each step every surviving object has at least `q` unused choices. A most
frequent unused choice therefore keeps at least one `R`th of the objects. -/
private theorem common_choices {α β : Type} (U : Finset α) (P : Finset β)
    (fan : β → Finset α) (h q R : ℕ) (hp : P.Nonempty) (hq : 0 < q)
    (hh : h ≤ q) (hu : U.card ≤ R*q)
    (hf : ∀ e ∈ P, fan e ⊆ U ∧ 2*q ≤ (fan e).card) :
    ∃ X ⊆ U, ∃ T ⊆ P, X.card = h ∧ P.card ≤ R^h * T.card ∧
      ∀ e ∈ T, X ⊆ fan e := by
  induction h with
  | zero => exact ⟨∅, empty_subset _, P, Subset.rfl, by simp, by simp, fun _ _ => empty_subset _⟩
  | succ t ih =>
    obtain ⟨X, hX, Q, hQ, hcard, hmass, hcommon⟩ := ih (by omega)
    let I := U \ X
    let keep (x : α) := Q.filter fun e => x ∈ fan e
    have hleft (e : β) (he : e ∈ Q) : q ≤ (I.filter (fun x => x ∈ fan e)).card := by
      obtain ⟨hEU, hsize⟩ := hf e (hQ he)
      have hdiff := card_le_card_sdiff_add_card (s := fan e) (t := X)
      have hsub : fan e \ X ⊆ I.filter (fun x => x ∈ fan e) := by
        intro x hx
        obtain ⟨hxe, hxX⟩ := mem_sdiff.mp hx
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hEU hxe, hxX⟩, hxe⟩
      have := card_le_card hsub
      omega
    have hQpos : Q.Nonempty := by
      by_contra! h
      simp_all
    obtain ⟨e, he⟩ := hQpos
    have hI : I.Nonempty := card_pos.mp (hq.trans_le ((hleft e he).trans (card_filter_le ..)))
    obtain ⟨x, hx, hmax⟩ := I.exists_max_image (fun a => (keep a).card) hI
    have havg : Q.card * q ≤ I.card * (keep x).card :=
      card_mul_le_card_mul (fun e x => x ∈ fan e) hleft hmax
    have hiu : I.card ≤ R*q := (card_le_card (sdiff_subset : I ⊆ U)).trans hu
    have hstep : Q.card ≤ R * (keep x).card := by
      apply Nat.le_of_mul_le_mul_right _ hq
      exact havg.trans ((Nat.mul_le_mul_right _ hiu).trans_eq (by ac_rfl))
    refine ⟨insert x X, insert_subset (mem_sdiff.mp hx).1 hX, keep x,
      (filter_subset ..).trans hQ, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hcard]
    · exact hmass.trans ((Nat.mul_le_mul_left _ hstep).trans_eq (by rw [pow_succ, mul_assoc]))
    · intro e he
      obtain ⟨heQ, hefan⟩ := mem_filter.mp he
      exact insert_subset hefan (hcommon e heQ)

/-- `T` counts distinct surviving ordered pairs, not just surviving endpoints.
Thus richness gives `M` paths for each object counted after the selection. -/
theorem select_pairs (n K C h : ℕ) : ∃ L D : ℕ, 0 < D ∧
    ∀ {V : Type} (U : Finset V) (E : Finset (V × V)) (d : ℕ), D ≤ d →
    U.card ≤ K*d → (∀ e ∈ E, e.1 ∈ U) → (E.image Prod.snd).card ≤ (K*d)^n →
    d^(n+1) < C*E.card →
    ∃ X ⊆ U, ∃ T ⊆ E, X.card = h ∧ d^(n+1) < L*T.card ∧
      ∀ e ∈ T, ∀ x ∈ X, (x, e.2) ∈ E := by
  let N := 4*C*K^n+1
  let R := 2*K*N
  have hN : 0 < N := Nat.succ_pos _
  refine ⟨2*C*R^h, (h+1)*N, Nat.mul_pos (Nat.succ_pos _) hN, ?_⟩
  intro V U E d hd hU hstart hend hsize
  let q := d / N
  have hq : h+1 ≤ q := (Nat.le_div_iff_mul_le hN).mpr hd
  have hqd : N*q ≤ d := Nat.mul_div_le d N
  have hdq : d ≤ 2*N*q := calc
    d ≤ N*(q+1) := (Nat.lt_mul_div_succ d hN).le
    _ ≤ N*(2*q) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl
  let fan (y : V) := U.filter (fun x => (x,y) ∈ E)
  let pop (e : V × V) := 2*q ≤ (fan e.2).card
  let P := E.filter pop
  let bad := E.filter fun e => ¬ pop e
  have hsum : P.card + bad.card = E.card := card_filter_add_card_filter_not pop
  have hb : bad.card ≤ 2*q * (E.image Prod.snd).card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
      (fun e he => mem_image_of_mem _ (mem_filter.mp he).1)
    intro y _
    by_cases hyp : 2*q ≤ (fan y).card
    · have hem : bad.filter (fun e => e.2 = y) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro e hbad hy
        apply (mem_filter.mp hbad).2
        simpa [pop, hy] using hyp
      change (bad.filter (fun e => e.2 = y)).card ≤ 2*q
      rw [hem]; simp
    · apply le_trans _ (le_of_not_ge hyp)
      apply card_le_card_of_injOn Prod.fst
      · intro e he
        obtain ⟨hb, hy⟩ := mem_filter.mp he
        have hE := (mem_filter.mp hb).1
        exact mem_filter.mpr ⟨hstart e hE, by simpa [← hy] using hE⟩
      · intro e he e' he' h1
        exact Prod.ext h1 ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm)
  have hsmall : 2*C*bad.card ≤ d^(n+1) := calc
    _ ≤ 2*C*(2*q*(K*d)^n) := Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ hend))
    _ = (4*C*K^n*q)*d^n := by rw [mul_pow]; ring
    _ ≤ (N*q)*d^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q (Nat.le_succ _))
    _ ≤ d*d^n := Nat.mul_le_mul_right _ hqd
    _ = _ := (pow_succ' ..).symm
  have hpop : d^(n+1) < 2*C*P.card := by
    rw [← hsum, Nat.mul_add] at hsize
    linarith only [hsize, hsmall]
  have hP : P.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hpop
  have huq : U.card ≤ R*q := hU.trans ((Nat.mul_le_mul_left K hdq).trans_eq (by dsimp [R]; ac_rfl))
  obtain ⟨X, hX, T, hT, hcard, hmass, hcommon⟩ := common_choices U P (fun e => fan e.2) h q R
    hP (by omega) (by omega) huq (fun e he => ⟨filter_subset .., (mem_filter.mp he).2⟩)
  refine ⟨X, hX, T, hT.trans (filter_subset ..), hcard, ?_, ?_⟩
  · exact hpop.trans_le ((Nat.mul_le_mul_left _ hmass).trans_eq (by ac_rfl))
  · intro e he x hx
    exact (mem_filter.mp (hcommon e he hx)).2

end
end Ex571.ResCount
