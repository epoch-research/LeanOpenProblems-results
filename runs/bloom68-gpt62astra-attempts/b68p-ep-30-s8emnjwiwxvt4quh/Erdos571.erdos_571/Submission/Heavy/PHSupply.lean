import Submission.Heavy.PHCore

namespace PP.PH
open Finset
noncomputable section
open Classical

private lemma cutSum {X : Type} (S : Finset X) (p : X → Prop) [DecidablePred p] (v : X → ℕ) (a b : ℕ)
    (lo : ∀ x ∈ S, ¬p x → v x ≤ b) (hi : ∀ x ∈ S, v x ≤ a) :
    ∑ x ∈ S, v x ≤ S.card*b + (S.filter p).card*a := by
  calc _ ≤ ∑ x ∈ S, (b + (if p x then a else 0)) := by
          apply sum_le_sum; intro x hx; by_cases h : p x <;> simp [h]
          · have := hi x hx; omega
          · exact lo x hx h
       _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

variable {V : Type} [Fintype V] {G : SimpleGraph V} {H D B N : ℕ} (C : Core G H D B N)

private def partners (u : V) (F : Finset V) := (C.U.filter fun y => N ≤ meet G C.A u y) \ F

omit [Fintype V] in
/-- Every endpoint has many rich partners, even after deleting the reservation. -/
private lemma many (hB : 8*H*N ≤ B) (hB' : 0 < B) (hD : 8*H*N ≤ D)
    {u} (hu : u ∈ C.U) (F : Finset V) (hF : F.card ≤ N) : D ≤ 4*H*(partners C u F).card := by
  let Y := C.U.filter fun y => N ≤ meet G C.A u y
  have hrow : row G B C.U C.A u ≤ C.U.card * N + Y.card * B :=
    cutSum C.U (fun y => N ≤ meet G C.A u y) (wt G B C.A u) B N (fun y _ hn => (min_le_right ..).trans (Nat.le_of_not_ge hn)) (fun _ _ => min_le_left ..)
  have hY : Y.card ≤ (partners C u F).card + N := card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hF _)
  have h1 := Nat.mul_le_mul_right N C.size
  have h2 := Nat.mul_le_mul_right B hY
  have hr' : row G B C.U C.A u ≤ D*N + ((partners C u F).card+N)*B := by omega
  have hr := (C.rows _ hu).trans (Nat.mul_le_mul_left (2*H) hr')
  have h3 := Nat.mul_le_mul_right D hB
  have h4 := Nat.mul_le_mul_right B hD
  apply Nat.le_of_mul_le_mul_left (c := B) _ hB'
  nlinarith only [hr,h3,h4]

private def fiber {q : ℕ} (u : Fin q → V) (F : Finset V) (y : V) :=
  univ.filter fun i => y ∈ partners C (u i) F
private def popular (s : ℕ) {q : ℕ} (u : Fin q → V) (F : Finset V) :=
  C.U.filter fun y => s ≤ (fiber C u F y).card

omit [Fintype V] in
private lemma fiberSum {q : ℕ} (u : Fin q → V) (F : Finset V) :
    ∑ y ∈ C.U, (fiber C u F y).card = ∑ i, (partners C (u i) F).card := by
  simp only [fiber,card_filter]; rw [sum_comm]; apply sum_congr rfl
  intro i _; rw [sum_boole]; change (C.U.filter _).card = _; apply congrArg Finset.card
  ext y; simp [partners,and_left_comm,and_comm]

omit [Fintype V] in
private lemma popularSize (hH : 0 < H) (hB : 8*H*N ≤ B) (hB' : 0 < B) (hD : 8*H*N ≤ D)
    (s : ℕ) (hs : 0 < s) (u : Fin (8*H*s) → V) (hu : ∀ i, u i ∈ C.U) (F : Finset V) (hF : F.card ≤ N) :
    D ≤ 8*H*(popular C s u F).card := by
  let Z := popular C s u F
  have lo : 8*H*s*D ≤ 4*H * ∑ i, (partners C (u i) F).card := by
    rw [mul_sum]; simpa using sum_le_sum (s := univ) (fun i _ => many C hB hB' hD (hu i) F hF)
  have hi : (∑ y ∈ C.U, (fiber C u F y).card) ≤ C.U.card*s + Z.card*(8*H*s) :=
    cutSum C.U (fun y => s ≤ (fiber C u F y).card) (fun y => (fiber C u F y).card) (8*H*s) s (fun _ _ h => Nat.le_of_not_ge h) (fun y _ => by simpa using (fiber C u F y).card_le_univ)
  rw [← fiberSum] at lo
  have h' := lo.trans (Nat.mul_le_mul_left (4*H) (hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_right s C.size) _)))
  apply Nat.le_of_mul_le_mul_left (c := 4*H*s) _ (by positivity)
  dsimp [Z] at h'
  nlinarith only [h']

private lemma allRows (Z : Finset V) (hZ : Z ⊆ C.U) :
    Z.card * (B*D) ≤ 2*H * ∑ c ∈ C.A, degIn G Z c * degIn G C.U c := by
  have h := sum_le_sum (s := Z) fun x hx => C.rows x (hZ hx)
  have hr := calc ∑ x ∈ Z, row G B C.U C.A x ≤ ∑ x ∈ Z, ∑ y ∈ C.U, meet G C.A x y :=
                    sum_le_sum fun _ _ => sum_le_sum fun _ _ => min_le_right ..
                  _ = _ := doubleMeet G Z C.U C.A
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left (2*H) hr)

/-- The star centre is chosen on the popular *destinations*. Capping pair
    multiplicities only lowers the count used here. -/
private lemma starCenter (hd : ∀ v, G.degree v ≤ D) (hD' : 0 < D) (hB : 4*H*N*(8*H) < B)
    (Z : Finset V) (hZ : Z ⊆ C.U) (hz : D ≤ 8*H*Z.card) (F : Finset V) (hF : F.card ≤ N) :
    ∃ c ∉ F, N ≤ degIn G Z c := by
  by_contra! fail
  have hup (c) : degIn G Z c * degIn G C.U c ≤ N * degIn G C.U c + (if c ∈ F then D^2 else 0) := by
    by_cases h : c ∈ F
    · rw [if_pos h]; apply Nat.le_add_left_of_le
      have h1 := (degIn_mono G (subset_univ Z) c).trans ((degIn_univ G c) ▸ hd c)
      have h2 := (degIn_mono G (subset_univ C.U) c).trans ((degIn_univ G c) ▸ hd c)
      simpa [pow_two] using Nat.mul_le_mul h1 h2
    · rw [if_neg h,add_zero]; exact Nat.mul_le_mul_right _ (fail c h).le
  have hfilter : (C.A.filter fun c => c ∈ F).card ≤ N :=
    (card_le_card (fun _ h => (mem_filter.mp h).2)).trans hF
  have hi : incid G C.U C.A ≤ D^2 := (incid_le G hd ..).trans (by simpa [pow_two] using Nat.mul_le_mul_right D C.size)
  have h := sum_le_sum (s := C.A) fun c _ => hup c
  rw [sum_add_distrib, ← mul_sum, ← sum_filter] at h
  simp only [sum_const,nsmul_eq_mul] at h
  have hsum : (∑ c ∈ C.A, degIn G Z c * degIn G C.U c) ≤ 2*N*D^2 := by
    change _ ≤ N*incid G C.U C.A + _ at h
    have := Nat.mul_le_mul_left N hi; have := Nat.mul_le_mul_right (D^2) hfilter
    nlinarith only [h,‹N * incid G C.U C.A ≤ _›,‹_ * D ^ 2 ≤ _›]
  have hr := (allRows C Z hZ).trans (Nat.mul_le_mul_left (2*H) hsum)
  have hq := Nat.mul_le_mul_right (8*H) hr
  have hh := Nat.mul_le_mul_left (B*D) hz
  have hh' := Nat.mul_lt_mul_of_pos_right hB (show 0 < D^2 by positivity)
  nlinarith only [hq,hh,hh']

include C

/-- Convert the counted core into the instruction interface, uniformly for all
    future forbidden lists and all (possibly thinned) arrays of sources. -/
theorem arenaOf (hH : 0 < H) (hd : ∀ v, G.degree v ≤ D) (hD' : 0 < D) (hD : 8*H*N ≤ D)
    (hb : 8*H*N ≤ B) (hb' : 4*H*N*(8*H) < B) : Nonempty (Arena G (8*H) N) := by
  have hB : 0 < B := by omega
  refine ⟨{ W := C.U, z := C.z, start := C.start, large := ?_, rich := fun c => N ≤ degIn G C.U c,
            grow := ?_, pair := fun x y => x ∈ C.U ∧ N ≤ meet G C.A x y, lift := ?_, route := ?_ }⟩
  · obtain ⟨x,hx⟩ := C.alive
    have hm := many C hb hB hD hx ∅ (by simp)
    have hle : (partners C x ∅).card ≤ C.U.card := card_le_card (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1)
    apply Nat.le_of_mul_le_mul_left (c := 8*H) _ (by positivity)
    calc 8*H*N ≤ D := hD
         _ ≤ _ := hm.trans (Nat.mul_le_mul (by omega : 4*H ≤ 8*H) hle)
  · intro c hc; exact ⟨_,(degIn_card G C.U c) ▸ hc,fun _ h => mem_filter.mp h⟩
  · intro x y h
    refine ⟨_,(meet_card G C.A x y) ▸ h.2,?_⟩
    intro c hc; obtain ⟨hA,hx,hy⟩ := mem_filter.mp hc
    exact ⟨hx,hy,C.centers c hA (by rw [degIn_card]; exact card_pos.mpr ⟨x,mem_filter.mpr ⟨h.1,hx.symm⟩⟩)⟩
  · intro s hs u hu F hF
    let Z := popular C s u F
    have hz := popularSize C hH hb hB hD s hs u hu F hF.le
    obtain ⟨c,hc,hc'⟩ := starCenter C hd hD' hb' Z (filter_subset ..) hz F hF.le
    refine ⟨c,hc,Z.filter (G.Adj c),(degIn_card G Z c) ▸ hc',?_⟩
    intro y hy; obtain ⟨hy,hcy⟩ := mem_filter.mp hy
    obtain ⟨hy,hits⟩ := mem_filter.mp hy
    have hm {i} (hi : i ∈ fiber C u F y) := mem_sdiff.mp (mem_filter.mp hi).2
    obtain ⟨i,hi⟩ := card_pos.mp (hs.trans_le hits)
    exact ⟨hy,(hm hi).2,hcy.symm,_,hits,fun i hi => ⟨hu i,(mem_filter.mp (hm hi).1).2⟩⟩

end
end PP.PH
