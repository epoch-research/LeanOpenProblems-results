import Submission.WedgeCount

/-! Dense root selection. At each stage, count extensions of the *remaining stars*,
allowing the already used port addresses to depend on the candidate. -/
namespace E713.Wedge
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X : Type*}

structure Fan (R : Finset (Edge X)) (Z : Edge X → Edge X → Finset X) (p : ℕ) where
  root : Fin p ↪ Edge X
  inside : ∀ i, root i ∈ R
  Q : Finset (Edge X)
  sub : Q ⊆ R
  port : Q → Fin p ↪ X
  valid : ∀ c i, port c i ∈ Z c.val (root i)

def choices (R : Finset (Edge X)) (Z : Edge X → Edge X → Finset X) (c : Edge X) (U : Finset (Edge X)) (W : Finset X) :=
  R.filter fun r => r ∉ U ∧ ((Z c r) \ W).Nonempty

private theorem grow {R : Finset (Edge X)} {Z : Edge X → Edge X → Finset X} {p d} (hR : R.Nonempty)
    (C : Finset (Edge X)) (hne : C.Nonempty) (hC : C ⊆ R)
    (hh : ∀ c ∈ C, ∀ U W, U.card < p → W.card < p → R.card ≤ d*(choices R Z c U W).card) :
    ∃ H : Fan R Z p, C.card ≤ d^p * H.Q.card := by
  suffices ∀ j ≤ p, ∃ H : Fan R Z j, H.Q ⊆ C ∧ C.card ≤ d^j * H.Q.card from
    let ⟨H,_,h⟩ := this p le_rfl; ⟨H,h⟩
  intro j; induction j with
  | zero => intro _; exact ⟨⟨.ofIsEmpty,(fun i => Fin.elim0 i),C,hC,fun _ => .ofIsEmpty,fun _ i => Fin.elim0 i⟩,Subset.rfl,by simp⟩
  | succ j ih =>
    intro hle; obtain ⟨H,hsub,hnum⟩ := ih (by omega)
    let U := univ.map H.root
    let W (c : Edge X) := if h : c ∈ H.Q then univ.map (H.port ⟨c,h⟩) else ∅
    let ok (c r : Edge X) := r ∉ U ∧ ((Z c r) \ W c).Nonempty
    obtain ⟨r,hr,hpop⟩ := popular (d := d) (R := ok) (A := H.Q) hR (fun c hc => by
      apply (hh c (hsub hc) U (W c)
        (by simpa [U] using (show j < p by omega)) (by simpa [W,hc] using (show j < p by omega))).trans_eq
      congr 2; ext; simp [choices,ok])
    let Q := H.Q.filter (ok · r)
    have hpop' : H.Q.card ≤ d*Q.card := hpop.trans_eq (by congr 2; ext; simp [Q])
    by_cases hq : Q.Nonempty
    · obtain ⟨c,hc⟩ := hq
      have nr : r ∉ Set.range H.root := by simpa [U] using (mem_filter.mp hc).2.1
      let root : Fin (j+1) ↪ Edge X := ⟨Fin.cons r H.root,Fin.cons_injective_of_injective nr H.root.injective⟩
      have hs (c : Q) := (mem_filter.mp c.prop).1
      have ex (c : Q) := (mem_filter.mp c.prop).2.2
      let z (c : Q) := (ex c).choose
      have hz (c : Q) := mem_sdiff.mp (ex c).choose_spec
      have fresh (c : Q) : z c ∉ Set.range (H.port ⟨c.val,hs c⟩) := by simpa [z,W,hs c] using (hz c).2
      let port (c : Q) : Fin (j+1) ↪ X := ⟨Fin.cons (z c) (H.port ⟨c.val,hs c⟩),Fin.cons_injective_of_injective (fresh c) (H.port _).injective⟩
      refine ⟨⟨root,Fin.cases hr H.inside,Q,fun _ h => H.sub (mem_filter.mp h).1,port,fun c => Fin.cases (hz c).1 (H.valid _)⟩,
        fun _ h => hsub (mem_filter.mp h).1,?_⟩
      change _ ≤ d^(j+1)*Q.card; simpa [pow_succ,mul_assoc] using hnum.trans (Nat.mul_le_mul_left (d^j) hpop')
    · rw [not_nonempty_iff_eq_empty.mp hq] at hpop'
      simp only [card_empty,mul_zero,Nat.le_zero] at hpop'
      simp [hpop'] at hnum
      exact False.elim (hne.ne_empty hnum)

def starFactor (B d p : ℕ) := (2*(B*d)) * ((4*(B*d)*B)^p)

/-- In a dense intersection graph, discard low-degree candidates and grow clean stars.
`loss` bounds the roots that stop being usable after previous assignments. -/
theorem denseFan {R : Finset (Edge X)} {Z : Edge X → Edge X → Finset X} {p s B d loss : ℕ}
    (hs : 0 < s) (hB : 0 < B) (size : R.card ≤ B*s) (mass : s^2 ≤ d * pairCount R Z)
    (budget : (4*(B*d))*loss ≤ s)
    (flex : ∀ c ∈ R, ∀ U W, U.card < p → W.card < p →
      (neighbors R Z c).card ≤ (choices R Z c U W).card + loss) :
    ∃ H : Fan R Z p, s ≤ starFactor B d p * H.Q.card := by
  let b := 2*(B*d)
  let C := R.filter fun c => s ≤ b*(neighbors R Z c).card
  have hp := prune (A := R) (w := fun c => (neighbors R Z c).card) (m := B*s^2) (d := B*d) (D := B*s) (T := s)
    (by nlinarith only [Nat.mul_le_mul_right s size]) (fun _ _ => (card_filter_le ..).trans size)
    (by simpa [pairCount,mul_assoc] using Nat.mul_le_mul_left B mass)
  change B*s^2 ≤ b * (C.card*(B*s)) at hp
  have hC : s ≤ b*C.card := Nat.le_of_mul_le_mul_left (c := B*s) (by nlinarith only [hp]) (by positivity)
  have hc : C.Nonempty := card_pos.mp (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hC; omega)
  have hh (c) (hc' : c ∈ C) (U W) (hu : U.card < p) (hw : W.card < p) : R.card ≤ (4*(B*d)*B)*(choices R Z c U W).card := by
    have hc₁ := (mem_filter.mp hc').2
    have hc₂ := flex c (mem_filter.mp hc').1 U W hu hw
    have hb : s ≤ (2*b)*(choices R Z c U W).card := by
      dsimp [b] at *; nlinarith only [hc₁,Nat.mul_le_mul_left (4*(B*d)) hc₂,budget]
    dsimp [b] at hb; nlinarith only [size,Nat.mul_le_mul_left B hb]
  obtain ⟨H,hH⟩ := grow (hR := hc.mono (filter_subset ..)) C hc (filter_subset ..) hh
  refine ⟨H,?_⟩; simpa [starFactor,b,mul_assoc] using hC.trans (Nat.mul_le_mul_left b hH)

variable [Fintype X] {G : SimpleGraph X} {P : Edge X → X → Prop} {a m : ℕ} (A : Pool G P a m)

/-- Each previously used colour at a candidate forbids at most `C*m` choices of the next root. -/
theorem Pool.lightFan {p C d} (hm : 0 < m) (size : Fintype.card X ≤ m^2) (hd : ∀ x, (nb G x).card ≤ C*m)
    (mass : (m^2)^2 ≤ d * pairCount A.F (shared G P)) (large : 4*d*(p+p*(C*m)) ≤ m^2) :
    ∃ H : Fan A.F (shared G P) p, m^2 ≤ starFactor 1 d p * H.Q.card := by
  apply denseFan (B := 1) (loss := p+p*(C*m)) (by positivity) (by decide) (by simpa using A.size.trans size) mass (by simpa using large)
  intro c _ U W hU hW
  let bad := U ∪ hits A.F (ports G P) W
  have hbad : bad.card ≤ p+p*(C*m) := (card_union_le ..).trans (Nat.add_le_add hU.le
    ((card_hits fun x _ => (A.multiplicity x).trans (hd x)).trans (Nat.mul_le_mul_right _ hW.le)))
  have hsub : neighbors A.F (shared G P) c \ bad ⊆ choices A.F (shared G P) c U W := by
    intro g hg; obtain ⟨h,n⟩ := mem_sdiff.mp hg; obtain ⟨hf,z,hz⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hf,fun e => n (mem_union_left _ e),z,mem_sdiff.mpr ⟨hz,?_⟩⟩
    intro hw; exact n (mem_union_right _ (mem_hits.mpr ⟨hf,z,hw,(shared_spec hz).2.2⟩))
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (card_le_card hsub) hbad)

end
end E713.Wedge
