import Submission.RSMajor

/-! # Isolating resonant frequencies by short differences -/
noncomputable section
namespace E773.GM
open Filter Finset

section
variable [Scale]

private def oftenPair (P : H → H → Prop) : Prop :=
  Often fun p => P (vz fun i => (p i).1) (vz fun i => (p i).2)

private theorem oftenPair_point {P : H → H → Prop} (h : oftenPair P) : ∃ c d, P c d := by
  obtain ⟨S,hS,hP⟩ := h
  have hpos : 0 < sz S := by
    refine (sz_nonneg S).lt_of_ne fun he => hS.1.not_tiny not_tiny_qH ?_
    rw [← he]; exact tiny_zero
  obtain ⟨p,hp⟩ := ev_ex.mp (show ∀ᶠ i in U, ∃ p, p ∈ S i from by
    filter_upwards [vlt.mp hpos] with i hi
    exact Finset.card_pos.mp (Nat.cast_pos.mp hi))
  exact ⟨_,_,hP p hp⟩

/-- Fix a short step while retaining a dense set of base points. -/
private theorem oftenPair_step (hs : ShortEdge) (b : Bool) {P : H → H → Prop}
    (h : oftenPair P) : ∃ t : ℕ → ℤ, Mild (vz t) ∧ vz t ≠ 0 ∧
      oftenPair fun c d => P c d ∧ if b then P (c + vz t) d else P c (d + vz t) := by
  obtain ⟨S,hS,hP⟩ := h
  obtain ⟨T,t,hT,ht,ht0,hpair⟩ := hs S hS b
  refine ⟨t,ht,ht0,T,hT,?_⟩
  intro p hp
  have he := (hpair.and hp).mono fun i hi => hi.1 (p i) hi.2
  refine ⟨hP p (he.mono fun _ hi => hi.1),?_⟩
  have hq := hP (fun i => p i + (if b then (t i,0) else (0,t i))) (he.mono fun _ hi => hi.2)
  cases b <;> simpa using hq

/-- Two horizontal steps and one vertical step suffice. Only six of the
resulting eight evaluations will be used. -/
private theorem shortGrid (hs : ShortEdge) {P : H → H → Prop} (h : oftenPair P) :
    ∃ (c d : H) (u v w : ℕ → ℤ),
      Mild (vz u) ∧ vz u ≠ 0 ∧ Mild (vz v) ∧ vz v ≠ 0 ∧ Mild (vz w) ∧ vz w ≠ 0 ∧
      P c d ∧ P (c + vz u) d ∧ P (c + vz v) d ∧ P (c + vz v + vz u) d ∧
      P c (d + vz w) ∧ P (c + vz u) (d + vz w) := by
  obtain ⟨u,hu,hu0,h₁⟩ := oftenPair_step hs true h
  obtain ⟨v,hv,hv0,h₂⟩ := oftenPair_step hs true h₁
  obtain ⟨w,hw,hw0,h₃⟩ := oftenPair_step hs false h₂
  obtain ⟨c,d,⟨⟨h00,h10⟩,h20,h30⟩,⟨h01,h11⟩,_⟩ := oftenPair_point h₃
  exact ⟨c,d,u,v,w,hu,hu0,hv,hv0,hw,hw0,h00,h10,h20,h30,h01,h11⟩

/-- Second differences in the first coordinate recover both pure coefficients;
a mixed difference recovers the cross coefficient. First differences suffice
for the last two forms. -/
private theorem isolateCoeffs (hs : ShortEdge) (A B C D E F G : H)
    (h : oftenPair fun c d =>
      Major 1200 2 (c^2*A + d^2*B) ∧ Major 1200 2 (d^2*A + c^2*B) ∧
      Major 1200 2 (2*c*d*C) ∧ Major 1200 1 (c*D - d*E) ∧ Major 1200 1 (d*F + c*G)) :
    Major 1200 2 A ∧ Major 1200 2 B ∧ Major 1200 2 C ∧
    Major 1200 1 D ∧ Major 1200 1 E ∧ Major 1200 1 F ∧ Major 1200 1 G := by
  obtain ⟨c,d,u,v,w,hu,hu0,hv,hv0,hw,hw0,h00,h10,h20,h30,h01,h11⟩ := shortGrid hs h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine Major.of_two (Major.of_mul (Major.of_mul ?_ hu hu0) hv hv0)
    convert (h30.1.sub h20.1).sub (h10.1.sub h00.1) using 1; ring
  · refine Major.of_two (Major.of_mul (Major.of_mul ?_ hu hu0) hv hv0)
    convert (h30.2.1.sub h20.2.1).sub (h10.2.1.sub h00.2.1) using 1; ring
  · refine Major.of_two (Major.of_mul (Major.of_mul ?_ hu hu0) hw hw0)
    convert (h11.2.2.1.sub h01.2.2.1).sub (h10.2.2.1.sub h00.2.2.1) using 1; ring
  · refine Major.of_mul ?_ hu hu0
    convert h10.2.2.2.1.sub h00.2.2.2.1 using 1; ring
  · refine Major.of_mul ?_ hw hw0
    convert h00.2.2.2.1.sub h01.2.2.2.1 using 1; ring
  · refine Major.of_mul ?_ hw hw0
    convert h01.2.2.2.2.sub h00.2.2.2.2 using 1; ring
  · refine Major.of_mul ?_ hu hu0
    convert h10.2.2.2.2.sub h00.2.2.2.2 using 1; ring

private theorem splitPair {k : ℕ} {x y : H} (hd : Major 1200 k (x - y))
    (hs : Major 1200 k (x + y)) : Major 1200 k x ∧ Major 1200 k y := by
  constructor
  · apply Major.of_two; convert hs.add hd using 1; ring
  · apply Major.of_two; convert hs.sub hd using 1; ring

end

/-- The five resonant forms on a dense set force both pairs to be active,
with carriers agreeing up to the same major arc precision. -/
theorem isolate [Scale] (hs : ShortEdge) : Isolate := by
  intro X Y h
  let x := val fun i => (X i).2.a
  let y := val fun i => (Y i).2.a
  let l := val fun i => (X i).1.b
  let m := val fun i => (Y i).1.b
  let n := val fun i => (X i).2.b
  let o := val fun i => (Y i).2.b
  obtain ⟨hA,hB,hC,hD,hE,hF,hG⟩ := isolateCoeffs hs
    (carrier X - carrier Y) (x - y) (carrier X + carrier Y - x - y)
    (l - m) (n + o) (l + m) (n - o) h
  -- The within-pair quadratic differences have difference B - A and sum -C.
  have hα : Major 1200 2 (x - carrier X) ∧ Major 1200 2 (y - carrier Y) := by
    apply splitPair
    · convert hB.sub hA using 1; ring
    · convert hC.neg using 1; ring
  obtain ⟨hl,hm⟩ := splitPair hD hF
  obtain ⟨hn,ho⟩ := splitPair hG hE
  exact ⟨⟨hα.1,hl,hn⟩, ⟨hα.2,hm,ho⟩, hA⟩

end E773.GM
