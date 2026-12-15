import Submission.Near.System

/-! A closed packet with a regular link is inconsistent with the boundary equations. -/
namespace Near508
noncomputable section
open Finset

variable {t : Face → V} {D : Face → Family} {n : Face → Chain} {a b c d e f : C}
  {U : Family} {m : Chain} {x : Face} {Z : Face → Prop}

/-- The six possibilities for a row of the link graph. -/
private def Two (u v w z : K) : Prop :=
  (u = 1 ∧ v = 1 ∧ w = 0 ∧ z = 0) ∨ (u = 1 ∧ v = 0 ∧ w = 1 ∧ z = 0) ∨
  (u = 1 ∧ v = 0 ∧ w = 0 ∧ z = 1) ∨ (u = 0 ∧ v = 1 ∧ w = 1 ∧ z = 0) ∨
  (u = 0 ∧ v = 1 ∧ w = 0 ∧ z = 1) ∨ (u = 0 ∧ v = 0 ∧ w = 1 ∧ z = 1)

private theorem two_of_count (u v w z : K)
    (h : (if u = 0 then 0 else 1 : ℕ) + ((if v = 0 then 0 else 1) +
      ((if w = 0 then 0 else 1) + (if z = 0 then 0 else 1))) = 2) : Two u v w z := by
  unfold Two
  revert u v w z
  decide

private theorem oneRow (hs : Six a b c d e f) (reg : Regular a m) :
    Two (m {a,b,c}) (m {a,b,d}) (m {a,b,e}) (m {a,b,f}) := by
  have he := hs.enum
  obtain ⟨hab,hac,had,hae,haf,hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef⟩ := hs
  have h := reg b hab.symm
  rw [card_filter, he] at h
  apply two_of_count
  simp [sum_insert, -sum_boole, hac.symm, had.symm, hae.symm, haf.symm,
    hbc.symm, hbd.symm, hbe.symm, hbf.symm, *] at h
  exact h

private theorem fiveRows (hs : Six a b c d e f) (reg : Regular a m) :
    Two (m {a,b,c}) (m {a,b,d}) (m {a,b,e}) (m {a,b,f}) ∧
    Two (m {a,b,c}) (m {a,c,d}) (m {a,c,e}) (m {a,c,f}) ∧
    Two (m {a,b,d}) (m {a,c,d}) (m {a,d,e}) (m {a,d,f}) ∧
    Two (m {a,b,e}) (m {a,c,e}) (m {a,d,e}) (m {a,e,f}) ∧
    Two (m {a,b,f}) (m {a,c,f}) (m {a,d,f}) (m {a,e,f}) := by
  refine ⟨oneRow hs reg, ?_, ?_, ?_, ?_⟩
  · rw [trFlip a b c]
    apply oneRow _ reg
    unfold Six at *; grind
  · rw [trFlip a b d, trFlip a c d]
    apply oneRow _ reg
    unfold Six at *; grind
  · rw [trFlip a b e, trFlip a c e, trFlip a d e]
    apply oneRow _ reg
    unfold Six at *; grind
  · rw [trFlip a b f, trFlip a c f, trFlip a d f, trFlip a e f]
    apply oneRow _ reg
    unfold Six at *; grind

private theorem twoOrders (hs : Six a b c d e f) (reg : Regular a m)
    (bc : m {a,b,c} ≠ 0) (bf : m {a,b,f} ≠ 0) :
    (m {a,c,d} ≠ 0 ∧ m {a,d,e} ≠ 0 ∧ m {a,e,f} ≠ 0) ∨
    (m {a,c,e} ≠ 0 ∧ m {a,d,e} ≠ 0 ∧ m {a,d,f} ≠ 0) := by
  obtain ⟨rb,rc,rd,re,rf⟩ := fiveRows hs reg
  unfold Two at rb rc rd re rf
  grind

private theorem ordering (h : Regular a m) :
    ∃ b c d e f, Six a b c d e f ∧ m {a,b,c} ≠ 0 ∧ m {a,c,d} ≠ 0 ∧ m {a,d,e} ≠ 0 ∧
      m {a,e,f} ≠ 0 ∧ m {a,b,f} ≠ 0 := by
  obtain ⟨b,hba⟩ := exists_ne a
  obtain ⟨c,f,hcf,hrow⟩ := card_eq_two.mp (h b hba)
  have hc := mem_filter.mp (hrow.symm ▸ (show c ∈ ({c,f} : V) by simp) :
    c ∈ univ.filter fun i : C => i ≠ a ∧ i ≠ b ∧ m {a,b,i} ≠ 0)
  have hf := mem_filter.mp (hrow.symm ▸ (show f ∈ ({c,f} : V) by simp) :
    f ∈ univ.filter fun i : C => i ≠ a ∧ i ≠ b ∧ m {a,b,i} ≠ 0)
  obtain ⟨_,hca,hcb,hbc⟩ := hc
  obtain ⟨_,hfa,hfb,hbf⟩ := hf
  have hrem : (({a,b,c,f} : V)ᶜ).card = 2 := by
    simp [card_compl, C, hba.symm, hca.symm, hcb.symm, hfa.symm, hfb.symm, hcf]
  obtain ⟨d,e,hde,rest⟩ := card_eq_two.mp hrem
  have hd : d ∈ ({a,b,c,f} : V)ᶜ := by rw [rest]; simp
  have he : e ∈ ({a,b,c,f} : V)ᶜ := by rw [rest]; simp
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hd he
  have hs : Six a b c d e f := by unfold Six; grind
  rcases twoOrders hs h hbc hbf with ⟨hcd,hm,hef⟩ | ⟨hce,hm,hdf⟩
  · exact ⟨b,c,d,e,f,hs,hbc,hcd,hm,hef,hbf⟩
  · rw [trFlip a d e] at hm
    exact ⟨b,c,e,d,f,by unfold Six; grind,hbc,hce,hm,hdf,hbf⟩

/-- With the three diagonals `ce`, `cf`, `df` excluded, only one cycle remains.
We record its linear identities, valid also for sums of these cycles. -/
private structure Pattern (m : Chain) (a b c d e f : C) : Prop where
  cd : m {a,c,d} = m {a,b,c}
  de : m {a,d,e} = m {a,b,c}
  ef : m {a,e,f} = m {a,b,c}
  bd : m {a,b,d} = 0

private theorem regular_pattern (hs : Six a b c d e f) (h : Regular a m)
    (ce : m {a,c,e} = 0) (cf : m {a,c,f} = 0) (df : m {a,d,f} = 0) :
    Pattern m a b c d e f := by
  obtain ⟨rb,rc,rd,_,rf⟩ := fiveRows hs h
  unfold Two at rb rc rd rf
  constructor <;> grind

private theorem inactive_pattern (hs : Six a b c d e f) (h : ¬ Active a m) :
    Pattern m a b c d e f := by
  unfold Active at h
  push Not at h
  obtain ⟨hab,hac,had,hae,haf,hbc,hbd,_,_,hcd,_,_,hde,_,hef⟩ := hs
  constructor <;> simp only [h b c hab.symm hac.symm hbc.symm,
    h b d hab.symm had.symm hbd.symm, h c d hac.symm had.symm hcd.symm,
    h d e had.symm hae.symm hde.symm, h e f hae.symm haf.symm hef.symm]

/-- Absence from a neighborhood forces zero in every one of its packets. -/
private def Missing (t : Face → V) (A : Family) (T : V) : Prop :=
  ∀ W : Family, W ⊆ A → tally t W T = 0

private theorem missing (s : System t D n Z) (zx : Z x) (hx : (t x).card = 3) (sub : U ⊆ D x)
    (hs : Six a b c d e f) (hit : tally t U {a,b,c} ≠ 0) : Missing t (D x) {d,e,f} := by
  intro W hw
  by_contra hit'
  obtain ⟨y,hy,ty⟩ := tally_hit hit
  obtain ⟨z,hz,tz⟩ := tally_hit hit'
  apply s.meet x zx hx y (sub hy) z (hw hz)
  rw [ty,tz]
  obtain ⟨_,_,had,hae,haf,_,hbd,hbe,hbf,hcd,hce,hcf,_,_,_⟩ := hs
  apply Disjoint.symm
  simp [*]

private theorem forced (s : System t D n Z)
    (r : ∀ {a : C} {U : Family}, Good t n a U → Active a (tally t U) → Regular a (tally t U))
    (zx : Z x) (hx : (t x).card = 3) (ha : a ∈ t x) (hs : Six a b c d e f)
    (ce : Missing t (D x) {a,c,e}) (cf : Missing t (D x) {a,c,f})
    (df : Missing t (D x) {a,d,f}) : Pattern (n x) a b c d e f := by
  obtain ⟨L,hL,eq⟩ := s.packets x zx hx a ha
  have pat : ∀ W ∈ L, Pattern (tally t W) a b c d e f := by
    intro W hw
    obtain ⟨sub,g⟩ := hL W hw
    by_cases h : Active a (tally t W)
    · exact regular_pattern hs (r g h) (ce W sub) (cf W sub) (df W sub)
    · exact inactive_pattern hs h
  constructor
  · rw [eq _ (by simp), eq {a,b,c} (by simp)]
    exact sum_congr rfl fun W hw => (pat W hw).cd
  · rw [eq _ (by simp), eq {a,b,c} (by simp)]
    exact sum_congr rfl fun W hw => (pat W hw).de
  · rw [eq _ (by simp), eq {a,b,c} (by simp)]
    exact sum_congr rfl fun W hw => (pat W hw).ef
  · rw [eq _ (by simp)]
    exact sum_eq_zero fun W hw => (pat W hw).bd

private theorem trCycle (a b c : C) : ({a,b,c} : V) = {b,c,a} := by
  rw [trPerm a b c, trFlip b a c]

private theorem outside_bd (hs : Six a b c d e f) (h : Circ {a,b,c} m) :
    m {a,e,f} + (m {b,e,f} + (m {c,e,f} + m {d,e,f})) = 1 := by
  have he := hs.enum
  obtain ⟨hab,hac,had,hae,haf,hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef⟩ := hs
  have eq := h e f hef
  rw [if_pos (by simp [hae.symm, hbe.symm, hce.symm, haf.symm, hbf.symm, hcf.symm]),
    bd, he] at eq
  simp [sum_insert, *] at eq
  rw [trCycle a e f, trCycle b e f, trCycle c e f, trCycle d e f]
  exact eq

/-- At a face `abc`, the cycles permitted at `b` and `c` are unique. A nonzero
`abc` would now force the cycle at `a` as well, contrary to the `de` boundary.
The three outside boundaries then give the triangle on `d,e,f` in the link at `a`. -/
private theorem face_values (s : System t D n Z)
    (r : ∀ {a : C} {U : Family}, Good t n a U → Active a (tally t U) → Regular a (tally t U))
    (zx : Z x) (sub : U ⊆ D x) (tx : t x = {a,b,c}) (hs : Six a b c d e f)
    (bc : tally t U {a,b,c} ≠ 0) (cd : tally t U {a,c,d} ≠ 0)
    (de : tally t U {a,d,e} ≠ 0) (ef : tally t U {a,e,f} ≠ 0)
    (bf : tally t U {a,b,f} ≠ 0) :
    n x {a,c,e} = 0 ∧ n x {a,d,f} = 1 ∧ n x {a,d,e} = 1 ∧ n x {a,e,f} = 1 := by
  have hx : (t x).card = 3 := by
    rw [tx]
    obtain ⟨hab,hac,_,_,_,hbc,_⟩ := hs
    simp [card_insert_of_notMem, hab, hac, hbc]
  have circ := s.circ x zx hx
  rw [tx] at circ
  have count := s.count x zx hx
  have absent : ∀ {T : V}, Missing t (D x) T → n x T = 0 := by
    intro T hm
    rw [count]
    exact hm _ (fun _ h => h)
  have dist := hs
  unfold Six at dist
  have mdef : Missing t (D x) {d,e,f} := missing s zx hx sub (by unfold Six; grind) bc
  have mbef : Missing t (D x) {b,e,f} := missing s zx hx sub (by unfold Six; grind) cd
  have mbcf : Missing t (D x) {b,c,f} := missing s zx hx sub (by unfold Six; grind) de
  have mbcd : Missing t (D x) {b,c,d} := missing s zx hx sub (by unfold Six; grind) ef
  have mcde : Missing t (D x) {c,d,e} := missing s zx hx sub (by unfold Six; grind) bf
  have pb : Pattern (n x) b a c e d f := forced s r zx hx (by simp [tx])
    (by unfold Six; grind) mbcd mbcf mbef
  have pc : Pattern (n x) c a b e f d := forced s r zx hx (by simp [tx])
    (by unfold Six; grind) (by rwa [trPerm c b f]) (by rwa [trPerm c b d]) (by rwa [trFlip c e d])
  refine ⟨by rw [trPerm a c e]; exact pc.bd, ?_⟩
  have eqDE := outside_bd (show Six a b c f d e by unfold Six; grind) circ
  rw [trFlip b d e, pb.de, trPerm b a c, absent mcde, trCycle f d e,
    absent mdef, add_zero, add_zero] at eqDE
  have zero : n x {a,b,c} = 0 := by
    by_contra hne
    have bce : tally t (D x) {b,c,e} ≠ 0 := by rw [← count, pb.cd, trPerm b a c]; exact hne
    have bed : tally t (D x) {b,e,d} ≠ 0 := by rw [← count, pb.de, trPerm b a c]; exact hne
    have bdf : tally t (D x) {b,d,f} ≠ 0 := by rw [← count, pb.ef, trPerm b a c]; exact hne
    have refl : D x ⊆ D x := fun _ h => h
    have pa := forced s r zx hx (by simp [tx]) hs
      (missing s zx hx refl (by unfold Six; grind) bdf)
      (missing s zx hx refl (by unfold Six; grind) bed)
      (missing s zx hx refl (by unfold Six; grind) bce)
    rw [pa.de, twice] at eqDE
    exact zero_ne_one eqDE
  rw [zero, add_zero] at eqDE
  have eqDF := outside_bd (show Six a b c e d f by unfold Six; grind) circ
  rw [pb.ef, trPerm b a c, trFlip c d f, pc.ef, trCycle c a b, zero, trPerm e d f,
    absent mdef, add_zero, add_zero, add_zero] at eqDF
  have eqEF := outside_bd hs circ
  rw [absent mbef, pc.de, trCycle c a b, zero, absent mdef, add_zero, add_zero, add_zero] at eqEF
  exact ⟨eqDF, eqDE, eqEF⟩

theorem noSystem {t : Face → V} {D : Face → Family} {n : Face → Chain}
    {Z : Face → Prop} (s : System t D n Z)
    (r : ∀ {a : C} {U : Family}, Good t n a U → Active a (tally t U) → Regular a (tally t U))
    {a : C} {U : Family} (g : Good t n a U) (h : Regular a (tally t U))
    (close : ∀ x ∈ U, U ⊆ D x) (inside : ∀ x ∈ U, Z x) : False := by
  obtain ⟨b,c,d,e,f,hs,bc,cd,de,ef,bf⟩ := ordering h
  obtain ⟨x,hx,tx⟩ := tally_hit bc
  obtain ⟨y,hy,ty⟩ := tally_hit bf
  have hx0 := (face_values s r (inside x hx) (close x hx) tx hs bc cd de ef bf).1
  have rev : Six a b f e d c := by unfold Six at hs ⊢; grind
  have hy1 := (face_values s r (inside y hy) (close y hy) ty rev bf
    (by rwa [trFlip a f e]) (by rwa [trFlip a e d]) (by rwa [trFlip a d c]) bc).2.1
  rw [trFlip a e c] at hy1
  have same : n x {a,c,e} = n y {a,c,e} := by
    simpa [cut] using congrFun (g.same x hx y hy) ({a,c,e} : V)
  rw [hx0,hy1] at same
  exact zero_ne_one same

end
end Near508
