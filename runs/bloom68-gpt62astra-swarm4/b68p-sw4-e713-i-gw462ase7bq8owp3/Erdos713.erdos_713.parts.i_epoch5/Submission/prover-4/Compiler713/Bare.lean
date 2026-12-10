import Submission.Compiler713.Template

/-! # A guard-free capacity-28 bare split-Fano compiler
The finite fold proof is a 44-leaf equality decision tree on the seven actual
logical point images, with every contradiction an application of line
uniqueness and active-bundle separation. No trust in code generation, SAT
oracle, native reduction, or prior classification of projected folds. -/

namespace Compiler713.Bare
open SimpleGraph
open scoped Classical

inductive Point where
  | A | B | C | D | P | Q | R
  deriving DecidableEq

instance : Fintype Point where
  elems := {.A, .B, .C, .D, .P, .Q, .R}
  complete := by intro x; cases x <;> simp

inductive Line where
  | abp | cdp | acq | bdq | adr | bcr | pq | pr
  deriving DecidableEq

instance : Fintype Line where
  elems := {.abp, .cdp, .acq, .bdq, .adr, .bcr, .pq, .pr}
  complete := by intro x; cases x <;> simp

inductive Port where
  | abpA | abpB | abpP | cdpC | cdpD | cdpP | acqA | acqC | acqQ | bdqB | bdqD | bdqQ | adrA | adrD | adrR | bcrB | bcrC | bcrR | pqP | pqQ | prP | prR
  deriving DecidableEq

instance : Fintype Port where
  elems := {.abpA, .abpB, .abpP, .cdpC, .cdpD, .cdpP, .acqA, .acqC, .acqQ, .bdqB, .bdqD, .bdqQ, .adrA, .adrD, .adrR, .bcrB, .bcrC, .bcrR, .pqP, .pqQ, .prP, .prR}
  complete := by intro x; cases x <;> simp

def group : Port → Point
  | .abpA => .A
  | .abpB => .B
  | .abpP => .P
  | .cdpC => .C
  | .cdpD => .D
  | .cdpP => .P
  | .acqA => .A
  | .acqC => .C
  | .acqQ => .Q
  | .bdqB => .B
  | .bdqD => .D
  | .bdqQ => .Q
  | .adrA => .A
  | .adrD => .D
  | .adrR => .R
  | .bcrB => .B
  | .bcrC => .C
  | .bcrR => .R
  | .pqP => .P
  | .pqQ => .Q
  | .prP => .P
  | .prR => .R
def carrier : Port → Option Line
  | .abpA | .abpB | .abpP => some .abp
  | .cdpC | .cdpD | .cdpP => some .cdp
  | .acqA | .acqC | .acqQ => some .acq
  | .bdqB | .bdqD | .bdqQ => some .bdq
  | .adrA | .adrD | .adrR => some .adr
  | .bcrB | .bcrC | .bcrR => some .bcr
  | .pqP | .pqQ => some .pq
  | .prP | .prR => some .pr
def a : Line → Port
  | .abp => .abpA
  | .cdp => .cdpC
  | .acq => .acqA
  | .bdq => .bdqD
  | .adr => .adrD
  | .bcr => .bcrB
  | .pq => .pqP
  | .pr => .prP
def b : Line → Port
  | .abp => .abpB
  | .cdp => .cdpP
  | .acq => .acqC
  | .bdq => .bdqQ
  | .adr => .adrR
  | .bcr => .bcrR
  | .pq => .pqQ
  | .pr => .prR

def H : Template Point Line Port where
  group := group
  carrier := carrier
  a := a
  b := b
  ca := by decide
  cb := by decide
  distinct := by decide

abbrev S := graph H 14 57

theorem W : Fintype.card Point + Fintype.card Port = 29 := by decide

theorem bipartite : S.IsBipartite := Compiler713.bipartite H

variable {X : Type*} {J : X → X → Prop}

private theorem clash (lin : Linear J) (s : Shadow H J) (j k : Line) (z w z' w' : Port)
    (cz : carrier z=some j) (cw : carrier w=some j)
    (cz' : carrier z'=some k) (cw' : carrier w'=some k) (hk : j≠k)
    (hj : s.p (group (a j)) ≠ s.p (group (b j))) (hk' : s.p (group (a k)) ≠ s.p (group (b k)))
    (hzw : s.p (group z) ≠ s.p (group w))
    (hz : s.p (group z) = s.p (group z')) (hw : s.p (group w) = s.p (group w')) : False := by
  apply s.separate hk hj hk'
  apply lin hzw (s.inc cz) (s.inc cw)
  · rw [hz]; exact s.inc cz'
  · rw [hw]; exact s.inc cw'

/-- Every nonconstant projected shadow in a linear geometry has discrete
logical point partition. No additional guard vertices. -/
theorem point_injective (lin : Linear J) (s : Shadow H J) : Function.Injective s.p := by
  let x := s.p
  change Function.Injective x

  have c0 (h0 : x .B = x .C) (h1 : x .A ≠ x .B) (h2 : x .A ≠ x .C) : False := by
    exact clash lin s .abp .acq .abpA .abpB .acqA .acqC rfl rfl rfl rfl (by decide) h1 h2 h1 rfl h0
  have c1 (h0 : x .C = x .Q) (h1 : x .C ≠ x .P) (h2 : x .P ≠ x .Q) : False := by
    exact clash lin s .cdp .pq .cdpC .cdpP .pqQ .pqP rfl rfl rfl rfl (by decide) h1 h2 h1 h0 rfl
  have c2 (h0 : x .Q = x .R) (h1 : x .D ≠ x .Q) (h2 : x .D ≠ x .R) : False := by
    exact clash lin s .bdq .adr .bdqD .bdqQ .adrD .adrR rfl rfl rfl rfl (by decide) h1 h2 h1 rfl h0
  have c3 (h0 : x .C = x .R) (h1 : x .C ≠ x .P) (h2 : x .P ≠ x .R) : False := by
    exact clash lin s .cdp .pr .cdpC .cdpP .prR .prP rfl rfl rfl rfl (by decide) h1 h2 h1 h0 rfl
  have c4 (h0 : x .C = x .P) (h1 : x .A ≠ x .B) (h2 : x .B ≠ x .P) (h3 : x .B ≠ x .R) : False := by
    exact clash lin s .abp .bcr .abpB .abpP .bcrB .bcrC rfl rfl rfl rfl (by decide) h1 h3 h2 rfl h0.symm
  have c5 (h0 : x .B = x .R) (h1 : x .A ≠ x .B) (h2 : x .B ≠ x .P) (h3 : x .P ≠ x .R) : False := by
    exact clash lin s .abp .pr .abpB .abpP .prR .prP rfl rfl rfl rfl (by decide) h1 h3 h2 h0 rfl
  have c6 (h0 : x .A = x .B) (h1 : x .A ≠ x .C) (h2 : x .B ≠ x .R) : False := by
    exact clash lin s .acq .bcr .acqA .acqC .bcrB .bcrC rfl rfl rfl rfl (by decide) h1 h2 h1 h0 rfl
  have c7 (h0 : x .B = x .P) (h1 : x .B ≠ x .R) (h2 : x .P ≠ x .R) : False := by
    exact clash lin s .bcr .pr .bcrB .bcrR .prP .prR rfl rfl rfl rfl (by decide) h1 h2 h1 h0 rfl
  have c8 (h0 : x .P = x .R) (h1 : x .C ≠ x .P) (h2 : x .D ≠ x .P) (h3 : x .D ≠ x .R) : False := by
    exact clash lin s .cdp .adr .cdpD .cdpP .adrD .adrR rfl rfl rfl rfl (by decide) h1 h3 h2 rfl h0
  have c9 (h0 : x .D = x .R) (h1 : x .B ≠ x .R) (h2 : x .C ≠ x .D) (h3 : x .C ≠ x .P) : False := by
    exact clash lin s .cdp .bcr .cdpC .cdpD .bcrC .bcrR rfl rfl rfl rfl (by decide) h3 h1 h2 rfl h0
  have c10 (h0 : x .A = x .C) (h1 : x .A ≠ x .R) (h2 : x .B ≠ x .R) (h3 : x .D ≠ x .R) : False := by
    exact clash lin s .adr .bcr .adrA .adrR .bcrC .bcrR rfl rfl rfl rfl (by decide) h3 h2 h1 h0 rfl
  have c11 (h0 : x .P = x .Q) (h1 : x .A ≠ x .C) (h2 : x .C ≠ x .P) : False := by
    exact clash lin s .cdp .acq .cdpC .cdpP .acqC .acqQ rfl rfl rfl rfl (by decide) h2 h1 h2 rfl h0
  have c12 (h0 : x .D = x .P) (h1 : x .D ≠ x .Q) (h2 : x .P ≠ x .Q) : False := by
    exact clash lin s .bdq .pq .bdqD .bdqQ .pqP .pqQ rfl rfl rfl rfl (by decide) h1 h2 h1 h0 rfl
  have c13 (h0 : x .B = x .Q) (h1 : x .A ≠ x .B) (h2 : x .A ≠ x .C) : False := by
    exact clash lin s .abp .acq .abpA .abpB .acqA .acqQ rfl rfl rfl rfl (by decide) h1 h2 h1 rfl h0
  have c14 (h0 : x .A = x .B) (h1 : x .A ≠ x .C) (h2 : x .A ≠ x .Q) (h3 : x .D ≠ x .Q) : False := by
    exact clash lin s .acq .bdq .acqA .acqQ .bdqB .bdqQ rfl rfl rfl rfl (by decide) h1 h3 h2 h0 rfl
  have c15 (h0 : x .D = x .Q) (h1 : x .A ≠ x .C) (h2 : x .C ≠ x .D) (h3 : x .C ≠ x .P) : False := by
    exact clash lin s .cdp .acq .cdpC .cdpD .acqC .acqQ rfl rfl rfl rfl (by decide) h3 h1 h2 rfl h0
  have c16 (h0 : x .C = x .D) (h1 : x .A ≠ x .C) (h2 : x .D ≠ x .R) : False := by
    exact clash lin s .acq .adr .acqA .acqC .adrA .adrD rfl rfl rfl rfl (by decide) h1 h2 h1 rfl h0
  have c17 (h0 : x .B = x .D) (h1 : x .A ≠ x .B) (h2 : x .B ≠ x .P) (h3 : x .C ≠ x .P) : False := by
    exact clash lin s .abp .cdp .abpB .abpP .cdpD .cdpP rfl rfl rfl rfl (by decide) h1 h3 h2 h0 rfl
  have c18 (h0 : x .C = x .P) (h1 : x .A ≠ x .C) (h2 : x .C ≠ x .Q) (h3 : x .P ≠ x .Q) : False := by
    exact clash lin s .acq .pq .acqC .acqQ .pqP .pqQ rfl rfl rfl rfl (by decide) h1 h3 h2 h0 rfl
  have c19 (h0 : x .A = x .C) (h1 : x .B = x .D) (h2 : x .A ≠ x .B) (h3 : x .C ≠ x .P) : False := by
    exact clash lin s .abp .cdp .abpA .abpB .cdpC .cdpD rfl rfl rfl rfl (by decide) h2 h3 h2 h0 h1
  have c20 (h0 : x .A = x .D) (h1 : x .A ≠ x .B) (h2 : x .A ≠ x .P) (h3 : x .C ≠ x .P) : False := by
    exact clash lin s .abp .cdp .abpA .abpP .cdpD .cdpP rfl rfl rfl rfl (by decide) h1 h3 h2 h0 rfl
  have c21 (h0 : x .A = x .Q) (h1 : x .A ≠ x .B) (h2 : x .D ≠ x .Q) : False := by
    exact clash lin s .abp .bdq .abpA .abpB .bdqQ .bdqB rfl rfl rfl rfl (by decide) h1 h2 h1 h0 rfl
  have c22 (h0 : x .A = x .R) (h1 : x .A ≠ x .B) (h2 : x .B ≠ x .R) : False := by
    exact clash lin s .abp .bcr .abpA .abpB .bcrR .bcrB rfl rfl rfl rfl (by decide) h1 h2 h1 h0 rfl
  have c23 (h0 : x .A = x .P) (h1 : x .A ≠ x .C) (h2 : x .C ≠ x .P) : False := by
    exact clash lin s .cdp .acq .cdpC .cdpP .acqC .acqA rfl rfl rfl rfl (by decide) h2 h1 h2 rfl h0.symm
  have c24 (h0 : x .A = x .B) (h1 : x .B ≠ x .D) (h2 : x .D ≠ x .Q) (h3 : x .D ≠ x .R) : False := by
    exact clash lin s .bdq .adr .bdqB .bdqD .adrA .adrD rfl rfl rfl rfl (by decide) h2 h3 h1 h0.symm rfl
  have c25 (h0 : x .A = x .P) (h1 : x .D = x .Q) (h2 : x .A ≠ x .D) (h3 : x .D ≠ x .R) (h4 : x .P ≠ x .Q) : False := by
    exact clash lin s .adr .pq .adrA .adrD .pqP .pqQ rfl rfl rfl rfl (by decide) h3 h4 h2 h0 h1
  by_cases q3 : x .A = x .P
  · by_cases q1 : x .A = x .C
    · by_cases q0 : x .A = x .B
      · by_cases q5 : x .A = x .R
        · by_cases q2 : x .A = x .D
          · by_cases q4 : x .A = x .Q
            · apply False.elim; apply s.nonconstant; refine ⟨x .A, ?_⟩
              change ∀ i, x i = x .A; intro i; cases i <;> grind only
            · exact (c12 (by grind only) (by grind only) (by grind only)).elim
          · by_cases q16 : x .D = x .Q
            · exact (c25 (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)).elim
            · exact (c24 (by grind only) (by grind only) (by grind only) (by grind only)).elim
        · exact (c7 (by grind only) (by grind only) (by grind only)).elim
      · by_cases q10 : x .B = x .R
        · exact (c5 (by grind only) (by grind only) (by grind only) (by grind only)).elim
        · exact (c4 (by grind only) (by grind only) (by grind only) (by grind only)).elim
    · exact (c23 (by grind only) (by grind only) (by grind only)).elim
  · by_cases q12 : x .C = x .P
    · by_cases q6 : x .B = x .C
      · exact (c0 (by grind only) (by grind only) (by grind only)).elim
      · by_cases q13 : x .C = x .Q
        · by_cases q0 : x .A = x .B
          · by_cases q5 : x .A = x .R
            · by_cases q11 : x .C = x .D
              · exact (c16 (by grind only) (by grind only) (by grind only)).elim
              · exact (c14 (by grind only) (by grind only) (by grind only) (by grind only)).elim
            · exact (c6 (by grind only) (by grind only) (by grind only)).elim
          · by_cases q10 : x .B = x .R
            · exact (c5 (by grind only) (by grind only) (by grind only) (by grind only)).elim
            · exact (c4 (by grind only) (by grind only) (by grind only) (by grind only)).elim
        · exact (c18 (by grind only) (by grind only) (by grind only) (by grind only)).elim
    · by_cases q13 : x .C = x .Q
      · exact (c1 (by grind only) (by grind only) (by grind only)).elim
      · by_cases q14 : x .C = x .R
        · exact (c3 (by grind only) (by grind only) (by grind only)).elim
        · by_cases q17 : x .D = x .R
          · by_cases q7 : x .B = x .D
            · by_cases q8 : x .B = x .P
              · by_cases q1 : x .A = x .C
                · exact (c19 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                · by_cases q9 : x .B = x .Q
                  · exact (c11 (by grind only) (by grind only) (by grind only)).elim
                  · exact (c12 (by grind only) (by grind only) (by grind only)).elim
              · by_cases q0 : x .A = x .B
                · by_cases q4 : x .A = x .Q
                  · exact (c15 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                  · exact (c14 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                · exact (c5 (by grind only) (by grind only) (by grind only) (by grind only)).elim
            · exact (c9 (by grind only) (by grind only) (by grind only) (by grind only)).elim
          · by_cases q19 : x .P = x .R
            · exact (c8 (by grind only) (by grind only) (by grind only) (by grind only)).elim
            · by_cases q20 : x .Q = x .R
              · exact (c2 (by grind only) (by grind only) (by grind only)).elim
              · by_cases q1 : x .A = x .C
                · by_cases q10 : x .B = x .R
                  · exact (c5 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                  · exact (c10 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                · by_cases q18 : x .P = x .Q
                  · exact (c11 (by grind only) (by grind only) (by grind only)).elim
                  · by_cases q11 : x .C = x .D
                    · exact (c16 (by grind only) (by grind only) (by grind only)).elim
                    · by_cases q15 : x .D = x .P
                      · exact (c12 (by grind only) (by grind only) (by grind only)).elim
                      · by_cases q16 : x .D = x .Q
                        · exact (c15 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                        · by_cases q2 : x .A = x .D
                          · by_cases q0 : x .A = x .B
                            · exact (c6 (by grind only) (by grind only) (by grind only)).elim
                            · exact (c20 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                          · by_cases q4 : x .A = x .Q
                            · by_cases q0 : x .A = x .B
                              · exact (c6 (by grind only) (by grind only) (by grind only)).elim
                              · exact (c21 (by grind only) (by grind only) (by grind only)).elim
                            · by_cases q0 : x .A = x .B
                              · exact (c14 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                              · by_cases q5 : x .A = x .R
                                · exact (c22 (by grind only) (by grind only) (by grind only)).elim
                                · by_cases q6 : x .B = x .C
                                  · exact (c0 (by grind only) (by grind only) (by grind only)).elim
                                  · by_cases q7 : x .B = x .D
                                    · exact (c17 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                                    · by_cases q8 : x .B = x .P
                                      · exact (c7 (by grind only) (by grind only) (by grind only)).elim
                                      · by_cases q9 : x .B = x .Q
                                        · exact (c13 (by grind only) (by grind only) (by grind only)).elim
                                        · by_cases q10 : x .B = x .R
                                          · exact (c5 (by grind only) (by grind only) (by grind only) (by grind only)).elim
                                          · intro p q h; cases p <;> cases q <;> grind only

/-- Hence the literal graph forces an ordinary role-injective incidence B
in ANY linear base admitting a capacity-28 copy (binary geometry is not used
in this finite implication). `inc` includes the non-designated third ports. -/
theorem projected_B {G : SimpleGraph (X × Fin 28)} (lin : Linear J)
    (edges : ∀ {v w}, G.Adj v w → J v.1 w.1) (h : S ⊑ G) :
    ∃ (p : Point → X) (l : Line → X), Function.Injective p ∧ Function.Injective l ∧
      ∀ {z j}, carrier z=some j → J (p (group z)) (l j) := by
  obtain ⟨e⟩ := h
  obtain ⟨s⟩ := shadow_of_copy H G lin edges (by decide : 2*28<57) (by rw [W]; decide)
    (by decide : 28<2*(14+1)) e
  have hp := point_injective lin s
  refine ⟨s.p,s.l,hp,?_,s.inc⟩
  intro j k he
  by_contra hn
  exact s.separate hn (hp.ne (H.distinct _)) (hp.ne (H.distinct _)) he

end Compiler713.Bare
