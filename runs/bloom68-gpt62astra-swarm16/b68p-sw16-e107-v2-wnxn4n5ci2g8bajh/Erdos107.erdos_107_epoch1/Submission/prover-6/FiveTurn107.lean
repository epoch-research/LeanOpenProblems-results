import Mathlib.Data.Fin.Basic

/-! A finite turn-sign obstruction on eight points after projection from a ninth hull point.
The calculation uses only ordinary propositional resolution. Its hypotheses are the two
transitivities of monotone slopes and the properties of the oriented area of a triangle. -/

namespace Erdos107.FiveTurn

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem findCycle (O : Fin 9 → Fin 9 → Fin 9 → Prop)
    (rot : ∀ a b c, O a b c → O b c a)
    (rev : ∀ a b c, a < b → b < c → ¬ O a b c → O c b a)
    (anchor : ∀ i j, 0 < i → i < j → O 0 i j)
    (up : ∀ i j k l, 0<i → i<j → j<k → k<l → O i j k → O j k l → O i j l ∧ O i k l)
    (down : ∀ i j k l, 0<i → i<j → j<k → k<l → ¬ O i j k → ¬ O j k l → ¬ O i j l ∧ ¬ O i k l) :
    ∃ a b c d e, O a b c ∧ O a b d ∧ O a b e ∧ O a c d ∧ O a c e ∧ O a d e ∧
      O b c d ∧ O b c e ∧ O b d e ∧ O c d e := by
  classical
  by_contra hn
  have bad (a b c d e) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : False :=
    hn ⟨a,b,c,d,e,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  let x1 := O 1 2 3
  let x2 := O 1 2 4
  let x3 := O 1 2 5
  let x4 := O 1 2 6
  let x5 := O 1 2 7
  let x6 := O 1 2 8
  let x7 := O 1 3 4
  let x8 := O 1 3 5
  let x9 := O 1 3 6
  let x10 := O 1 3 7
  let x11 := O 1 3 8
  let x12 := O 1 4 5
  let x13 := O 1 4 6
  let x14 := O 1 4 7
  let x15 := O 1 4 8
  let x16 := O 1 5 6
  let x17 := O 1 5 7
  let x18 := O 1 5 8
  let x19 := O 1 6 7
  let x20 := O 1 6 8
  let x21 := O 1 7 8
  let x22 := O 2 3 4
  let x23 := O 2 3 5
  let x24 := O 2 3 6
  let x25 := O 2 3 7
  let x26 := O 2 3 8
  let x27 := O 2 4 5
  let x28 := O 2 4 6
  let x29 := O 2 4 7
  let x30 := O 2 4 8
  let x31 := O 2 5 6
  let x32 := O 2 5 7
  let x33 := O 2 5 8
  let x34 := O 2 6 7
  let x35 := O 2 6 8
  let x36 := O 2 7 8
  let x37 := O 3 4 5
  let x38 := O 3 4 6
  let x39 := O 3 4 7
  let x40 := O 3 4 8
  let x41 := O 3 5 6
  let x42 := O 3 5 7
  let x43 := O 3 5 8
  let x44 := O 3 6 7
  let x45 := O 3 6 8
  let x46 := O 3 7 8
  let x47 := O 4 5 6
  let x48 := O 4 5 7
  let x49 := O 4 5 8
  let x50 := O 4 6 7
  let x51 := O 4 6 8
  let x52 := O 4 7 8
  let x53 := O 5 6 7
  let x54 := O 5 6 8
  let x55 := O 5 7 8
  let x56 := O 6 7 8
  have c1 (h1 : x1) (h22 : x22) (h2 : ¬ x2) : False := h2 (up 1 2 3 4  (by decide) (by decide) (by decide) (by decide) h1 h22).1
  have c2 (h1 : x1) (h22 : x22) (h7 : ¬ x7) : False := h7 (up 1 2 3 4  (by decide) (by decide) (by decide) (by decide) h1 h22).2
  have c3 (h1 : ¬ x1) (h22 : ¬ x22) (h2 : x2) : False := (down 1 2 3 4  (by decide) (by decide) (by decide) (by decide) h1 h22).1 h2
  have c4 (h1 : ¬ x1) (h22 : ¬ x22) (h7 : x7) : False := (down 1 2 3 4  (by decide) (by decide) (by decide) (by decide) h1 h22).2 h7
  have c5 (h1 : x1) (h2 : x2) (h7 : x7) (h22 : x22) : False := bad 0 1 2 3 4 (anchor 1 2 (by decide) (by decide)) (anchor 1 3 (by decide) (by decide)) (anchor 1 4 (by decide) (by decide)) (anchor 2 3 (by decide) (by decide)) (anchor 2 4 (by decide) (by decide)) (anchor 3 4 (by decide) (by decide)) h1 h2 h7 h22
  have c6 (h1 : x1) (h23 : x23) (h3 : ¬ x3) : False := h3 (up 1 2 3 5  (by decide) (by decide) (by decide) (by decide) h1 h23).1
  have c7 (h1 : x1) (h23 : x23) (h8 : ¬ x8) : False := h8 (up 1 2 3 5  (by decide) (by decide) (by decide) (by decide) h1 h23).2
  have c8 (h1 : ¬ x1) (h23 : ¬ x23) (h3 : x3) : False := (down 1 2 3 5  (by decide) (by decide) (by decide) (by decide) h1 h23).1 h3
  have c9 (h1 : ¬ x1) (h23 : ¬ x23) (h8 : x8) : False := (down 1 2 3 5  (by decide) (by decide) (by decide) (by decide) h1 h23).2 h8
  have c10 (h1 : x1) (h3 : x3) (h8 : x8) (h23 : x23) : False := bad 0 1 2 3 5 (anchor 1 2 (by decide) (by decide)) (anchor 1 3 (by decide) (by decide)) (anchor 1 5 (by decide) (by decide)) (anchor 2 3 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) h1 h3 h8 h23
  have c11 (h1 : x1) (h24 : x24) (h4 : ¬ x4) : False := h4 (up 1 2 3 6  (by decide) (by decide) (by decide) (by decide) h1 h24).1
  have c12 (h1 : x1) (h24 : x24) (h9 : ¬ x9) : False := h9 (up 1 2 3 6  (by decide) (by decide) (by decide) (by decide) h1 h24).2
  have c13 (h1 : ¬ x1) (h24 : ¬ x24) (h4 : x4) : False := (down 1 2 3 6  (by decide) (by decide) (by decide) (by decide) h1 h24).1 h4
  have c14 (h1 : ¬ x1) (h24 : ¬ x24) (h9 : x9) : False := (down 1 2 3 6  (by decide) (by decide) (by decide) (by decide) h1 h24).2 h9
  have c15 (h1 : x1) (h4 : x4) (h9 : x9) (h24 : x24) : False := bad 0 1 2 3 6 (anchor 1 2 (by decide) (by decide)) (anchor 1 3 (by decide) (by decide)) (anchor 1 6 (by decide) (by decide)) (anchor 2 3 (by decide) (by decide)) (anchor 2 6 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) h1 h4 h9 h24
  have c16 (h1 : x1) (h25 : x25) (h5 : ¬ x5) : False := h5 (up 1 2 3 7  (by decide) (by decide) (by decide) (by decide) h1 h25).1
  have c17 (h1 : x1) (h25 : x25) (h10 : ¬ x10) : False := h10 (up 1 2 3 7  (by decide) (by decide) (by decide) (by decide) h1 h25).2
  have c18 (h1 : ¬ x1) (h25 : ¬ x25) (h5 : x5) : False := (down 1 2 3 7  (by decide) (by decide) (by decide) (by decide) h1 h25).1 h5
  have c19 (h1 : ¬ x1) (h25 : ¬ x25) (h10 : x10) : False := (down 1 2 3 7  (by decide) (by decide) (by decide) (by decide) h1 h25).2 h10
  have c20 (h1 : x1) (h5 : x5) (h10 : x10) (h25 : x25) : False := bad 0 1 2 3 7 (anchor 1 2 (by decide) (by decide)) (anchor 1 3 (by decide) (by decide)) (anchor 1 7 (by decide) (by decide)) (anchor 2 3 (by decide) (by decide)) (anchor 2 7 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) h1 h5 h10 h25
  have c23 (h1 : ¬ x1) (h26 : ¬ x26) (h6 : x6) : False := (down 1 2 3 8  (by decide) (by decide) (by decide) (by decide) h1 h26).1 h6
  have c24 (h1 : ¬ x1) (h26 : ¬ x26) (h11 : x11) : False := (down 1 2 3 8  (by decide) (by decide) (by decide) (by decide) h1 h26).2 h11
  have c26 (h2 : x2) (h27 : x27) (h3 : ¬ x3) : False := h3 (up 1 2 4 5  (by decide) (by decide) (by decide) (by decide) h2 h27).1
  have c27 (h2 : x2) (h27 : x27) (h12 : ¬ x12) : False := h12 (up 1 2 4 5  (by decide) (by decide) (by decide) (by decide) h2 h27).2
  have c28 (h2 : ¬ x2) (h27 : ¬ x27) (h3 : x3) : False := (down 1 2 4 5  (by decide) (by decide) (by decide) (by decide) h2 h27).1 h3
  have c29 (h2 : ¬ x2) (h27 : ¬ x27) (h12 : x12) : False := (down 1 2 4 5  (by decide) (by decide) (by decide) (by decide) h2 h27).2 h12
  have c30 (h2 : x2) (h3 : x3) (h12 : x12) (h27 : x27) : False := bad 0 1 2 4 5 (anchor 1 2 (by decide) (by decide)) (anchor 1 4 (by decide) (by decide)) (anchor 1 5 (by decide) (by decide)) (anchor 2 4 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 4 5 (by decide) (by decide)) h2 h3 h12 h27
  have c31 (h2 : x2) (h28 : x28) (h4 : ¬ x4) : False := h4 (up 1 2 4 6  (by decide) (by decide) (by decide) (by decide) h2 h28).1
  have c32 (h2 : x2) (h28 : x28) (h13 : ¬ x13) : False := h13 (up 1 2 4 6  (by decide) (by decide) (by decide) (by decide) h2 h28).2
  have c33 (h2 : ¬ x2) (h28 : ¬ x28) (h4 : x4) : False := (down 1 2 4 6  (by decide) (by decide) (by decide) (by decide) h2 h28).1 h4
  have c34 (h2 : ¬ x2) (h28 : ¬ x28) (h13 : x13) : False := (down 1 2 4 6  (by decide) (by decide) (by decide) (by decide) h2 h28).2 h13
  have c35 (h2 : x2) (h4 : x4) (h13 : x13) (h28 : x28) : False := bad 0 1 2 4 6 (anchor 1 2 (by decide) (by decide)) (anchor 1 4 (by decide) (by decide)) (anchor 1 6 (by decide) (by decide)) (anchor 2 4 (by decide) (by decide)) (anchor 2 6 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) h2 h4 h13 h28
  have c38 (h2 : ¬ x2) (h29 : ¬ x29) (h5 : x5) : False := (down 1 2 4 7  (by decide) (by decide) (by decide) (by decide) h2 h29).1 h5
  have c39 (h2 : ¬ x2) (h29 : ¬ x29) (h14 : x14) : False := (down 1 2 4 7  (by decide) (by decide) (by decide) (by decide) h2 h29).2 h14
  have c43 (h2 : ¬ x2) (h30 : ¬ x30) (h6 : x6) : False := (down 1 2 4 8  (by decide) (by decide) (by decide) (by decide) h2 h30).1 h6
  have c44 (h2 : ¬ x2) (h30 : ¬ x30) (h15 : x15) : False := (down 1 2 4 8  (by decide) (by decide) (by decide) (by decide) h2 h30).2 h15
  have c46 (h3 : x3) (h31 : x31) (h4 : ¬ x4) : False := h4 (up 1 2 5 6  (by decide) (by decide) (by decide) (by decide) h3 h31).1
  have c47 (h3 : x3) (h31 : x31) (h16 : ¬ x16) : False := h16 (up 1 2 5 6  (by decide) (by decide) (by decide) (by decide) h3 h31).2
  have c48 (h3 : ¬ x3) (h31 : ¬ x31) (h4 : x4) : False := (down 1 2 5 6  (by decide) (by decide) (by decide) (by decide) h3 h31).1 h4
  have c49 (h3 : ¬ x3) (h31 : ¬ x31) (h16 : x16) : False := (down 1 2 5 6  (by decide) (by decide) (by decide) (by decide) h3 h31).2 h16
  have c50 (h3 : x3) (h4 : x4) (h16 : x16) (h31 : x31) : False := bad 0 1 2 5 6 (anchor 1 2 (by decide) (by decide)) (anchor 1 5 (by decide) (by decide)) (anchor 1 6 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 2 6 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) h3 h4 h16 h31
  have c51 (h3 : x3) (h32 : x32) (h5 : ¬ x5) : False := h5 (up 1 2 5 7  (by decide) (by decide) (by decide) (by decide) h3 h32).1
  have c52 (h3 : x3) (h32 : x32) (h17 : ¬ x17) : False := h17 (up 1 2 5 7  (by decide) (by decide) (by decide) (by decide) h3 h32).2
  have c53 (h3 : ¬ x3) (h32 : ¬ x32) (h5 : x5) : False := (down 1 2 5 7  (by decide) (by decide) (by decide) (by decide) h3 h32).1 h5
  have c54 (h3 : ¬ x3) (h32 : ¬ x32) (h17 : x17) : False := (down 1 2 5 7  (by decide) (by decide) (by decide) (by decide) h3 h32).2 h17
  have c55 (h3 : x3) (h5 : x5) (h17 : x17) (h32 : x32) : False := bad 0 1 2 5 7 (anchor 1 2 (by decide) (by decide)) (anchor 1 5 (by decide) (by decide)) (anchor 1 7 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 2 7 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) h3 h5 h17 h32
  have c58 (h3 : ¬ x3) (h33 : ¬ x33) (h6 : x6) : False := (down 1 2 5 8  (by decide) (by decide) (by decide) (by decide) h3 h33).1 h6
  have c59 (h3 : ¬ x3) (h33 : ¬ x33) (h18 : x18) : False := (down 1 2 5 8  (by decide) (by decide) (by decide) (by decide) h3 h33).2 h18
  have c63 (h4 : ¬ x4) (h34 : ¬ x34) (h5 : x5) : False := (down 1 2 6 7  (by decide) (by decide) (by decide) (by decide) h4 h34).1 h5
  have c64 (h4 : ¬ x4) (h34 : ¬ x34) (h19 : x19) : False := (down 1 2 6 7  (by decide) (by decide) (by decide) (by decide) h4 h34).2 h19
  have c68 (h4 : ¬ x4) (h35 : ¬ x35) (h6 : x6) : False := (down 1 2 6 8  (by decide) (by decide) (by decide) (by decide) h4 h35).1 h6
  have c69 (h4 : ¬ x4) (h35 : ¬ x35) (h20 : x20) : False := (down 1 2 6 8  (by decide) (by decide) (by decide) (by decide) h4 h35).2 h20
  have c73 (h5 : ¬ x5) (h36 : ¬ x36) (h6 : x6) : False := (down 1 2 7 8  (by decide) (by decide) (by decide) (by decide) h5 h36).1 h6
  have c74 (h5 : ¬ x5) (h36 : ¬ x36) (h21 : x21) : False := (down 1 2 7 8  (by decide) (by decide) (by decide) (by decide) h5 h36).2 h21
  have c76 (h7 : x7) (h37 : x37) (h8 : ¬ x8) : False := h8 (up 1 3 4 5  (by decide) (by decide) (by decide) (by decide) h7 h37).1
  have c77 (h7 : x7) (h37 : x37) (h12 : ¬ x12) : False := h12 (up 1 3 4 5  (by decide) (by decide) (by decide) (by decide) h7 h37).2
  have c78 (h7 : ¬ x7) (h37 : ¬ x37) (h8 : x8) : False := (down 1 3 4 5  (by decide) (by decide) (by decide) (by decide) h7 h37).1 h8
  have c79 (h7 : ¬ x7) (h37 : ¬ x37) (h12 : x12) : False := (down 1 3 4 5  (by decide) (by decide) (by decide) (by decide) h7 h37).2 h12
  have c80 (h7 : x7) (h8 : x8) (h12 : x12) (h37 : x37) : False := bad 0 1 3 4 5 (anchor 1 3 (by decide) (by decide)) (anchor 1 4 (by decide) (by decide)) (anchor 1 5 (by decide) (by decide)) (anchor 3 4 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 4 5 (by decide) (by decide)) h7 h8 h12 h37
  have c81 (h7 : x7) (h38 : x38) (h9 : ¬ x9) : False := h9 (up 1 3 4 6  (by decide) (by decide) (by decide) (by decide) h7 h38).1
  have c82 (h7 : x7) (h38 : x38) (h13 : ¬ x13) : False := h13 (up 1 3 4 6  (by decide) (by decide) (by decide) (by decide) h7 h38).2
  have c83 (h7 : ¬ x7) (h38 : ¬ x38) (h9 : x9) : False := (down 1 3 4 6  (by decide) (by decide) (by decide) (by decide) h7 h38).1 h9
  have c84 (h7 : ¬ x7) (h38 : ¬ x38) (h13 : x13) : False := (down 1 3 4 6  (by decide) (by decide) (by decide) (by decide) h7 h38).2 h13
  have c85 (h7 : x7) (h9 : x9) (h13 : x13) (h38 : x38) : False := bad 0 1 3 4 6 (anchor 1 3 (by decide) (by decide)) (anchor 1 4 (by decide) (by decide)) (anchor 1 6 (by decide) (by decide)) (anchor 3 4 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) h7 h9 h13 h38
  have c86 (h7 : x7) (h39 : x39) (h10 : ¬ x10) : False := h10 (up 1 3 4 7  (by decide) (by decide) (by decide) (by decide) h7 h39).1
  have c87 (h7 : x7) (h39 : x39) (h14 : ¬ x14) : False := h14 (up 1 3 4 7  (by decide) (by decide) (by decide) (by decide) h7 h39).2
  have c88 (h7 : ¬ x7) (h39 : ¬ x39) (h10 : x10) : False := (down 1 3 4 7  (by decide) (by decide) (by decide) (by decide) h7 h39).1 h10
  have c89 (h7 : ¬ x7) (h39 : ¬ x39) (h14 : x14) : False := (down 1 3 4 7  (by decide) (by decide) (by decide) (by decide) h7 h39).2 h14
  have c90 (h7 : x7) (h10 : x10) (h14 : x14) (h39 : x39) : False := bad 0 1 3 4 7 (anchor 1 3 (by decide) (by decide)) (anchor 1 4 (by decide) (by decide)) (anchor 1 7 (by decide) (by decide)) (anchor 3 4 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) h7 h10 h14 h39
  have c93 (h7 : ¬ x7) (h40 : ¬ x40) (h11 : x11) : False := (down 1 3 4 8  (by decide) (by decide) (by decide) (by decide) h7 h40).1 h11
  have c94 (h7 : ¬ x7) (h40 : ¬ x40) (h15 : x15) : False := (down 1 3 4 8  (by decide) (by decide) (by decide) (by decide) h7 h40).2 h15
  have c96 (h8 : x8) (h41 : x41) (h9 : ¬ x9) : False := h9 (up 1 3 5 6  (by decide) (by decide) (by decide) (by decide) h8 h41).1
  have c97 (h8 : x8) (h41 : x41) (h16 : ¬ x16) : False := h16 (up 1 3 5 6  (by decide) (by decide) (by decide) (by decide) h8 h41).2
  have c98 (h8 : ¬ x8) (h41 : ¬ x41) (h9 : x9) : False := (down 1 3 5 6  (by decide) (by decide) (by decide) (by decide) h8 h41).1 h9
  have c99 (h8 : ¬ x8) (h41 : ¬ x41) (h16 : x16) : False := (down 1 3 5 6  (by decide) (by decide) (by decide) (by decide) h8 h41).2 h16
  have c100 (h8 : x8) (h9 : x9) (h16 : x16) (h41 : x41) : False := bad 0 1 3 5 6 (anchor 1 3 (by decide) (by decide)) (anchor 1 5 (by decide) (by decide)) (anchor 1 6 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) h8 h9 h16 h41
  have c103 (h8 : ¬ x8) (h42 : ¬ x42) (h10 : x10) : False := (down 1 3 5 7  (by decide) (by decide) (by decide) (by decide) h8 h42).1 h10
  have c104 (h8 : ¬ x8) (h42 : ¬ x42) (h17 : x17) : False := (down 1 3 5 7  (by decide) (by decide) (by decide) (by decide) h8 h42).2 h17
  have c108 (h8 : ¬ x8) (h43 : ¬ x43) (h11 : x11) : False := (down 1 3 5 8  (by decide) (by decide) (by decide) (by decide) h8 h43).1 h11
  have c109 (h8 : ¬ x8) (h43 : ¬ x43) (h18 : x18) : False := (down 1 3 5 8  (by decide) (by decide) (by decide) (by decide) h8 h43).2 h18
  have c113 (h9 : ¬ x9) (h44 : ¬ x44) (h10 : x10) : False := (down 1 3 6 7  (by decide) (by decide) (by decide) (by decide) h9 h44).1 h10
  have c114 (h9 : ¬ x9) (h44 : ¬ x44) (h19 : x19) : False := (down 1 3 6 7  (by decide) (by decide) (by decide) (by decide) h9 h44).2 h19
  have c118 (h9 : ¬ x9) (h45 : ¬ x45) (h11 : x11) : False := (down 1 3 6 8  (by decide) (by decide) (by decide) (by decide) h9 h45).1 h11
  have c119 (h9 : ¬ x9) (h45 : ¬ x45) (h20 : x20) : False := (down 1 3 6 8  (by decide) (by decide) (by decide) (by decide) h9 h45).2 h20
  have c123 (h10 : ¬ x10) (h46 : ¬ x46) (h11 : x11) : False := (down 1 3 7 8  (by decide) (by decide) (by decide) (by decide) h10 h46).1 h11
  have c124 (h10 : ¬ x10) (h46 : ¬ x46) (h21 : x21) : False := (down 1 3 7 8  (by decide) (by decide) (by decide) (by decide) h10 h46).2 h21
  have c128 (h12 : ¬ x12) (h47 : ¬ x47) (h13 : x13) : False := (down 1 4 5 6  (by decide) (by decide) (by decide) (by decide) h12 h47).1 h13
  have c129 (h12 : ¬ x12) (h47 : ¬ x47) (h16 : x16) : False := (down 1 4 5 6  (by decide) (by decide) (by decide) (by decide) h12 h47).2 h16
  have c131 (h12 : x12) (h48 : x48) (h14 : ¬ x14) : False := h14 (up 1 4 5 7  (by decide) (by decide) (by decide) (by decide) h12 h48).1
  have c132 (h12 : x12) (h48 : x48) (h17 : ¬ x17) : False := h17 (up 1 4 5 7  (by decide) (by decide) (by decide) (by decide) h12 h48).2
  have c133 (h12 : ¬ x12) (h48 : ¬ x48) (h14 : x14) : False := (down 1 4 5 7  (by decide) (by decide) (by decide) (by decide) h12 h48).1 h14
  have c134 (h12 : ¬ x12) (h48 : ¬ x48) (h17 : x17) : False := (down 1 4 5 7  (by decide) (by decide) (by decide) (by decide) h12 h48).2 h17
  have c135 (h12 : x12) (h14 : x14) (h17 : x17) (h48 : x48) : False := bad 0 1 4 5 7 (anchor 1 4 (by decide) (by decide)) (anchor 1 5 (by decide) (by decide)) (anchor 1 7 (by decide) (by decide)) (anchor 4 5 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) h12 h14 h17 h48
  have c138 (h12 : ¬ x12) (h49 : ¬ x49) (h15 : x15) : False := (down 1 4 5 8  (by decide) (by decide) (by decide) (by decide) h12 h49).1 h15
  have c139 (h12 : ¬ x12) (h49 : ¬ x49) (h18 : x18) : False := (down 1 4 5 8  (by decide) (by decide) (by decide) (by decide) h12 h49).2 h18
  have c143 (h13 : ¬ x13) (h50 : ¬ x50) (h14 : x14) : False := (down 1 4 6 7  (by decide) (by decide) (by decide) (by decide) h13 h50).1 h14
  have c144 (h13 : ¬ x13) (h50 : ¬ x50) (h19 : x19) : False := (down 1 4 6 7  (by decide) (by decide) (by decide) (by decide) h13 h50).2 h19
  have c148 (h13 : ¬ x13) (h51 : ¬ x51) (h15 : x15) : False := (down 1 4 6 8  (by decide) (by decide) (by decide) (by decide) h13 h51).1 h15
  have c149 (h13 : ¬ x13) (h51 : ¬ x51) (h20 : x20) : False := (down 1 4 6 8  (by decide) (by decide) (by decide) (by decide) h13 h51).2 h20
  have c153 (h14 : ¬ x14) (h52 : ¬ x52) (h15 : x15) : False := (down 1 4 7 8  (by decide) (by decide) (by decide) (by decide) h14 h52).1 h15
  have c154 (h14 : ¬ x14) (h52 : ¬ x52) (h21 : x21) : False := (down 1 4 7 8  (by decide) (by decide) (by decide) (by decide) h14 h52).2 h21
  have c157 (h16 : x16) (h53 : x53) (h19 : ¬ x19) : False := h19 (up 1 5 6 7  (by decide) (by decide) (by decide) (by decide) h16 h53).2
  have c158 (h16 : ¬ x16) (h53 : ¬ x53) (h17 : x17) : False := (down 1 5 6 7  (by decide) (by decide) (by decide) (by decide) h16 h53).1 h17
  have c159 (h16 : ¬ x16) (h53 : ¬ x53) (h19 : x19) : False := (down 1 5 6 7  (by decide) (by decide) (by decide) (by decide) h16 h53).2 h19
  have c163 (h16 : ¬ x16) (h54 : ¬ x54) (h18 : x18) : False := (down 1 5 6 8  (by decide) (by decide) (by decide) (by decide) h16 h54).1 h18
  have c164 (h16 : ¬ x16) (h54 : ¬ x54) (h20 : x20) : False := (down 1 5 6 8  (by decide) (by decide) (by decide) (by decide) h16 h54).2 h20
  have c168 (h17 : ¬ x17) (h55 : ¬ x55) (h18 : x18) : False := (down 1 5 7 8  (by decide) (by decide) (by decide) (by decide) h17 h55).1 h18
  have c169 (h17 : ¬ x17) (h55 : ¬ x55) (h21 : x21) : False := (down 1 5 7 8  (by decide) (by decide) (by decide) (by decide) h17 h55).2 h21
  have c172 (h19 : x19) (h56 : x56) (h21 : ¬ x21) : False := h21 (up 1 6 7 8  (by decide) (by decide) (by decide) (by decide) h19 h56).2
  have c174 (h19 : ¬ x19) (h56 : ¬ x56) (h21 : x21) : False := (down 1 6 7 8  (by decide) (by decide) (by decide) (by decide) h19 h56).2 h21
  have c176 (h22 : x22) (h37 : x37) (h23 : ¬ x23) : False := h23 (up 2 3 4 5  (by decide) (by decide) (by decide) (by decide) h22 h37).1
  have c177 (h22 : x22) (h37 : x37) (h27 : ¬ x27) : False := h27 (up 2 3 4 5  (by decide) (by decide) (by decide) (by decide) h22 h37).2
  have c178 (h22 : ¬ x22) (h37 : ¬ x37) (h23 : x23) : False := (down 2 3 4 5  (by decide) (by decide) (by decide) (by decide) h22 h37).1 h23
  have c179 (h22 : ¬ x22) (h37 : ¬ x37) (h27 : x27) : False := (down 2 3 4 5  (by decide) (by decide) (by decide) (by decide) h22 h37).2 h27
  have c180 (h22 : x22) (h23 : x23) (h27 : x27) (h37 : x37) : False := bad 0 2 3 4 5 (anchor 2 3 (by decide) (by decide)) (anchor 2 4 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 3 4 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 4 5 (by decide) (by decide)) h22 h23 h27 h37
  have c181 (h22 : x22) (h38 : x38) (h24 : ¬ x24) : False := h24 (up 2 3 4 6  (by decide) (by decide) (by decide) (by decide) h22 h38).1
  have c182 (h22 : x22) (h38 : x38) (h28 : ¬ x28) : False := h28 (up 2 3 4 6  (by decide) (by decide) (by decide) (by decide) h22 h38).2
  have c183 (h22 : ¬ x22) (h38 : ¬ x38) (h24 : x24) : False := (down 2 3 4 6  (by decide) (by decide) (by decide) (by decide) h22 h38).1 h24
  have c184 (h22 : ¬ x22) (h38 : ¬ x38) (h28 : x28) : False := (down 2 3 4 6  (by decide) (by decide) (by decide) (by decide) h22 h38).2 h28
  have c185 (h22 : x22) (h24 : x24) (h28 : x28) (h38 : x38) : False := bad 0 2 3 4 6 (anchor 2 3 (by decide) (by decide)) (anchor 2 4 (by decide) (by decide)) (anchor 2 6 (by decide) (by decide)) (anchor 3 4 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) h22 h24 h28 h38
  have c186 (h22 : x22) (h39 : x39) (h25 : ¬ x25) : False := h25 (up 2 3 4 7  (by decide) (by decide) (by decide) (by decide) h22 h39).1
  have c187 (h22 : x22) (h39 : x39) (h29 : ¬ x29) : False := h29 (up 2 3 4 7  (by decide) (by decide) (by decide) (by decide) h22 h39).2
  have c188 (h22 : ¬ x22) (h39 : ¬ x39) (h25 : x25) : False := (down 2 3 4 7  (by decide) (by decide) (by decide) (by decide) h22 h39).1 h25
  have c189 (h22 : ¬ x22) (h39 : ¬ x39) (h29 : x29) : False := (down 2 3 4 7  (by decide) (by decide) (by decide) (by decide) h22 h39).2 h29
  have c190 (h22 : x22) (h25 : x25) (h29 : x29) (h39 : x39) : False := bad 0 2 3 4 7 (anchor 2 3 (by decide) (by decide)) (anchor 2 4 (by decide) (by decide)) (anchor 2 7 (by decide) (by decide)) (anchor 3 4 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) h22 h25 h29 h39
  have c191 (h22 : x22) (h40 : x40) (h26 : ¬ x26) : False := h26 (up 2 3 4 8  (by decide) (by decide) (by decide) (by decide) h22 h40).1
  have c192 (h22 : x22) (h40 : x40) (h30 : ¬ x30) : False := h30 (up 2 3 4 8  (by decide) (by decide) (by decide) (by decide) h22 h40).2
  have c193 (h22 : ¬ x22) (h40 : ¬ x40) (h26 : x26) : False := (down 2 3 4 8  (by decide) (by decide) (by decide) (by decide) h22 h40).1 h26
  have c194 (h22 : ¬ x22) (h40 : ¬ x40) (h30 : x30) : False := (down 2 3 4 8  (by decide) (by decide) (by decide) (by decide) h22 h40).2 h30
  have c195 (h22 : x22) (h26 : x26) (h30 : x30) (h40 : x40) : False := bad 0 2 3 4 8 (anchor 2 3 (by decide) (by decide)) (anchor 2 4 (by decide) (by decide)) (anchor 2 8 (by decide) (by decide)) (anchor 3 4 (by decide) (by decide)) (anchor 3 8 (by decide) (by decide)) (anchor 4 8 (by decide) (by decide)) h22 h26 h30 h40
  have c196 (h23 : x23) (h41 : x41) (h24 : ¬ x24) : False := h24 (up 2 3 5 6  (by decide) (by decide) (by decide) (by decide) h23 h41).1
  have c197 (h23 : x23) (h41 : x41) (h31 : ¬ x31) : False := h31 (up 2 3 5 6  (by decide) (by decide) (by decide) (by decide) h23 h41).2
  have c198 (h23 : ¬ x23) (h41 : ¬ x41) (h24 : x24) : False := (down 2 3 5 6  (by decide) (by decide) (by decide) (by decide) h23 h41).1 h24
  have c199 (h23 : ¬ x23) (h41 : ¬ x41) (h31 : x31) : False := (down 2 3 5 6  (by decide) (by decide) (by decide) (by decide) h23 h41).2 h31
  have c200 (h23 : x23) (h24 : x24) (h31 : x31) (h41 : x41) : False := bad 0 2 3 5 6 (anchor 2 3 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 2 6 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) h23 h24 h31 h41
  have c201 (h23 : x23) (h42 : x42) (h25 : ¬ x25) : False := h25 (up 2 3 5 7  (by decide) (by decide) (by decide) (by decide) h23 h42).1
  have c202 (h23 : x23) (h42 : x42) (h32 : ¬ x32) : False := h32 (up 2 3 5 7  (by decide) (by decide) (by decide) (by decide) h23 h42).2
  have c203 (h23 : ¬ x23) (h42 : ¬ x42) (h25 : x25) : False := (down 2 3 5 7  (by decide) (by decide) (by decide) (by decide) h23 h42).1 h25
  have c204 (h23 : ¬ x23) (h42 : ¬ x42) (h32 : x32) : False := (down 2 3 5 7  (by decide) (by decide) (by decide) (by decide) h23 h42).2 h32
  have c205 (h23 : x23) (h25 : x25) (h32 : x32) (h42 : x42) : False := bad 0 2 3 5 7 (anchor 2 3 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 2 7 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) h23 h25 h32 h42
  have c206 (h23 : x23) (h43 : x43) (h26 : ¬ x26) : False := h26 (up 2 3 5 8  (by decide) (by decide) (by decide) (by decide) h23 h43).1
  have c207 (h23 : x23) (h43 : x43) (h33 : ¬ x33) : False := h33 (up 2 3 5 8  (by decide) (by decide) (by decide) (by decide) h23 h43).2
  have c208 (h23 : ¬ x23) (h43 : ¬ x43) (h26 : x26) : False := (down 2 3 5 8  (by decide) (by decide) (by decide) (by decide) h23 h43).1 h26
  have c209 (h23 : ¬ x23) (h43 : ¬ x43) (h33 : x33) : False := (down 2 3 5 8  (by decide) (by decide) (by decide) (by decide) h23 h43).2 h33
  have c210 (h23 : x23) (h26 : x26) (h33 : x33) (h43 : x43) : False := bad 0 2 3 5 8 (anchor 2 3 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 2 8 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 3 8 (by decide) (by decide)) (anchor 5 8 (by decide) (by decide)) h23 h26 h33 h43
  have c211 (h24 : x24) (h44 : x44) (h25 : ¬ x25) : False := h25 (up 2 3 6 7  (by decide) (by decide) (by decide) (by decide) h24 h44).1
  have c212 (h24 : x24) (h44 : x44) (h34 : ¬ x34) : False := h34 (up 2 3 6 7  (by decide) (by decide) (by decide) (by decide) h24 h44).2
  have c213 (h24 : ¬ x24) (h44 : ¬ x44) (h25 : x25) : False := (down 2 3 6 7  (by decide) (by decide) (by decide) (by decide) h24 h44).1 h25
  have c214 (h24 : ¬ x24) (h44 : ¬ x44) (h34 : x34) : False := (down 2 3 6 7  (by decide) (by decide) (by decide) (by decide) h24 h44).2 h34
  have c215 (h24 : x24) (h25 : x25) (h34 : x34) (h44 : x44) : False := bad 0 2 3 6 7 (anchor 2 3 (by decide) (by decide)) (anchor 2 6 (by decide) (by decide)) (anchor 2 7 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) h24 h25 h34 h44
  have c217 (h24 : x24) (h45 : x45) (h35 : ¬ x35) : False := h35 (up 2 3 6 8  (by decide) (by decide) (by decide) (by decide) h24 h45).2
  have c218 (h24 : ¬ x24) (h45 : ¬ x45) (h26 : x26) : False := (down 2 3 6 8  (by decide) (by decide) (by decide) (by decide) h24 h45).1 h26
  have c219 (h24 : ¬ x24) (h45 : ¬ x45) (h35 : x35) : False := (down 2 3 6 8  (by decide) (by decide) (by decide) (by decide) h24 h45).2 h35
  have c223 (h25 : ¬ x25) (h46 : ¬ x46) (h26 : x26) : False := (down 2 3 7 8  (by decide) (by decide) (by decide) (by decide) h25 h46).1 h26
  have c224 (h25 : ¬ x25) (h46 : ¬ x46) (h36 : x36) : False := (down 2 3 7 8  (by decide) (by decide) (by decide) (by decide) h25 h46).2 h36
  have c226 (h27 : x27) (h47 : x47) (h28 : ¬ x28) : False := h28 (up 2 4 5 6  (by decide) (by decide) (by decide) (by decide) h27 h47).1
  have c227 (h27 : x27) (h47 : x47) (h31 : ¬ x31) : False := h31 (up 2 4 5 6  (by decide) (by decide) (by decide) (by decide) h27 h47).2
  have c228 (h27 : ¬ x27) (h47 : ¬ x47) (h28 : x28) : False := (down 2 4 5 6  (by decide) (by decide) (by decide) (by decide) h27 h47).1 h28
  have c229 (h27 : ¬ x27) (h47 : ¬ x47) (h31 : x31) : False := (down 2 4 5 6  (by decide) (by decide) (by decide) (by decide) h27 h47).2 h31
  have c230 (h27 : x27) (h28 : x28) (h31 : x31) (h47 : x47) : False := bad 0 2 4 5 6 (anchor 2 4 (by decide) (by decide)) (anchor 2 5 (by decide) (by decide)) (anchor 2 6 (by decide) (by decide)) (anchor 4 5 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) h27 h28 h31 h47
  have c232 (h27 : x27) (h48 : x48) (h32 : ¬ x32) : False := h32 (up 2 4 5 7  (by decide) (by decide) (by decide) (by decide) h27 h48).2
  have c233 (h27 : ¬ x27) (h48 : ¬ x48) (h29 : x29) : False := (down 2 4 5 7  (by decide) (by decide) (by decide) (by decide) h27 h48).1 h29
  have c234 (h27 : ¬ x27) (h48 : ¬ x48) (h32 : x32) : False := (down 2 4 5 7  (by decide) (by decide) (by decide) (by decide) h27 h48).2 h32
  have c238 (h27 : ¬ x27) (h49 : ¬ x49) (h30 : x30) : False := (down 2 4 5 8  (by decide) (by decide) (by decide) (by decide) h27 h49).1 h30
  have c239 (h27 : ¬ x27) (h49 : ¬ x49) (h33 : x33) : False := (down 2 4 5 8  (by decide) (by decide) (by decide) (by decide) h27 h49).2 h33
  have c241 (h28 : x28) (h50 : x50) (h29 : ¬ x29) : False := h29 (up 2 4 6 7  (by decide) (by decide) (by decide) (by decide) h28 h50).1
  have c242 (h28 : x28) (h50 : x50) (h34 : ¬ x34) : False := h34 (up 2 4 6 7  (by decide) (by decide) (by decide) (by decide) h28 h50).2
  have c243 (h28 : ¬ x28) (h50 : ¬ x50) (h29 : x29) : False := (down 2 4 6 7  (by decide) (by decide) (by decide) (by decide) h28 h50).1 h29
  have c244 (h28 : ¬ x28) (h50 : ¬ x50) (h34 : x34) : False := (down 2 4 6 7  (by decide) (by decide) (by decide) (by decide) h28 h50).2 h34
  have c245 (h28 : x28) (h29 : x29) (h34 : x34) (h50 : x50) : False := bad 0 2 4 6 7 (anchor 2 4 (by decide) (by decide)) (anchor 2 6 (by decide) (by decide)) (anchor 2 7 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) h28 h29 h34 h50
  have c248 (h28 : ¬ x28) (h51 : ¬ x51) (h30 : x30) : False := (down 2 4 6 8  (by decide) (by decide) (by decide) (by decide) h28 h51).1 h30
  have c249 (h28 : ¬ x28) (h51 : ¬ x51) (h35 : x35) : False := (down 2 4 6 8  (by decide) (by decide) (by decide) (by decide) h28 h51).2 h35
  have c251 (h29 : x29) (h52 : x52) (h30 : ¬ x30) : False := h30 (up 2 4 7 8  (by decide) (by decide) (by decide) (by decide) h29 h52).1
  have c252 (h29 : x29) (h52 : x52) (h36 : ¬ x36) : False := h36 (up 2 4 7 8  (by decide) (by decide) (by decide) (by decide) h29 h52).2
  have c253 (h29 : ¬ x29) (h52 : ¬ x52) (h30 : x30) : False := (down 2 4 7 8  (by decide) (by decide) (by decide) (by decide) h29 h52).1 h30
  have c254 (h29 : ¬ x29) (h52 : ¬ x52) (h36 : x36) : False := (down 2 4 7 8  (by decide) (by decide) (by decide) (by decide) h29 h52).2 h36
  have c255 (h29 : x29) (h30 : x30) (h36 : x36) (h52 : x52) : False := bad 0 2 4 7 8 (anchor 2 4 (by decide) (by decide)) (anchor 2 7 (by decide) (by decide)) (anchor 2 8 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 4 8 (by decide) (by decide)) (anchor 7 8 (by decide) (by decide)) h29 h30 h36 h52
  have c258 (h31 : ¬ x31) (h53 : ¬ x53) (h32 : x32) : False := (down 2 5 6 7  (by decide) (by decide) (by decide) (by decide) h31 h53).1 h32
  have c259 (h31 : ¬ x31) (h53 : ¬ x53) (h34 : x34) : False := (down 2 5 6 7  (by decide) (by decide) (by decide) (by decide) h31 h53).2 h34
  have c263 (h31 : ¬ x31) (h54 : ¬ x54) (h33 : x33) : False := (down 2 5 6 8  (by decide) (by decide) (by decide) (by decide) h31 h54).1 h33
  have c267 (h32 : x32) (h55 : x55) (h36 : ¬ x36) : False := h36 (up 2 5 7 8  (by decide) (by decide) (by decide) (by decide) h32 h55).2
  have c268 (h32 : ¬ x32) (h55 : ¬ x55) (h33 : x33) : False := (down 2 5 7 8  (by decide) (by decide) (by decide) (by decide) h32 h55).1 h33
  have c269 (h32 : ¬ x32) (h55 : ¬ x55) (h36 : x36) : False := (down 2 5 7 8  (by decide) (by decide) (by decide) (by decide) h32 h55).2 h36
  have c271 (h34 : x34) (h56 : x56) (h35 : ¬ x35) : False := h35 (up 2 6 7 8  (by decide) (by decide) (by decide) (by decide) h34 h56).1
  have c272 (h34 : x34) (h56 : x56) (h36 : ¬ x36) : False := h36 (up 2 6 7 8  (by decide) (by decide) (by decide) (by decide) h34 h56).2
  have c273 (h34 : ¬ x34) (h56 : ¬ x56) (h35 : x35) : False := (down 2 6 7 8  (by decide) (by decide) (by decide) (by decide) h34 h56).1 h35
  have c274 (h34 : ¬ x34) (h56 : ¬ x56) (h36 : x36) : False := (down 2 6 7 8  (by decide) (by decide) (by decide) (by decide) h34 h56).2 h36
  have c275 (h34 : x34) (h35 : x35) (h36 : x36) (h56 : x56) : False := bad 0 2 6 7 8 (anchor 2 6 (by decide) (by decide)) (anchor 2 7 (by decide) (by decide)) (anchor 2 8 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) (anchor 6 8 (by decide) (by decide)) (anchor 7 8 (by decide) (by decide)) h34 h35 h36 h56
  have c276 (h37 : x37) (h47 : x47) (h38 : ¬ x38) : False := h38 (up 3 4 5 6  (by decide) (by decide) (by decide) (by decide) h37 h47).1
  have c277 (h37 : x37) (h47 : x47) (h41 : ¬ x41) : False := h41 (up 3 4 5 6  (by decide) (by decide) (by decide) (by decide) h37 h47).2
  have c278 (h37 : ¬ x37) (h47 : ¬ x47) (h38 : x38) : False := (down 3 4 5 6  (by decide) (by decide) (by decide) (by decide) h37 h47).1 h38
  have c279 (h37 : ¬ x37) (h47 : ¬ x47) (h41 : x41) : False := (down 3 4 5 6  (by decide) (by decide) (by decide) (by decide) h37 h47).2 h41
  have c280 (h37 : x37) (h38 : x38) (h41 : x41) (h47 : x47) : False := bad 0 3 4 5 6 (anchor 3 4 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 4 5 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) h37 h38 h41 h47
  have c281 (h37 : x37) (h48 : x48) (h39 : ¬ x39) : False := h39 (up 3 4 5 7  (by decide) (by decide) (by decide) (by decide) h37 h48).1
  have c282 (h37 : x37) (h48 : x48) (h42 : ¬ x42) : False := h42 (up 3 4 5 7  (by decide) (by decide) (by decide) (by decide) h37 h48).2
  have c283 (h37 : ¬ x37) (h48 : ¬ x48) (h39 : x39) : False := (down 3 4 5 7  (by decide) (by decide) (by decide) (by decide) h37 h48).1 h39
  have c284 (h37 : ¬ x37) (h48 : ¬ x48) (h42 : x42) : False := (down 3 4 5 7  (by decide) (by decide) (by decide) (by decide) h37 h48).2 h42
  have c285 (h37 : x37) (h39 : x39) (h42 : x42) (h48 : x48) : False := bad 0 3 4 5 7 (anchor 3 4 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 4 5 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) h37 h39 h42 h48
  have c286 (h37 : x37) (h49 : x49) (h40 : ¬ x40) : False := h40 (up 3 4 5 8  (by decide) (by decide) (by decide) (by decide) h37 h49).1
  have c287 (h37 : x37) (h49 : x49) (h43 : ¬ x43) : False := h43 (up 3 4 5 8  (by decide) (by decide) (by decide) (by decide) h37 h49).2
  have c290 (h37 : x37) (h40 : x40) (h43 : x43) (h49 : x49) : False := bad 0 3 4 5 8 (anchor 3 4 (by decide) (by decide)) (anchor 3 5 (by decide) (by decide)) (anchor 3 8 (by decide) (by decide)) (anchor 4 5 (by decide) (by decide)) (anchor 4 8 (by decide) (by decide)) (anchor 5 8 (by decide) (by decide)) h37 h40 h43 h49
  have c291 (h38 : x38) (h50 : x50) (h39 : ¬ x39) : False := h39 (up 3 4 6 7  (by decide) (by decide) (by decide) (by decide) h38 h50).1
  have c292 (h38 : x38) (h50 : x50) (h44 : ¬ x44) : False := h44 (up 3 4 6 7  (by decide) (by decide) (by decide) (by decide) h38 h50).2
  have c293 (h38 : ¬ x38) (h50 : ¬ x50) (h39 : x39) : False := (down 3 4 6 7  (by decide) (by decide) (by decide) (by decide) h38 h50).1 h39
  have c294 (h38 : ¬ x38) (h50 : ¬ x50) (h44 : x44) : False := (down 3 4 6 7  (by decide) (by decide) (by decide) (by decide) h38 h50).2 h44
  have c295 (h38 : x38) (h39 : x39) (h44 : x44) (h50 : x50) : False := bad 0 3 4 6 7 (anchor 3 4 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) h38 h39 h44 h50
  have c296 (h38 : x38) (h51 : x51) (h40 : ¬ x40) : False := h40 (up 3 4 6 8  (by decide) (by decide) (by decide) (by decide) h38 h51).1
  have c297 (h38 : x38) (h51 : x51) (h45 : ¬ x45) : False := h45 (up 3 4 6 8  (by decide) (by decide) (by decide) (by decide) h38 h51).2
  have c298 (h38 : ¬ x38) (h51 : ¬ x51) (h40 : x40) : False := (down 3 4 6 8  (by decide) (by decide) (by decide) (by decide) h38 h51).1 h40
  have c299 (h38 : ¬ x38) (h51 : ¬ x51) (h45 : x45) : False := (down 3 4 6 8  (by decide) (by decide) (by decide) (by decide) h38 h51).2 h45
  have c300 (h38 : x38) (h40 : x40) (h45 : x45) (h51 : x51) : False := bad 0 3 4 6 8 (anchor 3 4 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 3 8 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) (anchor 4 8 (by decide) (by decide)) (anchor 6 8 (by decide) (by decide)) h38 h40 h45 h51
  have c301 (h39 : x39) (h52 : x52) (h40 : ¬ x40) : False := h40 (up 3 4 7 8  (by decide) (by decide) (by decide) (by decide) h39 h52).1
  have c302 (h39 : x39) (h52 : x52) (h46 : ¬ x46) : False := h46 (up 3 4 7 8  (by decide) (by decide) (by decide) (by decide) h39 h52).2
  have c303 (h39 : ¬ x39) (h52 : ¬ x52) (h40 : x40) : False := (down 3 4 7 8  (by decide) (by decide) (by decide) (by decide) h39 h52).1 h40
  have c304 (h39 : ¬ x39) (h52 : ¬ x52) (h46 : x46) : False := (down 3 4 7 8  (by decide) (by decide) (by decide) (by decide) h39 h52).2 h46
  have c305 (h39 : x39) (h40 : x40) (h46 : x46) (h52 : x52) : False := bad 0 3 4 7 8 (anchor 3 4 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 3 8 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 4 8 (by decide) (by decide)) (anchor 7 8 (by decide) (by decide)) h39 h40 h46 h52
  have c306 (h41 : x41) (h53 : x53) (h42 : ¬ x42) : False := h42 (up 3 5 6 7  (by decide) (by decide) (by decide) (by decide) h41 h53).1
  have c307 (h41 : x41) (h53 : x53) (h44 : ¬ x44) : False := h44 (up 3 5 6 7  (by decide) (by decide) (by decide) (by decide) h41 h53).2
  have c308 (h41 : ¬ x41) (h53 : ¬ x53) (h42 : x42) : False := (down 3 5 6 7  (by decide) (by decide) (by decide) (by decide) h41 h53).1 h42
  have c309 (h41 : ¬ x41) (h53 : ¬ x53) (h44 : x44) : False := (down 3 5 6 7  (by decide) (by decide) (by decide) (by decide) h41 h53).2 h44
  have c310 (h41 : x41) (h42 : x42) (h44 : x44) (h53 : x53) : False := bad 0 3 5 6 7 (anchor 3 5 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) h41 h42 h44 h53
  have c311 (h41 : x41) (h54 : x54) (h43 : ¬ x43) : False := h43 (up 3 5 6 8  (by decide) (by decide) (by decide) (by decide) h41 h54).1
  have c312 (h41 : x41) (h54 : x54) (h45 : ¬ x45) : False := h45 (up 3 5 6 8  (by decide) (by decide) (by decide) (by decide) h41 h54).2
  have c313 (h41 : ¬ x41) (h54 : ¬ x54) (h43 : x43) : False := (down 3 5 6 8  (by decide) (by decide) (by decide) (by decide) h41 h54).1 h43
  have c314 (h41 : ¬ x41) (h54 : ¬ x54) (h45 : x45) : False := (down 3 5 6 8  (by decide) (by decide) (by decide) (by decide) h41 h54).2 h45
  have c315 (h41 : x41) (h43 : x43) (h45 : x45) (h54 : x54) : False := bad 0 3 5 6 8 (anchor 3 5 (by decide) (by decide)) (anchor 3 6 (by decide) (by decide)) (anchor 3 8 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) (anchor 5 8 (by decide) (by decide)) (anchor 6 8 (by decide) (by decide)) h41 h43 h45 h54
  have c316 (h42 : x42) (h55 : x55) (h43 : ¬ x43) : False := h43 (up 3 5 7 8  (by decide) (by decide) (by decide) (by decide) h42 h55).1
  have c317 (h42 : x42) (h55 : x55) (h46 : ¬ x46) : False := h46 (up 3 5 7 8  (by decide) (by decide) (by decide) (by decide) h42 h55).2
  have c318 (h42 : ¬ x42) (h55 : ¬ x55) (h43 : x43) : False := (down 3 5 7 8  (by decide) (by decide) (by decide) (by decide) h42 h55).1 h43
  have c319 (h42 : ¬ x42) (h55 : ¬ x55) (h46 : x46) : False := (down 3 5 7 8  (by decide) (by decide) (by decide) (by decide) h42 h55).2 h46
  have c320 (h42 : x42) (h43 : x43) (h46 : x46) (h55 : x55) : False := bad 0 3 5 7 8 (anchor 3 5 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 3 8 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) (anchor 5 8 (by decide) (by decide)) (anchor 7 8 (by decide) (by decide)) h42 h43 h46 h55
  have c321 (h44 : x44) (h56 : x56) (h45 : ¬ x45) : False := h45 (up 3 6 7 8  (by decide) (by decide) (by decide) (by decide) h44 h56).1
  have c322 (h44 : x44) (h56 : x56) (h46 : ¬ x46) : False := h46 (up 3 6 7 8  (by decide) (by decide) (by decide) (by decide) h44 h56).2
  have c323 (h44 : ¬ x44) (h56 : ¬ x56) (h45 : x45) : False := (down 3 6 7 8  (by decide) (by decide) (by decide) (by decide) h44 h56).1 h45
  have c324 (h44 : ¬ x44) (h56 : ¬ x56) (h46 : x46) : False := (down 3 6 7 8  (by decide) (by decide) (by decide) (by decide) h44 h56).2 h46
  have c325 (h44 : x44) (h45 : x45) (h46 : x46) (h56 : x56) : False := bad 0 3 6 7 8 (anchor 3 6 (by decide) (by decide)) (anchor 3 7 (by decide) (by decide)) (anchor 3 8 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) (anchor 6 8 (by decide) (by decide)) (anchor 7 8 (by decide) (by decide)) h44 h45 h46 h56
  have c326 (h47 : x47) (h53 : x53) (h48 : ¬ x48) : False := h48 (up 4 5 6 7  (by decide) (by decide) (by decide) (by decide) h47 h53).1
  have c327 (h47 : x47) (h53 : x53) (h50 : ¬ x50) : False := h50 (up 4 5 6 7  (by decide) (by decide) (by decide) (by decide) h47 h53).2
  have c328 (h47 : ¬ x47) (h53 : ¬ x53) (h48 : x48) : False := (down 4 5 6 7  (by decide) (by decide) (by decide) (by decide) h47 h53).1 h48
  have c329 (h47 : ¬ x47) (h53 : ¬ x53) (h50 : x50) : False := (down 4 5 6 7  (by decide) (by decide) (by decide) (by decide) h47 h53).2 h50
  have c330 (h47 : x47) (h48 : x48) (h50 : x50) (h53 : x53) : False := bad 0 4 5 6 7 (anchor 4 5 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) h47 h48 h50 h53
  have c331 (h47 : x47) (h54 : x54) (h49 : ¬ x49) : False := h49 (up 4 5 6 8  (by decide) (by decide) (by decide) (by decide) h47 h54).1
  have c332 (h47 : x47) (h54 : x54) (h51 : ¬ x51) : False := h51 (up 4 5 6 8  (by decide) (by decide) (by decide) (by decide) h47 h54).2
  have c333 (h47 : ¬ x47) (h54 : ¬ x54) (h49 : x49) : False := (down 4 5 6 8  (by decide) (by decide) (by decide) (by decide) h47 h54).1 h49
  have c334 (h47 : ¬ x47) (h54 : ¬ x54) (h51 : x51) : False := (down 4 5 6 8  (by decide) (by decide) (by decide) (by decide) h47 h54).2 h51
  have c335 (h47 : x47) (h49 : x49) (h51 : x51) (h54 : x54) : False := bad 0 4 5 6 8 (anchor 4 5 (by decide) (by decide)) (anchor 4 6 (by decide) (by decide)) (anchor 4 8 (by decide) (by decide)) (anchor 5 6 (by decide) (by decide)) (anchor 5 8 (by decide) (by decide)) (anchor 6 8 (by decide) (by decide)) h47 h49 h51 h54
  have c336 (h48 : x48) (h55 : x55) (h49 : ¬ x49) : False := h49 (up 4 5 7 8  (by decide) (by decide) (by decide) (by decide) h48 h55).1
  have c337 (h48 : x48) (h55 : x55) (h52 : ¬ x52) : False := h52 (up 4 5 7 8  (by decide) (by decide) (by decide) (by decide) h48 h55).2
  have c338 (h48 : ¬ x48) (h55 : ¬ x55) (h49 : x49) : False := (down 4 5 7 8  (by decide) (by decide) (by decide) (by decide) h48 h55).1 h49
  have c339 (h48 : ¬ x48) (h55 : ¬ x55) (h52 : x52) : False := (down 4 5 7 8  (by decide) (by decide) (by decide) (by decide) h48 h55).2 h52
  have c340 (h48 : x48) (h49 : x49) (h52 : x52) (h55 : x55) : False := bad 0 4 5 7 8 (anchor 4 5 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 4 8 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) (anchor 5 8 (by decide) (by decide)) (anchor 7 8 (by decide) (by decide)) h48 h49 h52 h55
  have c341 (h50 : x50) (h56 : x56) (h51 : ¬ x51) : False := h51 (up 4 6 7 8  (by decide) (by decide) (by decide) (by decide) h50 h56).1
  have c342 (h50 : x50) (h56 : x56) (h52 : ¬ x52) : False := h52 (up 4 6 7 8  (by decide) (by decide) (by decide) (by decide) h50 h56).2
  have c343 (h50 : ¬ x50) (h56 : ¬ x56) (h51 : x51) : False := (down 4 6 7 8  (by decide) (by decide) (by decide) (by decide) h50 h56).1 h51
  have c344 (h50 : ¬ x50) (h56 : ¬ x56) (h52 : x52) : False := (down 4 6 7 8  (by decide) (by decide) (by decide) (by decide) h50 h56).2 h52
  have c345 (h50 : x50) (h51 : x51) (h52 : x52) (h56 : x56) : False := bad 0 4 6 7 8 (anchor 4 6 (by decide) (by decide)) (anchor 4 7 (by decide) (by decide)) (anchor 4 8 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) (anchor 6 8 (by decide) (by decide)) (anchor 7 8 (by decide) (by decide)) h50 h51 h52 h56
  have c346 (h53 : x53) (h56 : x56) (h54 : ¬ x54) : False := h54 (up 5 6 7 8  (by decide) (by decide) (by decide) (by decide) h53 h56).1
  have c347 (h53 : x53) (h56 : x56) (h55 : ¬ x55) : False := h55 (up 5 6 7 8  (by decide) (by decide) (by decide) (by decide) h53 h56).2
  have c348 (h53 : ¬ x53) (h56 : ¬ x56) (h54 : x54) : False := (down 5 6 7 8  (by decide) (by decide) (by decide) (by decide) h53 h56).1 h54
  have c349 (h53 : ¬ x53) (h56 : ¬ x56) (h55 : x55) : False := (down 5 6 7 8  (by decide) (by decide) (by decide) (by decide) h53 h56).2 h55
  have c350 (h53 : x53) (h54 : x54) (h55 : x55) (h56 : x56) : False := bad 0 5 6 7 8 (anchor 5 6 (by decide) (by decide)) (anchor 5 7 (by decide) (by decide)) (anchor 5 8 (by decide) (by decide)) (anchor 6 7 (by decide) (by decide)) (anchor 6 8 (by decide) (by decide)) (anchor 7 8 (by decide) (by decide)) h53 h54 h55 h56
  have c351 (h37 : ¬ x37) (h27 : ¬ x27) (h12 : ¬ x12) (h23 : ¬ x23) (h8 : ¬ x8) (h3 : ¬ x3) (h22 : ¬ x22) (h7 : ¬ x7) (h2 : ¬ x2) (h1 : ¬ x1) : False := bad 5 4 3 2 1 (rev 3 4 5 (by decide) (by decide) h37) (rev 2 4 5 (by decide) (by decide) h27) (rev 1 4 5 (by decide) (by decide) h12) (rev 2 3 5 (by decide) (by decide) h23) (rev 1 3 5 (by decide) (by decide) h8) (rev 1 2 5 (by decide) (by decide) h3) (rev 2 3 4 (by decide) (by decide) h22) (rev 1 3 4 (by decide) (by decide) h7) (rev 1 2 4 (by decide) (by decide) h2) (rev 1 2 3 (by decide) (by decide) h1)
  have c352 (h3 : x3) (h2 : x2) (h1 : x1) (h12 : ¬ x12) (h8 : ¬ x8) (h7 : ¬ x7) (h27 : ¬ x27) (h23 : ¬ x23) (h22 : ¬ x22) (h37 : ¬ x37) : False := bad 1 2 5 4 3 h3 h2 h1 (rot 4 1 5 (rot 5 4 1 (rev 1 4 5 (by decide) (by decide) h12))) (rot 3 1 5 (rot 5 3 1 (rev 1 3 5 (by decide) (by decide) h8))) (rot 3 1 4 (rot 4 3 1 (rev 1 3 4 (by decide) (by decide) h7))) (rot 4 2 5 (rot 5 4 2 (rev 2 4 5 (by decide) (by decide) h27))) (rot 3 2 5 (rot 5 3 2 (rev 2 3 5 (by decide) (by decide) h23))) (rot 3 2 4 (rot 4 3 2 (rev 2 3 4 (by decide) (by decide) h22))) (rev 3 4 5 (by decide) (by decide) h37)
  have c353 (h8 : x8) (h7 : x7) (h1 : ¬ x1) (h12 : ¬ x12) (h3 : ¬ x3) (h2 : ¬ x2) (h37 : ¬ x37) (h23 : x23) (h22 : x22) (h27 : ¬ x27) : False := bad 1 3 5 4 2 h8 h7 (rot 2 1 3 (rot 3 2 1 (rev 1 2 3 (by decide) (by decide) h1))) (rot 4 1 5 (rot 5 4 1 (rev 1 4 5 (by decide) (by decide) h12))) (rot 2 1 5 (rot 5 2 1 (rev 1 2 5 (by decide) (by decide) h3))) (rot 2 1 4 (rot 4 2 1 (rev 1 2 4 (by decide) (by decide) h2))) (rot 4 3 5 (rot 5 4 3 (rev 3 4 5 (by decide) (by decide) h37))) (rot 2 3 5 h23) (rot 2 3 4 h22) (rev 2 4 5 (by decide) (by decide) h27)
  have c354 (h12 : x12) (h7 : ¬ x7) (h2 : ¬ x2) (h8 : ¬ x8) (h3 : ¬ x3) (h1 : ¬ x1) (h37 : x37) (h27 : x27) (h22 : ¬ x22) (h23 : ¬ x23) : False := bad 1 4 5 3 2 h12 (rot 3 1 4 (rot 4 3 1 (rev 1 3 4 (by decide) (by decide) h7))) (rot 2 1 4 (rot 4 2 1 (rev 1 2 4 (by decide) (by decide) h2))) (rot 3 1 5 (rot 5 3 1 (rev 1 3 5 (by decide) (by decide) h8))) (rot 2 1 5 (rot 5 2 1 (rev 1 2 5 (by decide) (by decide) h3))) (rot 2 1 3 (rot 3 2 1 (rev 1 2 3 (by decide) (by decide) h1))) (rot 3 4 5 h37) (rot 2 4 5 h27) (rev 2 3 4 (by decide) (by decide) h22) (rev 2 3 5 (by decide) (by decide) h23)
  have c355 (h38 : ¬ x38) (h28 : ¬ x28) (h13 : ¬ x13) (h24 : ¬ x24) (h9 : ¬ x9) (h4 : ¬ x4) (h22 : ¬ x22) (h7 : ¬ x7) (h2 : ¬ x2) (h1 : ¬ x1) : False := bad 6 4 3 2 1 (rev 3 4 6 (by decide) (by decide) h38) (rev 2 4 6 (by decide) (by decide) h28) (rev 1 4 6 (by decide) (by decide) h13) (rev 2 3 6 (by decide) (by decide) h24) (rev 1 3 6 (by decide) (by decide) h9) (rev 1 2 6 (by decide) (by decide) h4) (rev 2 3 4 (by decide) (by decide) h22) (rev 1 3 4 (by decide) (by decide) h7) (rev 1 2 4 (by decide) (by decide) h2) (rev 1 2 3 (by decide) (by decide) h1)
  have c356 (h4 : x4) (h2 : x2) (h1 : x1) (h13 : ¬ x13) (h9 : ¬ x9) (h7 : ¬ x7) (h28 : ¬ x28) (h24 : ¬ x24) (h22 : ¬ x22) (h38 : ¬ x38) : False := bad 1 2 6 4 3 h4 h2 h1 (rot 4 1 6 (rot 6 4 1 (rev 1 4 6 (by decide) (by decide) h13))) (rot 3 1 6 (rot 6 3 1 (rev 1 3 6 (by decide) (by decide) h9))) (rot 3 1 4 (rot 4 3 1 (rev 1 3 4 (by decide) (by decide) h7))) (rot 4 2 6 (rot 6 4 2 (rev 2 4 6 (by decide) (by decide) h28))) (rot 3 2 6 (rot 6 3 2 (rev 2 3 6 (by decide) (by decide) h24))) (rot 3 2 4 (rot 4 3 2 (rev 2 3 4 (by decide) (by decide) h22))) (rev 3 4 6 (by decide) (by decide) h38)
  have c357 (h9 : x9) (h7 : x7) (h1 : ¬ x1) (h13 : ¬ x13) (h4 : ¬ x4) (h2 : ¬ x2) (h38 : ¬ x38) (h24 : x24) (h22 : x22) (h28 : ¬ x28) : False := bad 1 3 6 4 2 h9 h7 (rot 2 1 3 (rot 3 2 1 (rev 1 2 3 (by decide) (by decide) h1))) (rot 4 1 6 (rot 6 4 1 (rev 1 4 6 (by decide) (by decide) h13))) (rot 2 1 6 (rot 6 2 1 (rev 1 2 6 (by decide) (by decide) h4))) (rot 2 1 4 (rot 4 2 1 (rev 1 2 4 (by decide) (by decide) h2))) (rot 4 3 6 (rot 6 4 3 (rev 3 4 6 (by decide) (by decide) h38))) (rot 2 3 6 h24) (rot 2 3 4 h22) (rev 2 4 6 (by decide) (by decide) h28)
  have c358 (h13 : x13) (h7 : ¬ x7) (h2 : ¬ x2) (h9 : ¬ x9) (h4 : ¬ x4) (h1 : ¬ x1) (h38 : x38) (h28 : x28) (h22 : ¬ x22) (h24 : ¬ x24) : False := bad 1 4 6 3 2 h13 (rot 3 1 4 (rot 4 3 1 (rev 1 3 4 (by decide) (by decide) h7))) (rot 2 1 4 (rot 4 2 1 (rev 1 2 4 (by decide) (by decide) h2))) (rot 3 1 6 (rot 6 3 1 (rev 1 3 6 (by decide) (by decide) h9))) (rot 2 1 6 (rot 6 2 1 (rev 1 2 6 (by decide) (by decide) h4))) (rot 2 1 3 (rot 3 2 1 (rev 1 2 3 (by decide) (by decide) h1))) (rot 3 4 6 h38) (rot 2 4 6 h28) (rev 2 3 4 (by decide) (by decide) h22) (rev 2 3 6 (by decide) (by decide) h24)
  have c359 (h39 : ¬ x39) (h29 : ¬ x29) (h14 : ¬ x14) (h25 : ¬ x25) (h10 : ¬ x10) (h5 : ¬ x5) (h22 : ¬ x22) (h7 : ¬ x7) (h2 : ¬ x2) (h1 : ¬ x1) : False := bad 7 4 3 2 1 (rev 3 4 7 (by decide) (by decide) h39) (rev 2 4 7 (by decide) (by decide) h29) (rev 1 4 7 (by decide) (by decide) h14) (rev 2 3 7 (by decide) (by decide) h25) (rev 1 3 7 (by decide) (by decide) h10) (rev 1 2 7 (by decide) (by decide) h5) (rev 2 3 4 (by decide) (by decide) h22) (rev 1 3 4 (by decide) (by decide) h7) (rev 1 2 4 (by decide) (by decide) h2) (rev 1 2 3 (by decide) (by decide) h1)
  have c363 (h40 : ¬ x40) (h30 : ¬ x30) (h15 : ¬ x15) (h26 : ¬ x26) (h11 : ¬ x11) (h6 : ¬ x6) (h22 : ¬ x22) (h7 : ¬ x7) (h2 : ¬ x2) (h1 : ¬ x1) : False := bad 8 4 3 2 1 (rev 3 4 8 (by decide) (by decide) h40) (rev 2 4 8 (by decide) (by decide) h30) (rev 1 4 8 (by decide) (by decide) h15) (rev 2 3 8 (by decide) (by decide) h26) (rev 1 3 8 (by decide) (by decide) h11) (rev 1 2 8 (by decide) (by decide) h6) (rev 2 3 4 (by decide) (by decide) h22) (rev 1 3 4 (by decide) (by decide) h7) (rev 1 2 4 (by decide) (by decide) h2) (rev 1 2 3 (by decide) (by decide) h1)
  have c367 (h41 : ¬ x41) (h31 : ¬ x31) (h16 : ¬ x16) (h24 : ¬ x24) (h9 : ¬ x9) (h4 : ¬ x4) (h23 : ¬ x23) (h8 : ¬ x8) (h3 : ¬ x3) (h1 : ¬ x1) : False := bad 6 5 3 2 1 (rev 3 5 6 (by decide) (by decide) h41) (rev 2 5 6 (by decide) (by decide) h31) (rev 1 5 6 (by decide) (by decide) h16) (rev 2 3 6 (by decide) (by decide) h24) (rev 1 3 6 (by decide) (by decide) h9) (rev 1 2 6 (by decide) (by decide) h4) (rev 2 3 5 (by decide) (by decide) h23) (rev 1 3 5 (by decide) (by decide) h8) (rev 1 2 5 (by decide) (by decide) h3) (rev 1 2 3 (by decide) (by decide) h1)
  have c370 (h16 : x16) (h8 : ¬ x8) (h3 : ¬ x3) (h9 : ¬ x9) (h4 : ¬ x4) (h1 : ¬ x1) (h41 : x41) (h31 : x31) (h23 : ¬ x23) (h24 : ¬ x24) : False := bad 1 5 6 3 2 h16 (rot 3 1 5 (rot 5 3 1 (rev 1 3 5 (by decide) (by decide) h8))) (rot 2 1 5 (rot 5 2 1 (rev 1 2 5 (by decide) (by decide) h3))) (rot 3 1 6 (rot 6 3 1 (rev 1 3 6 (by decide) (by decide) h9))) (rot 2 1 6 (rot 6 2 1 (rev 1 2 6 (by decide) (by decide) h4))) (rot 2 1 3 (rot 3 2 1 (rev 1 2 3 (by decide) (by decide) h1))) (rot 3 5 6 h41) (rot 2 5 6 h31) (rev 2 3 5 (by decide) (by decide) h23) (rev 2 3 6 (by decide) (by decide) h24)
  have c371 (h42 : ¬ x42) (h32 : ¬ x32) (h17 : ¬ x17) (h25 : ¬ x25) (h10 : ¬ x10) (h5 : ¬ x5) (h23 : ¬ x23) (h8 : ¬ x8) (h3 : ¬ x3) (h1 : ¬ x1) : False := bad 7 5 3 2 1 (rev 3 5 7 (by decide) (by decide) h42) (rev 2 5 7 (by decide) (by decide) h32) (rev 1 5 7 (by decide) (by decide) h17) (rev 2 3 7 (by decide) (by decide) h25) (rev 1 3 7 (by decide) (by decide) h10) (rev 1 2 7 (by decide) (by decide) h5) (rev 2 3 5 (by decide) (by decide) h23) (rev 1 3 5 (by decide) (by decide) h8) (rev 1 2 5 (by decide) (by decide) h3) (rev 1 2 3 (by decide) (by decide) h1)
  have c374 (h17 : x17) (h8 : ¬ x8) (h3 : ¬ x3) (h10 : ¬ x10) (h5 : ¬ x5) (h1 : ¬ x1) (h42 : x42) (h32 : x32) (h23 : ¬ x23) (h25 : ¬ x25) : False := bad 1 5 7 3 2 h17 (rot 3 1 5 (rot 5 3 1 (rev 1 3 5 (by decide) (by decide) h8))) (rot 2 1 5 (rot 5 2 1 (rev 1 2 5 (by decide) (by decide) h3))) (rot 3 1 7 (rot 7 3 1 (rev 1 3 7 (by decide) (by decide) h10))) (rot 2 1 7 (rot 7 2 1 (rev 1 2 7 (by decide) (by decide) h5))) (rot 2 1 3 (rot 3 2 1 (rev 1 2 3 (by decide) (by decide) h1))) (rot 3 5 7 h42) (rot 2 5 7 h32) (rev 2 3 5 (by decide) (by decide) h23) (rev 2 3 7 (by decide) (by decide) h25)
  have c375 (h43 : ¬ x43) (h33 : ¬ x33) (h18 : ¬ x18) (h26 : ¬ x26) (h11 : ¬ x11) (h6 : ¬ x6) (h23 : ¬ x23) (h8 : ¬ x8) (h3 : ¬ x3) (h1 : ¬ x1) : False := bad 8 5 3 2 1 (rev 3 5 8 (by decide) (by decide) h43) (rev 2 5 8 (by decide) (by decide) h33) (rev 1 5 8 (by decide) (by decide) h18) (rev 2 3 8 (by decide) (by decide) h26) (rev 1 3 8 (by decide) (by decide) h11) (rev 1 2 8 (by decide) (by decide) h6) (rev 2 3 5 (by decide) (by decide) h23) (rev 1 3 5 (by decide) (by decide) h8) (rev 1 2 5 (by decide) (by decide) h3) (rev 1 2 3 (by decide) (by decide) h1)
  have c383 (h45 : ¬ x45) (h35 : ¬ x35) (h20 : ¬ x20) (h26 : ¬ x26) (h11 : ¬ x11) (h6 : ¬ x6) (h24 : ¬ x24) (h9 : ¬ x9) (h4 : ¬ x4) (h1 : ¬ x1) : False := bad 8 6 3 2 1 (rev 3 6 8 (by decide) (by decide) h45) (rev 2 6 8 (by decide) (by decide) h35) (rev 1 6 8 (by decide) (by decide) h20) (rev 2 3 8 (by decide) (by decide) h26) (rev 1 3 8 (by decide) (by decide) h11) (rev 1 2 8 (by decide) (by decide) h6) (rev 2 3 6 (by decide) (by decide) h24) (rev 1 3 6 (by decide) (by decide) h9) (rev 1 2 6 (by decide) (by decide) h4) (rev 1 2 3 (by decide) (by decide) h1)
  have c387 (h46 : ¬ x46) (h36 : ¬ x36) (h21 : ¬ x21) (h26 : ¬ x26) (h11 : ¬ x11) (h6 : ¬ x6) (h25 : ¬ x25) (h10 : ¬ x10) (h5 : ¬ x5) (h1 : ¬ x1) : False := bad 8 7 3 2 1 (rev 3 7 8 (by decide) (by decide) h46) (rev 2 7 8 (by decide) (by decide) h36) (rev 1 7 8 (by decide) (by decide) h21) (rev 2 3 8 (by decide) (by decide) h26) (rev 1 3 8 (by decide) (by decide) h11) (rev 1 2 8 (by decide) (by decide) h6) (rev 2 3 7 (by decide) (by decide) h25) (rev 1 3 7 (by decide) (by decide) h10) (rev 1 2 7 (by decide) (by decide) h5) (rev 1 2 3 (by decide) (by decide) h1)
  have c392 (h4 : x4) (h3 : x3) (h2 : x2) (h16 : ¬ x16) (h13 : ¬ x13) (h12 : ¬ x12) (h31 : ¬ x31) (h28 : ¬ x28) (h27 : ¬ x27) (h47 : ¬ x47) : False := bad 1 2 6 5 4 h4 h3 h2 (rot 5 1 6 (rot 6 5 1 (rev 1 5 6 (by decide) (by decide) h16))) (rot 4 1 6 (rot 6 4 1 (rev 1 4 6 (by decide) (by decide) h13))) (rot 4 1 5 (rot 5 4 1 (rev 1 4 5 (by decide) (by decide) h12))) (rot 5 2 6 (rot 6 5 2 (rev 2 5 6 (by decide) (by decide) h31))) (rot 4 2 6 (rot 6 4 2 (rev 2 4 6 (by decide) (by decide) h28))) (rot 4 2 5 (rot 5 4 2 (rev 2 4 5 (by decide) (by decide) h27))) (rev 4 5 6 (by decide) (by decide) h47)
  have c399 (h49 : ¬ x49) (h33 : ¬ x33) (h18 : ¬ x18) (h30 : ¬ x30) (h15 : ¬ x15) (h6 : ¬ x6) (h27 : ¬ x27) (h12 : ¬ x12) (h3 : ¬ x3) (h2 : ¬ x2) : False := bad 8 5 4 2 1 (rev 4 5 8 (by decide) (by decide) h49) (rev 2 5 8 (by decide) (by decide) h33) (rev 1 5 8 (by decide) (by decide) h18) (rev 2 4 8 (by decide) (by decide) h30) (rev 1 4 8 (by decide) (by decide) h15) (rev 1 2 8 (by decide) (by decide) h6) (rev 2 4 5 (by decide) (by decide) h27) (rev 1 4 5 (by decide) (by decide) h12) (rev 1 2 5 (by decide) (by decide) h3) (rev 1 2 4 (by decide) (by decide) h2)
  have c406 (h19 : x19) (h13 : ¬ x13) (h4 : ¬ x4) (h14 : ¬ x14) (h5 : ¬ x5) (h2 : ¬ x2) (h50 : x50) (h34 : x34) (h28 : ¬ x28) (h29 : ¬ x29) : False := bad 1 6 7 4 2 h19 (rot 4 1 6 (rot 6 4 1 (rev 1 4 6 (by decide) (by decide) h13))) (rot 2 1 6 (rot 6 2 1 (rev 1 2 6 (by decide) (by decide) h4))) (rot 4 1 7 (rot 7 4 1 (rev 1 4 7 (by decide) (by decide) h14))) (rot 2 1 7 (rot 7 2 1 (rev 1 2 7 (by decide) (by decide) h5))) (rot 2 1 4 (rot 4 2 1 (rev 1 2 4 (by decide) (by decide) h2))) (rot 4 6 7 h50) (rot 2 6 7 h34) (rev 2 4 6 (by decide) (by decide) h28) (rev 2 4 7 (by decide) (by decide) h29)
  have c411 (h52 : ¬ x52) (h36 : ¬ x36) (h21 : ¬ x21) (h30 : ¬ x30) (h15 : ¬ x15) (h6 : ¬ x6) (h29 : ¬ x29) (h14 : ¬ x14) (h5 : ¬ x5) (h2 : ¬ x2) : False := bad 8 7 4 2 1 (rev 4 7 8 (by decide) (by decide) h52) (rev 2 7 8 (by decide) (by decide) h36) (rev 1 7 8 (by decide) (by decide) h21) (rev 2 4 8 (by decide) (by decide) h30) (rev 1 4 8 (by decide) (by decide) h15) (rev 1 2 8 (by decide) (by decide) h6) (rev 2 4 7 (by decide) (by decide) h29) (rev 1 4 7 (by decide) (by decide) h14) (rev 1 2 7 (by decide) (by decide) h5) (rev 1 2 4 (by decide) (by decide) h2)
  have c423 (h55 : ¬ x55) (h36 : ¬ x36) (h21 : ¬ x21) (h33 : ¬ x33) (h18 : ¬ x18) (h6 : ¬ x6) (h32 : ¬ x32) (h17 : ¬ x17) (h5 : ¬ x5) (h3 : ¬ x3) : False := bad 8 7 5 2 1 (rev 5 7 8 (by decide) (by decide) h55) (rev 2 7 8 (by decide) (by decide) h36) (rev 1 7 8 (by decide) (by decide) h21) (rev 2 5 8 (by decide) (by decide) h33) (rev 1 5 8 (by decide) (by decide) h18) (rev 1 2 8 (by decide) (by decide) h6) (rev 2 5 7 (by decide) (by decide) h32) (rev 1 5 7 (by decide) (by decide) h17) (rev 1 2 7 (by decide) (by decide) h5) (rev 1 2 5 (by decide) (by decide) h3)
  have c427 (h56 : ¬ x56) (h36 : ¬ x36) (h21 : ¬ x21) (h35 : ¬ x35) (h20 : ¬ x20) (h6 : ¬ x6) (h34 : ¬ x34) (h19 : ¬ x19) (h5 : ¬ x5) (h4 : ¬ x4) : False := bad 8 7 6 2 1 (rev 6 7 8 (by decide) (by decide) h56) (rev 2 7 8 (by decide) (by decide) h36) (rev 1 7 8 (by decide) (by decide) h21) (rev 2 6 8 (by decide) (by decide) h35) (rev 1 6 8 (by decide) (by decide) h20) (rev 1 2 8 (by decide) (by decide) h6) (rev 2 6 7 (by decide) (by decide) h34) (rev 1 6 7 (by decide) (by decide) h19) (rev 1 2 7 (by decide) (by decide) h5) (rev 1 2 6 (by decide) (by decide) h4)
  have c437 (h14 : x14) (h12 : x12) (h7 : ¬ x7) (h17 : ¬ x17) (h10 : ¬ x10) (h8 : ¬ x8) (h48 : ¬ x48) (h39 : x39) (h37 : x37) (h42 : ¬ x42) : False := bad 1 4 7 5 3 h14 h12 (rot 3 1 4 (rot 4 3 1 (rev 1 3 4 (by decide) (by decide) h7))) (rot 5 1 7 (rot 7 5 1 (rev 1 5 7 (by decide) (by decide) h17))) (rot 3 1 7 (rot 7 3 1 (rev 1 3 7 (by decide) (by decide) h10))) (rot 3 1 5 (rot 5 3 1 (rev 1 3 5 (by decide) (by decide) h8))) (rot 5 4 7 (rot 7 5 4 (rev 4 5 7 (by decide) (by decide) h48))) (rot 3 4 7 h39) (rot 3 4 5 h37) (rev 3 5 7 (by decide) (by decide) h42)
  have c455 (h53 : ¬ x53) (h44 : ¬ x44) (h19 : ¬ x19) (h42 : ¬ x42) (h17 : ¬ x17) (h10 : ¬ x10) (h41 : ¬ x41) (h16 : ¬ x16) (h9 : ¬ x9) (h8 : ¬ x8) : False := bad 7 6 5 3 1 (rev 5 6 7 (by decide) (by decide) h53) (rev 3 6 7 (by decide) (by decide) h44) (rev 1 6 7 (by decide) (by decide) h19) (rev 3 5 7 (by decide) (by decide) h42) (rev 1 5 7 (by decide) (by decide) h17) (rev 1 3 7 (by decide) (by decide) h10) (rev 3 5 6 (by decide) (by decide) h41) (rev 1 5 6 (by decide) (by decide) h16) (rev 1 3 6 (by decide) (by decide) h9) (rev 1 3 5 (by decide) (by decide) h8)
  have c457 (h17 : x17) (h16 : x16) (h8 : ¬ x8) (h19 : ¬ x19) (h10 : ¬ x10) (h9 : ¬ x9) (h53 : ¬ x53) (h42 : x42) (h41 : x41) (h44 : ¬ x44) : False := bad 1 5 7 6 3 h17 h16 (rot 3 1 5 (rot 5 3 1 (rev 1 3 5 (by decide) (by decide) h8))) (rot 6 1 7 (rot 7 6 1 (rev 1 6 7 (by decide) (by decide) h19))) (rot 3 1 7 (rot 7 3 1 (rev 1 3 7 (by decide) (by decide) h10))) (rot 3 1 6 (rot 6 3 1 (rev 1 3 6 (by decide) (by decide) h9))) (rot 6 5 7 (rot 7 6 5 (rev 5 6 7 (by decide) (by decide) h53))) (rot 3 5 7 h42) (rot 3 5 6 h41) (rev 3 6 7 (by decide) (by decide) h44)
  have c465 (h18 : x18) (h17 : x17) (h8 : ¬ x8) (h21 : ¬ x21) (h11 : ¬ x11) (h10 : ¬ x10) (h55 : ¬ x55) (h43 : x43) (h42 : x42) (h46 : ¬ x46) : False := bad 1 5 8 7 3 h18 h17 (rot 3 1 5 (rot 5 3 1 (rev 1 3 5 (by decide) (by decide) h8))) (rot 7 1 8 (rot 8 7 1 (rev 1 7 8 (by decide) (by decide) h21))) (rot 3 1 8 (rot 8 3 1 (rev 1 3 8 (by decide) (by decide) h11))) (rot 3 1 7 (rot 7 3 1 (rev 1 3 7 (by decide) (by decide) h10))) (rot 7 5 8 (rot 8 7 5 (rev 5 7 8 (by decide) (by decide) h55))) (rot 3 5 8 h43) (rot 3 5 7 h42) (rev 3 7 8 (by decide) (by decide) h46)
  have c467 (h56 : ¬ x56) (h46 : ¬ x46) (h21 : ¬ x21) (h45 : ¬ x45) (h20 : ¬ x20) (h11 : ¬ x11) (h44 : ¬ x44) (h19 : ¬ x19) (h10 : ¬ x10) (h9 : ¬ x9) : False := bad 8 7 6 3 1 (rev 6 7 8 (by decide) (by decide) h56) (rev 3 7 8 (by decide) (by decide) h46) (rev 1 7 8 (by decide) (by decide) h21) (rev 3 6 8 (by decide) (by decide) h45) (rev 1 6 8 (by decide) (by decide) h20) (rev 1 3 8 (by decide) (by decide) h11) (rev 3 6 7 (by decide) (by decide) h44) (rev 1 6 7 (by decide) (by decide) h19) (rev 1 3 7 (by decide) (by decide) h10) (rev 1 3 6 (by decide) (by decide) h9)
  have c471 (h53 : ¬ x53) (h50 : ¬ x50) (h19 : ¬ x19) (h48 : ¬ x48) (h17 : ¬ x17) (h14 : ¬ x14) (h47 : ¬ x47) (h16 : ¬ x16) (h13 : ¬ x13) (h12 : ¬ x12) : False := bad 7 6 5 4 1 (rev 5 6 7 (by decide) (by decide) h53) (rev 4 6 7 (by decide) (by decide) h50) (rev 1 6 7 (by decide) (by decide) h19) (rev 4 5 7 (by decide) (by decide) h48) (rev 1 5 7 (by decide) (by decide) h17) (rev 1 4 7 (by decide) (by decide) h14) (rev 4 5 6 (by decide) (by decide) h47) (rev 1 5 6 (by decide) (by decide) h16) (rev 1 4 6 (by decide) (by decide) h13) (rev 1 4 5 (by decide) (by decide) h12)
  have c475 (h54 : ¬ x54) (h51 : ¬ x51) (h20 : ¬ x20) (h49 : ¬ x49) (h18 : ¬ x18) (h15 : ¬ x15) (h47 : ¬ x47) (h16 : ¬ x16) (h13 : ¬ x13) (h12 : ¬ x12) : False := bad 8 6 5 4 1 (rev 5 6 8 (by decide) (by decide) h54) (rev 4 6 8 (by decide) (by decide) h51) (rev 1 6 8 (by decide) (by decide) h20) (rev 4 5 8 (by decide) (by decide) h49) (rev 1 5 8 (by decide) (by decide) h18) (rev 1 4 8 (by decide) (by decide) h15) (rev 4 5 6 (by decide) (by decide) h47) (rev 1 5 6 (by decide) (by decide) h16) (rev 1 4 6 (by decide) (by decide) h13) (rev 1 4 5 (by decide) (by decide) h12)
  have c483 (h56 : ¬ x56) (h52 : ¬ x52) (h21 : ¬ x21) (h51 : ¬ x51) (h20 : ¬ x20) (h15 : ¬ x15) (h50 : ¬ x50) (h19 : ¬ x19) (h14 : ¬ x14) (h13 : ¬ x13) : False := bad 8 7 6 4 1 (rev 6 7 8 (by decide) (by decide) h56) (rev 4 7 8 (by decide) (by decide) h52) (rev 1 7 8 (by decide) (by decide) h21) (rev 4 6 8 (by decide) (by decide) h51) (rev 1 6 8 (by decide) (by decide) h20) (rev 1 4 8 (by decide) (by decide) h15) (rev 4 6 7 (by decide) (by decide) h50) (rev 1 6 7 (by decide) (by decide) h19) (rev 1 4 7 (by decide) (by decide) h14) (rev 1 4 6 (by decide) (by decide) h13)
  have c487 (h56 : ¬ x56) (h55 : ¬ x55) (h21 : ¬ x21) (h54 : ¬ x54) (h20 : ¬ x20) (h18 : ¬ x18) (h53 : ¬ x53) (h19 : ¬ x19) (h17 : ¬ x17) (h16 : ¬ x16) : False := bad 8 7 6 5 1 (rev 6 7 8 (by decide) (by decide) h56) (rev 5 7 8 (by decide) (by decide) h55) (rev 1 7 8 (by decide) (by decide) h21) (rev 5 6 8 (by decide) (by decide) h54) (rev 1 6 8 (by decide) (by decide) h20) (rev 1 5 8 (by decide) (by decide) h18) (rev 5 6 7 (by decide) (by decide) h53) (rev 1 6 7 (by decide) (by decide) h19) (rev 1 5 7 (by decide) (by decide) h17) (rev 1 5 6 (by decide) (by decide) h16)
  have c491 (h47 : ¬ x47) (h41 : ¬ x41) (h31 : ¬ x31) (h38 : ¬ x38) (h28 : ¬ x28) (h24 : ¬ x24) (h37 : ¬ x37) (h27 : ¬ x27) (h23 : ¬ x23) (h22 : ¬ x22) : False := bad 6 5 4 3 2 (rev 4 5 6 (by decide) (by decide) h47) (rev 3 5 6 (by decide) (by decide) h41) (rev 2 5 6 (by decide) (by decide) h31) (rev 3 4 6 (by decide) (by decide) h38) (rev 2 4 6 (by decide) (by decide) h28) (rev 2 3 6 (by decide) (by decide) h24) (rev 3 4 5 (by decide) (by decide) h37) (rev 2 4 5 (by decide) (by decide) h27) (rev 2 3 5 (by decide) (by decide) h23) (rev 2 3 4 (by decide) (by decide) h22)
  have c492 (h24 : x24) (h23 : x23) (h22 : x22) (h31 : ¬ x31) (h28 : ¬ x28) (h27 : ¬ x27) (h41 : ¬ x41) (h38 : ¬ x38) (h37 : ¬ x37) (h47 : ¬ x47) : False := bad 2 3 6 5 4 h24 h23 h22 (rot 5 2 6 (rot 6 5 2 (rev 2 5 6 (by decide) (by decide) h31))) (rot 4 2 6 (rot 6 4 2 (rev 2 4 6 (by decide) (by decide) h28))) (rot 4 2 5 (rot 5 4 2 (rev 2 4 5 (by decide) (by decide) h27))) (rot 5 3 6 (rot 6 5 3 (rev 3 5 6 (by decide) (by decide) h41))) (rot 4 3 6 (rot 6 4 3 (rev 3 4 6 (by decide) (by decide) h38))) (rot 4 3 5 (rot 5 4 3 (rev 3 4 5 (by decide) (by decide) h37))) (rev 4 5 6 (by decide) (by decide) h47)
  have c493 (h28 : x28) (h27 : x27) (h22 : ¬ x22) (h31 : ¬ x31) (h24 : ¬ x24) (h23 : ¬ x23) (h47 : ¬ x47) (h38 : x38) (h37 : x37) (h41 : ¬ x41) : False := bad 2 4 6 5 3 h28 h27 (rot 3 2 4 (rot 4 3 2 (rev 2 3 4 (by decide) (by decide) h22))) (rot 5 2 6 (rot 6 5 2 (rev 2 5 6 (by decide) (by decide) h31))) (rot 3 2 6 (rot 6 3 2 (rev 2 3 6 (by decide) (by decide) h24))) (rot 3 2 5 (rot 5 3 2 (rev 2 3 5 (by decide) (by decide) h23))) (rot 5 4 6 (rot 6 5 4 (rev 4 5 6 (by decide) (by decide) h47))) (rot 3 4 6 h38) (rot 3 4 5 h37) (rev 3 5 6 (by decide) (by decide) h41)
  have c494 (h31 : x31) (h27 : ¬ x27) (h23 : ¬ x23) (h28 : ¬ x28) (h24 : ¬ x24) (h22 : ¬ x22) (h47 : x47) (h41 : x41) (h37 : ¬ x37) (h38 : ¬ x38) : False := bad 2 5 6 4 3 h31 (rot 4 2 5 (rot 5 4 2 (rev 2 4 5 (by decide) (by decide) h27))) (rot 3 2 5 (rot 5 3 2 (rev 2 3 5 (by decide) (by decide) h23))) (rot 4 2 6 (rot 6 4 2 (rev 2 4 6 (by decide) (by decide) h28))) (rot 3 2 6 (rot 6 3 2 (rev 2 3 6 (by decide) (by decide) h24))) (rot 3 2 4 (rot 4 3 2 (rev 2 3 4 (by decide) (by decide) h22))) (rot 4 5 6 h47) (rot 3 5 6 h41) (rev 3 4 5 (by decide) (by decide) h37) (rev 3 4 6 (by decide) (by decide) h38)
  have c495 (h48 : ¬ x48) (h42 : ¬ x42) (h32 : ¬ x32) (h39 : ¬ x39) (h29 : ¬ x29) (h25 : ¬ x25) (h37 : ¬ x37) (h27 : ¬ x27) (h23 : ¬ x23) (h22 : ¬ x22) : False := bad 7 5 4 3 2 (rev 4 5 7 (by decide) (by decide) h48) (rev 3 5 7 (by decide) (by decide) h42) (rev 2 5 7 (by decide) (by decide) h32) (rev 3 4 7 (by decide) (by decide) h39) (rev 2 4 7 (by decide) (by decide) h29) (rev 2 3 7 (by decide) (by decide) h25) (rev 3 4 5 (by decide) (by decide) h37) (rev 2 4 5 (by decide) (by decide) h27) (rev 2 3 5 (by decide) (by decide) h23) (rev 2 3 4 (by decide) (by decide) h22)
  have c496 (h25 : x25) (h23 : x23) (h22 : x22) (h32 : ¬ x32) (h29 : ¬ x29) (h27 : ¬ x27) (h42 : ¬ x42) (h39 : ¬ x39) (h37 : ¬ x37) (h48 : ¬ x48) : False := bad 2 3 7 5 4 h25 h23 h22 (rot 5 2 7 (rot 7 5 2 (rev 2 5 7 (by decide) (by decide) h32))) (rot 4 2 7 (rot 7 4 2 (rev 2 4 7 (by decide) (by decide) h29))) (rot 4 2 5 (rot 5 4 2 (rev 2 4 5 (by decide) (by decide) h27))) (rot 5 3 7 (rot 7 5 3 (rev 3 5 7 (by decide) (by decide) h42))) (rot 4 3 7 (rot 7 4 3 (rev 3 4 7 (by decide) (by decide) h39))) (rot 4 3 5 (rot 5 4 3 (rev 3 4 5 (by decide) (by decide) h37))) (rev 4 5 7 (by decide) (by decide) h48)
  have c497 (h29 : x29) (h27 : x27) (h22 : ¬ x22) (h32 : ¬ x32) (h25 : ¬ x25) (h23 : ¬ x23) (h48 : ¬ x48) (h39 : x39) (h37 : x37) (h42 : ¬ x42) : False := bad 2 4 7 5 3 h29 h27 (rot 3 2 4 (rot 4 3 2 (rev 2 3 4 (by decide) (by decide) h22))) (rot 5 2 7 (rot 7 5 2 (rev 2 5 7 (by decide) (by decide) h32))) (rot 3 2 7 (rot 7 3 2 (rev 2 3 7 (by decide) (by decide) h25))) (rot 3 2 5 (rot 5 3 2 (rev 2 3 5 (by decide) (by decide) h23))) (rot 5 4 7 (rot 7 5 4 (rev 4 5 7 (by decide) (by decide) h48))) (rot 3 4 7 h39) (rot 3 4 5 h37) (rev 3 5 7 (by decide) (by decide) h42)
  have c503 (h50 : ¬ x50) (h44 : ¬ x44) (h34 : ¬ x34) (h39 : ¬ x39) (h29 : ¬ x29) (h25 : ¬ x25) (h38 : ¬ x38) (h28 : ¬ x28) (h24 : ¬ x24) (h22 : ¬ x22) : False := bad 7 6 4 3 2 (rev 4 6 7 (by decide) (by decide) h50) (rev 3 6 7 (by decide) (by decide) h44) (rev 2 6 7 (by decide) (by decide) h34) (rev 3 4 7 (by decide) (by decide) h39) (rev 2 4 7 (by decide) (by decide) h29) (rev 2 3 7 (by decide) (by decide) h25) (rev 3 4 6 (by decide) (by decide) h38) (rev 2 4 6 (by decide) (by decide) h28) (rev 2 3 6 (by decide) (by decide) h24) (rev 2 3 4 (by decide) (by decide) h22)
  have c504 (h25 : x25) (h24 : x24) (h22 : x22) (h34 : ¬ x34) (h29 : ¬ x29) (h28 : ¬ x28) (h44 : ¬ x44) (h39 : ¬ x39) (h38 : ¬ x38) (h50 : ¬ x50) : False := bad 2 3 7 6 4 h25 h24 h22 (rot 6 2 7 (rot 7 6 2 (rev 2 6 7 (by decide) (by decide) h34))) (rot 4 2 7 (rot 7 4 2 (rev 2 4 7 (by decide) (by decide) h29))) (rot 4 2 6 (rot 6 4 2 (rev 2 4 6 (by decide) (by decide) h28))) (rot 6 3 7 (rot 7 6 3 (rev 3 6 7 (by decide) (by decide) h44))) (rot 4 3 7 (rot 7 4 3 (rev 3 4 7 (by decide) (by decide) h39))) (rot 4 3 6 (rot 6 4 3 (rev 3 4 6 (by decide) (by decide) h38))) (rev 4 6 7 (by decide) (by decide) h50)
  have c505 (h29 : x29) (h28 : x28) (h22 : ¬ x22) (h34 : ¬ x34) (h25 : ¬ x25) (h24 : ¬ x24) (h50 : ¬ x50) (h39 : x39) (h38 : x38) (h44 : ¬ x44) : False := bad 2 4 7 6 3 h29 h28 (rot 3 2 4 (rot 4 3 2 (rev 2 3 4 (by decide) (by decide) h22))) (rot 6 2 7 (rot 7 6 2 (rev 2 6 7 (by decide) (by decide) h34))) (rot 3 2 7 (rot 7 3 2 (rev 2 3 7 (by decide) (by decide) h25))) (rot 3 2 6 (rot 6 3 2 (rev 2 3 6 (by decide) (by decide) h24))) (rot 6 4 7 (rot 7 6 4 (rev 4 6 7 (by decide) (by decide) h50))) (rot 3 4 7 h39) (rot 3 4 6 h38) (rev 3 6 7 (by decide) (by decide) h44)
  have c506 (h34 : x34) (h28 : ¬ x28) (h24 : ¬ x24) (h29 : ¬ x29) (h25 : ¬ x25) (h22 : ¬ x22) (h50 : x50) (h44 : x44) (h38 : ¬ x38) (h39 : ¬ x39) : False := bad 2 6 7 4 3 h34 (rot 4 2 6 (rot 6 4 2 (rev 2 4 6 (by decide) (by decide) h28))) (rot 3 2 6 (rot 6 3 2 (rev 2 3 6 (by decide) (by decide) h24))) (rot 4 2 7 (rot 7 4 2 (rev 2 4 7 (by decide) (by decide) h29))) (rot 3 2 7 (rot 7 3 2 (rev 2 3 7 (by decide) (by decide) h25))) (rot 3 2 4 (rot 4 3 2 (rev 2 3 4 (by decide) (by decide) h22))) (rot 4 6 7 h50) (rot 3 6 7 h44) (rev 3 4 6 (by decide) (by decide) h38) (rev 3 4 7 (by decide) (by decide) h39)
  have c507 (h51 : ¬ x51) (h45 : ¬ x45) (h35 : ¬ x35) (h40 : ¬ x40) (h30 : ¬ x30) (h26 : ¬ x26) (h38 : ¬ x38) (h28 : ¬ x28) (h24 : ¬ x24) (h22 : ¬ x22) : False := bad 8 6 4 3 2 (rev 4 6 8 (by decide) (by decide) h51) (rev 3 6 8 (by decide) (by decide) h45) (rev 2 6 8 (by decide) (by decide) h35) (rev 3 4 8 (by decide) (by decide) h40) (rev 2 4 8 (by decide) (by decide) h30) (rev 2 3 8 (by decide) (by decide) h26) (rev 3 4 6 (by decide) (by decide) h38) (rev 2 4 6 (by decide) (by decide) h28) (rev 2 3 6 (by decide) (by decide) h24) (rev 2 3 4 (by decide) (by decide) h22)
  have c511 (h52 : ¬ x52) (h46 : ¬ x46) (h36 : ¬ x36) (h40 : ¬ x40) (h30 : ¬ x30) (h26 : ¬ x26) (h39 : ¬ x39) (h29 : ¬ x29) (h25 : ¬ x25) (h22 : ¬ x22) : False := bad 8 7 4 3 2 (rev 4 7 8 (by decide) (by decide) h52) (rev 3 7 8 (by decide) (by decide) h46) (rev 2 7 8 (by decide) (by decide) h36) (rev 3 4 8 (by decide) (by decide) h40) (rev 2 4 8 (by decide) (by decide) h30) (rev 2 3 8 (by decide) (by decide) h26) (rev 3 4 7 (by decide) (by decide) h39) (rev 2 4 7 (by decide) (by decide) h29) (rev 2 3 7 (by decide) (by decide) h25) (rev 2 3 4 (by decide) (by decide) h22)
  have c515 (h53 : ¬ x53) (h44 : ¬ x44) (h34 : ¬ x34) (h42 : ¬ x42) (h32 : ¬ x32) (h25 : ¬ x25) (h41 : ¬ x41) (h31 : ¬ x31) (h24 : ¬ x24) (h23 : ¬ x23) : False := bad 7 6 5 3 2 (rev 5 6 7 (by decide) (by decide) h53) (rev 3 6 7 (by decide) (by decide) h44) (rev 2 6 7 (by decide) (by decide) h34) (rev 3 5 7 (by decide) (by decide) h42) (rev 2 5 7 (by decide) (by decide) h32) (rev 2 3 7 (by decide) (by decide) h25) (rev 3 5 6 (by decide) (by decide) h41) (rev 2 5 6 (by decide) (by decide) h31) (rev 2 3 6 (by decide) (by decide) h24) (rev 2 3 5 (by decide) (by decide) h23)
  have c516 (h25 : x25) (h24 : x24) (h23 : x23) (h34 : ¬ x34) (h32 : ¬ x32) (h31 : ¬ x31) (h44 : ¬ x44) (h42 : ¬ x42) (h41 : ¬ x41) (h53 : ¬ x53) : False := bad 2 3 7 6 5 h25 h24 h23 (rot 6 2 7 (rot 7 6 2 (rev 2 6 7 (by decide) (by decide) h34))) (rot 5 2 7 (rot 7 5 2 (rev 2 5 7 (by decide) (by decide) h32))) (rot 5 2 6 (rot 6 5 2 (rev 2 5 6 (by decide) (by decide) h31))) (rot 6 3 7 (rot 7 6 3 (rev 3 6 7 (by decide) (by decide) h44))) (rot 5 3 7 (rot 7 5 3 (rev 3 5 7 (by decide) (by decide) h42))) (rot 5 3 6 (rot 6 5 3 (rev 3 5 6 (by decide) (by decide) h41))) (rev 5 6 7 (by decide) (by decide) h53)
  have c517 (h32 : x32) (h31 : x31) (h23 : ¬ x23) (h34 : ¬ x34) (h25 : ¬ x25) (h24 : ¬ x24) (h53 : ¬ x53) (h42 : x42) (h41 : x41) (h44 : ¬ x44) : False := bad 2 5 7 6 3 h32 h31 (rot 3 2 5 (rot 5 3 2 (rev 2 3 5 (by decide) (by decide) h23))) (rot 6 2 7 (rot 7 6 2 (rev 2 6 7 (by decide) (by decide) h34))) (rot 3 2 7 (rot 7 3 2 (rev 2 3 7 (by decide) (by decide) h25))) (rot 3 2 6 (rot 6 3 2 (rev 2 3 6 (by decide) (by decide) h24))) (rot 6 5 7 (rot 7 6 5 (rev 5 6 7 (by decide) (by decide) h53))) (rot 3 5 7 h42) (rot 3 5 6 h41) (rev 3 6 7 (by decide) (by decide) h44)
  have c518 (h34 : x34) (h31 : ¬ x31) (h24 : ¬ x24) (h32 : ¬ x32) (h25 : ¬ x25) (h23 : ¬ x23) (h53 : x53) (h44 : x44) (h41 : ¬ x41) (h42 : ¬ x42) : False := bad 2 6 7 5 3 h34 (rot 5 2 6 (rot 6 5 2 (rev 2 5 6 (by decide) (by decide) h31))) (rot 3 2 6 (rot 6 3 2 (rev 2 3 6 (by decide) (by decide) h24))) (rot 5 2 7 (rot 7 5 2 (rev 2 5 7 (by decide) (by decide) h32))) (rot 3 2 7 (rot 7 3 2 (rev 2 3 7 (by decide) (by decide) h25))) (rot 3 2 5 (rot 5 3 2 (rev 2 3 5 (by decide) (by decide) h23))) (rot 5 6 7 h53) (rot 3 6 7 h44) (rev 3 5 6 (by decide) (by decide) h41) (rev 3 5 7 (by decide) (by decide) h42)
  have c523 (h55 : ¬ x55) (h46 : ¬ x46) (h36 : ¬ x36) (h43 : ¬ x43) (h33 : ¬ x33) (h26 : ¬ x26) (h42 : ¬ x42) (h32 : ¬ x32) (h25 : ¬ x25) (h23 : ¬ x23) : False := bad 8 7 5 3 2 (rev 5 7 8 (by decide) (by decide) h55) (rev 3 7 8 (by decide) (by decide) h46) (rev 2 7 8 (by decide) (by decide) h36) (rev 3 5 8 (by decide) (by decide) h43) (rev 2 5 8 (by decide) (by decide) h33) (rev 2 3 8 (by decide) (by decide) h26) (rev 3 5 7 (by decide) (by decide) h42) (rev 2 5 7 (by decide) (by decide) h32) (rev 2 3 7 (by decide) (by decide) h25) (rev 2 3 5 (by decide) (by decide) h23)
  have c524 (h26 : x26) (h25 : x25) (h23 : x23) (h36 : ¬ x36) (h33 : ¬ x33) (h32 : ¬ x32) (h46 : ¬ x46) (h43 : ¬ x43) (h42 : ¬ x42) (h55 : ¬ x55) : False := bad 2 3 8 7 5 h26 h25 h23 (rot 7 2 8 (rot 8 7 2 (rev 2 7 8 (by decide) (by decide) h36))) (rot 5 2 8 (rot 8 5 2 (rev 2 5 8 (by decide) (by decide) h33))) (rot 5 2 7 (rot 7 5 2 (rev 2 5 7 (by decide) (by decide) h32))) (rot 7 3 8 (rot 8 7 3 (rev 3 7 8 (by decide) (by decide) h46))) (rot 5 3 8 (rot 8 5 3 (rev 3 5 8 (by decide) (by decide) h43))) (rot 5 3 7 (rot 7 5 3 (rev 3 5 7 (by decide) (by decide) h42))) (rev 5 7 8 (by decide) (by decide) h55)
  have c527 (h56 : ¬ x56) (h46 : ¬ x46) (h36 : ¬ x36) (h45 : ¬ x45) (h35 : ¬ x35) (h26 : ¬ x26) (h44 : ¬ x44) (h34 : ¬ x34) (h25 : ¬ x25) (h24 : ¬ x24) : False := bad 8 7 6 3 2 (rev 6 7 8 (by decide) (by decide) h56) (rev 3 7 8 (by decide) (by decide) h46) (rev 2 7 8 (by decide) (by decide) h36) (rev 3 6 8 (by decide) (by decide) h45) (rev 2 6 8 (by decide) (by decide) h35) (rev 2 3 8 (by decide) (by decide) h26) (rev 3 6 7 (by decide) (by decide) h44) (rev 2 6 7 (by decide) (by decide) h34) (rev 2 3 7 (by decide) (by decide) h25) (rev 2 3 6 (by decide) (by decide) h24)
  have c528 (h26 : x26) (h25 : x25) (h24 : x24) (h36 : ¬ x36) (h35 : ¬ x35) (h34 : ¬ x34) (h46 : ¬ x46) (h45 : ¬ x45) (h44 : ¬ x44) (h56 : ¬ x56) : False := bad 2 3 8 7 6 h26 h25 h24 (rot 7 2 8 (rot 8 7 2 (rev 2 7 8 (by decide) (by decide) h36))) (rot 6 2 8 (rot 8 6 2 (rev 2 6 8 (by decide) (by decide) h35))) (rot 6 2 7 (rot 7 6 2 (rev 2 6 7 (by decide) (by decide) h34))) (rot 7 3 8 (rot 8 7 3 (rev 3 7 8 (by decide) (by decide) h46))) (rot 6 3 8 (rot 8 6 3 (rev 3 6 8 (by decide) (by decide) h45))) (rot 6 3 7 (rot 7 6 3 (rev 3 6 7 (by decide) (by decide) h44))) (rev 6 7 8 (by decide) (by decide) h56)
  have c531 (h53 : ¬ x53) (h50 : ¬ x50) (h34 : ¬ x34) (h48 : ¬ x48) (h32 : ¬ x32) (h29 : ¬ x29) (h47 : ¬ x47) (h31 : ¬ x31) (h28 : ¬ x28) (h27 : ¬ x27) : False := bad 7 6 5 4 2 (rev 5 6 7 (by decide) (by decide) h53) (rev 4 6 7 (by decide) (by decide) h50) (rev 2 6 7 (by decide) (by decide) h34) (rev 4 5 7 (by decide) (by decide) h48) (rev 2 5 7 (by decide) (by decide) h32) (rev 2 4 7 (by decide) (by decide) h29) (rev 4 5 6 (by decide) (by decide) h47) (rev 2 5 6 (by decide) (by decide) h31) (rev 2 4 6 (by decide) (by decide) h28) (rev 2 4 5 (by decide) (by decide) h27)
  have c532 (h29 : x29) (h28 : x28) (h27 : x27) (h34 : ¬ x34) (h32 : ¬ x32) (h31 : ¬ x31) (h50 : ¬ x50) (h48 : ¬ x48) (h47 : ¬ x47) (h53 : ¬ x53) : False := bad 2 4 7 6 5 h29 h28 h27 (rot 6 2 7 (rot 7 6 2 (rev 2 6 7 (by decide) (by decide) h34))) (rot 5 2 7 (rot 7 5 2 (rev 2 5 7 (by decide) (by decide) h32))) (rot 5 2 6 (rot 6 5 2 (rev 2 5 6 (by decide) (by decide) h31))) (rot 6 4 7 (rot 7 6 4 (rev 4 6 7 (by decide) (by decide) h50))) (rot 5 4 7 (rot 7 5 4 (rev 4 5 7 (by decide) (by decide) h48))) (rot 5 4 6 (rot 6 5 4 (rev 4 5 6 (by decide) (by decide) h47))) (rev 5 6 7 (by decide) (by decide) h53)
  have c534 (h34 : x34) (h31 : ¬ x31) (h28 : ¬ x28) (h32 : ¬ x32) (h29 : ¬ x29) (h27 : ¬ x27) (h53 : x53) (h50 : x50) (h47 : ¬ x47) (h48 : ¬ x48) : False := bad 2 6 7 5 4 h34 (rot 5 2 6 (rot 6 5 2 (rev 2 5 6 (by decide) (by decide) h31))) (rot 4 2 6 (rot 6 4 2 (rev 2 4 6 (by decide) (by decide) h28))) (rot 5 2 7 (rot 7 5 2 (rev 2 5 7 (by decide) (by decide) h32))) (rot 4 2 7 (rot 7 4 2 (rev 2 4 7 (by decide) (by decide) h29))) (rot 4 2 5 (rot 5 4 2 (rev 2 4 5 (by decide) (by decide) h27))) (rot 5 6 7 h53) (rot 4 6 7 h50) (rev 4 5 6 (by decide) (by decide) h47) (rev 4 5 7 (by decide) (by decide) h48)
  have c538 (h35 : x35) (h31 : ¬ x31) (h28 : ¬ x28) (h33 : ¬ x33) (h30 : ¬ x30) (h27 : ¬ x27) (h54 : x54) (h51 : x51) (h47 : ¬ x47) (h49 : ¬ x49) : False := bad 2 6 8 5 4 h35 (rot 5 2 6 (rot 6 5 2 (rev 2 5 6 (by decide) (by decide) h31))) (rot 4 2 6 (rot 6 4 2 (rev 2 4 6 (by decide) (by decide) h28))) (rot 5 2 8 (rot 8 5 2 (rev 2 5 8 (by decide) (by decide) h33))) (rot 4 2 8 (rot 8 4 2 (rev 2 4 8 (by decide) (by decide) h30))) (rot 4 2 5 (rot 5 4 2 (rev 2 4 5 (by decide) (by decide) h27))) (rot 5 6 8 h54) (rot 4 6 8 h51) (rev 4 5 6 (by decide) (by decide) h47) (rev 4 5 8 (by decide) (by decide) h49)
  have c543 (h56 : ¬ x56) (h52 : ¬ x52) (h36 : ¬ x36) (h51 : ¬ x51) (h35 : ¬ x35) (h30 : ¬ x30) (h50 : ¬ x50) (h34 : ¬ x34) (h29 : ¬ x29) (h28 : ¬ x28) : False := bad 8 7 6 4 2 (rev 6 7 8 (by decide) (by decide) h56) (rev 4 7 8 (by decide) (by decide) h52) (rev 2 7 8 (by decide) (by decide) h36) (rev 4 6 8 (by decide) (by decide) h51) (rev 2 6 8 (by decide) (by decide) h35) (rev 2 4 8 (by decide) (by decide) h30) (rev 4 6 7 (by decide) (by decide) h50) (rev 2 6 7 (by decide) (by decide) h34) (rev 2 4 7 (by decide) (by decide) h29) (rev 2 4 6 (by decide) (by decide) h28)
  have c547 (h56 : ¬ x56) (h55 : ¬ x55) (h36 : ¬ x36) (h54 : ¬ x54) (h35 : ¬ x35) (h33 : ¬ x33) (h53 : ¬ x53) (h34 : ¬ x34) (h32 : ¬ x32) (h31 : ¬ x31) : False := bad 8 7 6 5 2 (rev 6 7 8 (by decide) (by decide) h56) (rev 5 7 8 (by decide) (by decide) h55) (rev 2 7 8 (by decide) (by decide) h36) (rev 5 6 8 (by decide) (by decide) h54) (rev 2 6 8 (by decide) (by decide) h35) (rev 2 5 8 (by decide) (by decide) h33) (rev 5 6 7 (by decide) (by decide) h53) (rev 2 6 7 (by decide) (by decide) h34) (rev 2 5 7 (by decide) (by decide) h32) (rev 2 5 6 (by decide) (by decide) h31)
  have c548 (h33 : x33) (h32 : x32) (h31 : x31) (h36 : ¬ x36) (h35 : ¬ x35) (h34 : ¬ x34) (h55 : ¬ x55) (h54 : ¬ x54) (h53 : ¬ x53) (h56 : ¬ x56) : False := bad 2 5 8 7 6 h33 h32 h31 (rot 7 2 8 (rot 8 7 2 (rev 2 7 8 (by decide) (by decide) h36))) (rot 6 2 8 (rot 8 6 2 (rev 2 6 8 (by decide) (by decide) h35))) (rot 6 2 7 (rot 7 6 2 (rev 2 6 7 (by decide) (by decide) h34))) (rot 7 5 8 (rot 8 7 5 (rev 5 7 8 (by decide) (by decide) h55))) (rot 6 5 8 (rot 8 6 5 (rev 5 6 8 (by decide) (by decide) h54))) (rot 6 5 7 (rot 7 6 5 (rev 5 6 7 (by decide) (by decide) h53))) (rev 6 7 8 (by decide) (by decide) h56)
  have c551 (h53 : ¬ x53) (h50 : ¬ x50) (h44 : ¬ x44) (h48 : ¬ x48) (h42 : ¬ x42) (h39 : ¬ x39) (h47 : ¬ x47) (h41 : ¬ x41) (h38 : ¬ x38) (h37 : ¬ x37) : False := bad 7 6 5 4 3 (rev 5 6 7 (by decide) (by decide) h53) (rev 4 6 7 (by decide) (by decide) h50) (rev 3 6 7 (by decide) (by decide) h44) (rev 4 5 7 (by decide) (by decide) h48) (rev 3 5 7 (by decide) (by decide) h42) (rev 3 4 7 (by decide) (by decide) h39) (rev 4 5 6 (by decide) (by decide) h47) (rev 3 5 6 (by decide) (by decide) h41) (rev 3 4 6 (by decide) (by decide) h38) (rev 3 4 5 (by decide) (by decide) h37)
  have c552 (h39 : x39) (h38 : x38) (h37 : x37) (h44 : ¬ x44) (h42 : ¬ x42) (h41 : ¬ x41) (h50 : ¬ x50) (h48 : ¬ x48) (h47 : ¬ x47) (h53 : ¬ x53) : False := bad 3 4 7 6 5 h39 h38 h37 (rot 6 3 7 (rot 7 6 3 (rev 3 6 7 (by decide) (by decide) h44))) (rot 5 3 7 (rot 7 5 3 (rev 3 5 7 (by decide) (by decide) h42))) (rot 5 3 6 (rot 6 5 3 (rev 3 5 6 (by decide) (by decide) h41))) (rot 6 4 7 (rot 7 6 4 (rev 4 6 7 (by decide) (by decide) h50))) (rot 5 4 7 (rot 7 5 4 (rev 4 5 7 (by decide) (by decide) h48))) (rot 5 4 6 (rot 6 5 4 (rev 4 5 6 (by decide) (by decide) h47))) (rev 5 6 7 (by decide) (by decide) h53)
  have c553 (h42 : x42) (h41 : x41) (h37 : ¬ x37) (h44 : ¬ x44) (h39 : ¬ x39) (h38 : ¬ x38) (h53 : ¬ x53) (h48 : x48) (h47 : x47) (h50 : ¬ x50) : False := bad 3 5 7 6 4 h42 h41 (rot 4 3 5 (rot 5 4 3 (rev 3 4 5 (by decide) (by decide) h37))) (rot 6 3 7 (rot 7 6 3 (rev 3 6 7 (by decide) (by decide) h44))) (rot 4 3 7 (rot 7 4 3 (rev 3 4 7 (by decide) (by decide) h39))) (rot 4 3 6 (rot 6 4 3 (rev 3 4 6 (by decide) (by decide) h38))) (rot 6 5 7 (rot 7 6 5 (rev 5 6 7 (by decide) (by decide) h53))) (rot 4 5 7 h48) (rot 4 5 6 h47) (rev 4 6 7 (by decide) (by decide) h50)
  have c554 (h44 : x44) (h41 : ¬ x41) (h38 : ¬ x38) (h42 : ¬ x42) (h39 : ¬ x39) (h37 : ¬ x37) (h53 : x53) (h50 : x50) (h47 : ¬ x47) (h48 : ¬ x48) : False := bad 3 6 7 5 4 h44 (rot 5 3 6 (rot 6 5 3 (rev 3 5 6 (by decide) (by decide) h41))) (rot 4 3 6 (rot 6 4 3 (rev 3 4 6 (by decide) (by decide) h38))) (rot 5 3 7 (rot 7 5 3 (rev 3 5 7 (by decide) (by decide) h42))) (rot 4 3 7 (rot 7 4 3 (rev 3 4 7 (by decide) (by decide) h39))) (rot 4 3 5 (rot 5 4 3 (rev 3 4 5 (by decide) (by decide) h37))) (rot 5 6 7 h53) (rot 4 6 7 h50) (rev 4 5 6 (by decide) (by decide) h47) (rev 4 5 7 (by decide) (by decide) h48)
  have c558 (h45 : x45) (h41 : ¬ x41) (h38 : ¬ x38) (h43 : ¬ x43) (h40 : ¬ x40) (h37 : ¬ x37) (h54 : x54) (h51 : x51) (h47 : ¬ x47) (h49 : ¬ x49) : False := bad 3 6 8 5 4 h45 (rot 5 3 6 (rot 6 5 3 (rev 3 5 6 (by decide) (by decide) h41))) (rot 4 3 6 (rot 6 4 3 (rev 3 4 6 (by decide) (by decide) h38))) (rot 5 3 8 (rot 8 5 3 (rev 3 5 8 (by decide) (by decide) h43))) (rot 4 3 8 (rot 8 4 3 (rev 3 4 8 (by decide) (by decide) h40))) (rot 4 3 5 (rot 5 4 3 (rev 3 4 5 (by decide) (by decide) h37))) (rot 5 6 8 h54) (rot 4 6 8 h51) (rev 4 5 6 (by decide) (by decide) h47) (rev 4 5 8 (by decide) (by decide) h49)
  have c563 (h56 : ¬ x56) (h52 : ¬ x52) (h46 : ¬ x46) (h51 : ¬ x51) (h45 : ¬ x45) (h40 : ¬ x40) (h50 : ¬ x50) (h44 : ¬ x44) (h39 : ¬ x39) (h38 : ¬ x38) : False := bad 8 7 6 4 3 (rev 6 7 8 (by decide) (by decide) h56) (rev 4 7 8 (by decide) (by decide) h52) (rev 3 7 8 (by decide) (by decide) h46) (rev 4 6 8 (by decide) (by decide) h51) (rev 3 6 8 (by decide) (by decide) h45) (rev 3 4 8 (by decide) (by decide) h40) (rev 4 6 7 (by decide) (by decide) h50) (rev 3 6 7 (by decide) (by decide) h44) (rev 3 4 7 (by decide) (by decide) h39) (rev 3 4 6 (by decide) (by decide) h38)
  have c564 (h40 : x40) (h39 : x39) (h38 : x38) (h46 : ¬ x46) (h45 : ¬ x45) (h44 : ¬ x44) (h52 : ¬ x52) (h51 : ¬ x51) (h50 : ¬ x50) (h56 : ¬ x56) : False := bad 3 4 8 7 6 h40 h39 h38 (rot 7 3 8 (rot 8 7 3 (rev 3 7 8 (by decide) (by decide) h46))) (rot 6 3 8 (rot 8 6 3 (rev 3 6 8 (by decide) (by decide) h45))) (rot 6 3 7 (rot 7 6 3 (rev 3 6 7 (by decide) (by decide) h44))) (rot 7 4 8 (rot 8 7 4 (rev 4 7 8 (by decide) (by decide) h52))) (rot 6 4 8 (rot 8 6 4 (rev 4 6 8 (by decide) (by decide) h51))) (rot 6 4 7 (rot 7 6 4 (rev 4 6 7 (by decide) (by decide) h50))) (rev 6 7 8 (by decide) (by decide) h56)
  have c565 (h45 : x45) (h44 : x44) (h38 : ¬ x38) (h46 : ¬ x46) (h40 : ¬ x40) (h39 : ¬ x39) (h56 : ¬ x56) (h51 : x51) (h50 : x50) (h52 : ¬ x52) : False := bad 3 6 8 7 4 h45 h44 (rot 4 3 6 (rot 6 4 3 (rev 3 4 6 (by decide) (by decide) h38))) (rot 7 3 8 (rot 8 7 3 (rev 3 7 8 (by decide) (by decide) h46))) (rot 4 3 8 (rot 8 4 3 (rev 3 4 8 (by decide) (by decide) h40))) (rot 4 3 7 (rot 7 4 3 (rev 3 4 7 (by decide) (by decide) h39))) (rot 7 6 8 (rot 8 7 6 (rev 6 7 8 (by decide) (by decide) h56))) (rot 4 6 8 h51) (rot 4 6 7 h50) (rev 4 7 8 (by decide) (by decide) h52)
  have c567 (h56 : ¬ x56) (h55 : ¬ x55) (h46 : ¬ x46) (h54 : ¬ x54) (h45 : ¬ x45) (h43 : ¬ x43) (h53 : ¬ x53) (h44 : ¬ x44) (h42 : ¬ x42) (h41 : ¬ x41) : False := bad 8 7 6 5 3 (rev 6 7 8 (by decide) (by decide) h56) (rev 5 7 8 (by decide) (by decide) h55) (rev 3 7 8 (by decide) (by decide) h46) (rev 5 6 8 (by decide) (by decide) h54) (rev 3 6 8 (by decide) (by decide) h45) (rev 3 5 8 (by decide) (by decide) h43) (rev 5 6 7 (by decide) (by decide) h53) (rev 3 6 7 (by decide) (by decide) h44) (rev 3 5 7 (by decide) (by decide) h42) (rev 3 5 6 (by decide) (by decide) h41)
  have c568 (h43 : x43) (h42 : x42) (h41 : x41) (h46 : ¬ x46) (h45 : ¬ x45) (h44 : ¬ x44) (h55 : ¬ x55) (h54 : ¬ x54) (h53 : ¬ x53) (h56 : ¬ x56) : False := bad 3 5 8 7 6 h43 h42 h41 (rot 7 3 8 (rot 8 7 3 (rev 3 7 8 (by decide) (by decide) h46))) (rot 6 3 8 (rot 8 6 3 (rev 3 6 8 (by decide) (by decide) h45))) (rot 6 3 7 (rot 7 6 3 (rev 3 6 7 (by decide) (by decide) h44))) (rot 7 5 8 (rot 8 7 5 (rev 5 7 8 (by decide) (by decide) h55))) (rot 6 5 8 (rot 8 6 5 (rev 5 6 8 (by decide) (by decide) h54))) (rot 6 5 7 (rot 7 6 5 (rev 5 6 7 (by decide) (by decide) h53))) (rev 6 7 8 (by decide) (by decide) h56)
  have c569 (h45 : x45) (h44 : x44) (h41 : ¬ x41) (h46 : ¬ x46) (h43 : ¬ x43) (h42 : ¬ x42) (h56 : ¬ x56) (h54 : x54) (h53 : x53) (h55 : ¬ x55) : False := bad 3 6 8 7 5 h45 h44 (rot 5 3 6 (rot 6 5 3 (rev 3 5 6 (by decide) (by decide) h41))) (rot 7 3 8 (rot 8 7 3 (rev 3 7 8 (by decide) (by decide) h46))) (rot 5 3 8 (rot 8 5 3 (rev 3 5 8 (by decide) (by decide) h43))) (rot 5 3 7 (rot 7 5 3 (rev 3 5 7 (by decide) (by decide) h42))) (rot 7 6 8 (rot 8 7 6 (rev 6 7 8 (by decide) (by decide) h56))) (rot 5 6 8 h54) (rot 5 6 7 h53) (rev 5 7 8 (by decide) (by decide) h55)
  have c570 (h46 : x46) (h44 : ¬ x44) (h42 : ¬ x42) (h45 : ¬ x45) (h43 : ¬ x43) (h41 : ¬ x41) (h56 : x56) (h55 : x55) (h53 : ¬ x53) (h54 : ¬ x54) : False := bad 3 7 8 6 5 h46 (rot 6 3 7 (rot 7 6 3 (rev 3 6 7 (by decide) (by decide) h44))) (rot 5 3 7 (rot 7 5 3 (rev 3 5 7 (by decide) (by decide) h42))) (rot 6 3 8 (rot 8 6 3 (rev 3 6 8 (by decide) (by decide) h45))) (rot 5 3 8 (rot 8 5 3 (rev 3 5 8 (by decide) (by decide) h43))) (rot 5 3 6 (rot 6 5 3 (rev 3 5 6 (by decide) (by decide) h41))) (rot 6 7 8 h56) (rot 5 7 8 h55) (rev 5 6 7 (by decide) (by decide) h53) (rev 5 6 8 (by decide) (by decide) h54)
  have c571 (h56 : ¬ x56) (h55 : ¬ x55) (h52 : ¬ x52) (h54 : ¬ x54) (h51 : ¬ x51) (h49 : ¬ x49) (h53 : ¬ x53) (h50 : ¬ x50) (h48 : ¬ x48) (h47 : ¬ x47) : False := bad 8 7 6 5 4 (rev 6 7 8 (by decide) (by decide) h56) (rev 5 7 8 (by decide) (by decide) h55) (rev 4 7 8 (by decide) (by decide) h52) (rev 5 6 8 (by decide) (by decide) h54) (rev 4 6 8 (by decide) (by decide) h51) (rev 4 5 8 (by decide) (by decide) h49) (rev 5 6 7 (by decide) (by decide) h53) (rev 4 6 7 (by decide) (by decide) h50) (rev 4 5 7 (by decide) (by decide) h48) (rev 4 5 6 (by decide) (by decide) h47)
  have c572 (h49 : x49) (h48 : x48) (h47 : x47) (h52 : ¬ x52) (h51 : ¬ x51) (h50 : ¬ x50) (h55 : ¬ x55) (h54 : ¬ x54) (h53 : ¬ x53) (h56 : ¬ x56) : False := bad 4 5 8 7 6 h49 h48 h47 (rot 7 4 8 (rot 8 7 4 (rev 4 7 8 (by decide) (by decide) h52))) (rot 6 4 8 (rot 8 6 4 (rev 4 6 8 (by decide) (by decide) h51))) (rot 6 4 7 (rot 7 6 4 (rev 4 6 7 (by decide) (by decide) h50))) (rot 7 5 8 (rot 8 7 5 (rev 5 7 8 (by decide) (by decide) h55))) (rot 6 5 8 (rot 8 6 5 (rev 5 6 8 (by decide) (by decide) h54))) (rot 6 5 7 (rot 7 6 5 (rev 5 6 7 (by decide) (by decide) h53))) (rev 6 7 8 (by decide) (by decide) h56)
  have c573 (h51 : x51) (h50 : x50) (h47 : ¬ x47) (h52 : ¬ x52) (h49 : ¬ x49) (h48 : ¬ x48) (h56 : ¬ x56) (h54 : x54) (h53 : x53) (h55 : ¬ x55) : False := bad 4 6 8 7 5 h51 h50 (rot 5 4 6 (rot 6 5 4 (rev 4 5 6 (by decide) (by decide) h47))) (rot 7 4 8 (rot 8 7 4 (rev 4 7 8 (by decide) (by decide) h52))) (rot 5 4 8 (rot 8 5 4 (rev 4 5 8 (by decide) (by decide) h49))) (rot 5 4 7 (rot 7 5 4 (rev 4 5 7 (by decide) (by decide) h48))) (rot 7 6 8 (rot 8 7 6 (rev 6 7 8 (by decide) (by decide) h56))) (rot 5 6 8 h54) (rot 5 6 7 h53) (rev 5 7 8 (by decide) (by decide) h55)
  have c574 (h52 : x52) (h50 : ¬ x50) (h48 : ¬ x48) (h51 : ¬ x51) (h49 : ¬ x49) (h47 : ¬ x47) (h56 : x56) (h55 : x55) (h53 : ¬ x53) (h54 : ¬ x54) : False := bad 4 7 8 6 5 h52 (rot 6 4 7 (rot 7 6 4 (rev 4 6 7 (by decide) (by decide) h50))) (rot 5 4 7 (rot 7 5 4 (rev 4 5 7 (by decide) (by decide) h48))) (rot 6 4 8 (rot 8 6 4 (rev 4 6 8 (by decide) (by decide) h51))) (rot 5 4 8 (rot 8 5 4 (rev 4 5 8 (by decide) (by decide) h49))) (rot 5 4 6 (rot 6 5 4 (rev 4 5 6 (by decide) (by decide) h47))) (rot 6 7 8 h56) (rot 5 7 8 h55) (rev 5 6 7 (by decide) (by decide) h53) (rev 5 6 8 (by decide) (by decide) h54)
  have c579 (h37 : x37) (h49 : x49) : False := by
    have r40 : x40 := by
      by_contra no
      exact c286 h37 h49 no
    have r43 : x43 := by
      by_contra no
      exact c287 h37 h49 no
    exact c290 h37 r40 r43 h49
  have c580 (h42 : ¬ x42) (h39 : ¬ x39) (h53 : ¬ x53) (h50 : ¬ x50) (h48 : ¬ x48) (h37 : ¬ x37) (h47 : ¬ x47) (h41 : ¬ x41) (h38 : ¬ x38) : False := by
    have r44 : x44 := by
      by_contra no
      exact c551 h53 h50 no h48 h42 h39 h47 h41 h38 h37
    exact c294 h38 h50 r44
  have c581 (h49 : x49) (h50 : ¬ x50) (h51 : x51) (h52 : x52) (h53 : ¬ x53) (h54 : x54) (h55 : x55) : False := by
    have r48 : ¬ x48 := fun no => c340 no h49 h52 h55
    have r47 : ¬ x47 := fun no => c335 no h49 h51 h54
    have r37 : ¬ x37 := fun no => c579 no h49
    have r39 : ¬ x39 := fun no => c283 r37 r48 no
    have r42 : ¬ x42 := fun no => c284 r37 r48 no
    have r38 : ¬ x38 := fun no => c278 r37 r47 no
    have r41 : ¬ x41 := fun no => c279 r37 r47 no
    exact c580 r42 r39 h53 h50 r48 r37 r47 r41 r38
  have c582 (h37 : ¬ x37) (h47 : ¬ x47) (h48 : ¬ x48) (h50 : ¬ x50) (h53 : ¬ x53) : False := by
    have r39 : ¬ x39 := fun no => c283 h37 h48 no
    have r42 : ¬ x42 := fun no => c284 h37 h48 no
    have r38 : ¬ x38 := fun no => c278 h37 h47 no
    have r41 : ¬ x41 := fun no => c279 h37 h47 no
    exact c580 r42 r39 h53 h50 h48 h37 h47 r41 r38
  have c583 (h24 : x24) (h38 : ¬ x38) (h41 : ¬ x41) (h37 : x37) : False := by
    have r22 : x22 := by
      by_contra no
      exact c183 no h38 h24
    have r23 : x23 := by
      by_contra no
      exact c198 no h41 h24
    have r27 : x27 := by
      by_contra no
      exact c177 r22 h37 no
    exact c180 r22 r23 r27 h37
  have c585 (h22 : ¬ x22) (h24 : ¬ x24) (h38 : ¬ x38) (h39 : ¬ x39) (h44 : ¬ x44) (h50 : ¬ x50) : False := by
    have r34 : ¬ x34 := fun no => c214 h24 h44 no
    have r25 : ¬ x25 := fun no => c213 h24 h44 no
    have r29 : ¬ x29 := fun no => c189 h22 h39 no
    have r28 : ¬ x28 := fun no => c184 h22 h38 no
    exact c503 h50 h44 r34 h39 r29 r25 h38 r28 h24 h22
  have c586 (h23 : x23) (h22 : x22) (h37 : x37) : False := by
    have r27 : ¬ x27 := fun no => c180 h22 h23 no h37
    exact c177 h22 h37 r27
  have c587 (h22 : x22) (h37 : x37) : False := by
    have r23 : x23 := by
      by_contra no
      exact c176 h22 h37 no
    exact c586 r23 h22 h37
  have c588 (h32 : ¬ x32) (h27 : ¬ x27) (h53 : ¬ x53) (h50 : ¬ x50) (h48 : ¬ x48) (h29 : ¬ x29) (h47 : ¬ x47) (h31 : ¬ x31) (h28 : ¬ x28) : False := by
    have r34 : x34 := by
      by_contra no
      exact c531 h53 h50 no h48 h32 h29 h47 h31 h28 h27
    exact c244 h28 h50 r34
  have c589 (h27 : ¬ x27) (h29 : ¬ x29) (h47 : ¬ x47) (h48 : ¬ x48) (h50 : ¬ x50) (h53 : ¬ x53) : False := by
    have r32 : ¬ x32 := fun no => c234 h27 h48 no
    have r28 : ¬ x28 := fun no => c228 h27 h47 no
    have r31 : ¬ x31 := fun no => c229 h27 h47 no
    exact c588 r32 h27 h53 h50 h48 h29 h47 r31 r28
  have c591 (h38 : x38) (h51 : x51) : False := by
    have r40 : x40 := by
      by_contra no
      exact c296 h38 h51 no
    have r45 : x45 := by
      by_contra no
      exact c297 h38 h51 no
    exact c300 h38 r40 r45 h51
  have c592 (h41 : ¬ x41) (h38 : ¬ x38) (h37 : x37) (h50 : ¬ x50) (h53 : ¬ x53) : False := by
    have r39 : ¬ x39 := fun no => c293 h38 h50 no
    have r22 : ¬ x22 := fun no => c587 no h37
    have r44 : ¬ x44 := fun no => c309 h41 h53 no
    have r24 : ¬ x24 := fun no => c583 no h38 h41 h37
    exact c585 r22 r24 h38 r39 r44 h50
  have c593 (h41 : x41) (h54 : x54) : False := by
    have r43 : x43 := by
      by_contra no
      exact c311 h41 h54 no
    have r45 : x45 := by
      by_contra no
      exact c312 h41 h54 no
    exact c315 h41 r43 r45 h54
  have c595 (h23 : x23) (h43 : x43) : False := by
    have r26 : x26 := by
      by_contra no
      exact c206 h23 h43 no
    have r33 : x33 := by
      by_contra no
      exact c207 h23 h43 no
    exact c210 h23 r26 r33 h43
  have c596 (h24 : ¬ x24) (h23 : ¬ x23) (h25 : ¬ x25) (h41 : ¬ x41) (h53 : ¬ x53) : False := by
    have r42 : ¬ x42 := fun no => c308 h41 h53 no
    have r32 : ¬ x32 := fun no => c204 h23 r42 no
    have r31 : ¬ x31 := fun no => c199 h23 h41 no
    have r44 : ¬ x44 := fun no => c309 h41 h53 no
    have r34 : ¬ x34 := fun no => c214 h24 r44 no
    exact c515 h53 r44 r34 r42 r32 h25 h41 r31 h24 h23
  have c597 (h23 : ¬ x23) (h25 : ¬ x25) (h53 : ¬ x53) (h41 : ¬ x41) : False := by
    have r24 : x24 := by
      by_contra no
      exact c596 no h23 h25 h41 h53
    exact c198 h23 h41 r24
  have c599 (h23 : ¬ x23) (h41 : ¬ x41) (h53 : ¬ x53) : False := by
    have r42 : ¬ x42 := fun no => c308 h41 h53 no
    have r25 : ¬ x25 := fun no => c203 h23 r42 no
    exact c597 h23 r25 h53 h41
  have c601 (h1 : ¬ x1) (h14 : ¬ x14) (h5 : ¬ x5) (h39 : ¬ x39) (h22 : ¬ x22) (h25 : ¬ x25) : False := by
    have r29 : ¬ x29 := fun no => c189 h22 h39 no
    have r2 : ¬ x2 := fun no => c3 h1 h22 no
    have r7 : ¬ x7 := fun no => c4 h1 h22 no
    have r10 : ¬ x10 := fun no => c19 h1 h25 no
    exact c359 h39 r29 h14 h25 r10 h5 h22 r7 r2 h1
  have c602 (h3 : x3) (h1 : x1) (h23 : x23) : False := by
    have r8 : ¬ x8 := fun no => c10 h1 h3 no h23
    exact c7 h1 h23 r8
  have c603 (h1 : x1) (h23 : x23) : False := by
    have r3 : x3 := by
      by_contra no
      exact c6 h1 h23 no
    exact c602 r3 h1 h23
  have c604 (h8 : ¬ x8) (h41 : ¬ x41) (h53 : ¬ x53) : False := by
    have r44 : ¬ x44 := fun no => c309 h41 h53 no
    have r42 : ¬ x42 := fun no => c308 h41 h53 no
    have r9 : ¬ x9 := fun no => c98 h8 h41 no
    have r16 : ¬ x16 := fun no => c99 h8 h41 no
    have r10 : ¬ x10 := fun no => c103 h8 r42 no
    have r17 : ¬ x17 := fun no => c104 h8 r42 no
    have r19 : ¬ x19 := fun no => c114 r9 r44 no
    exact c455 h53 r44 r19 r42 r17 r10 h41 r16 r9 h8
  have c605 (h39 : x39) (h52 : x52) : False := by
    have r40 : x40 := by
      by_contra no
      exact c301 h39 h52 no
    have r46 : x46 := by
      by_contra no
      exact c302 h39 h52 no
    exact c305 h39 r40 r46 h52
  have c607 (h50 : x50) (h52 : x52) (h56 : x56) : False := by
    have r51 : x51 := by
      by_contra no
      exact c341 h50 h56 no
    exact c345 h50 r51 h52 h56
  have c608 (h49 : ¬ x49) (h37 : ¬ x37) (h50 : ¬ x50) (h53 : ¬ x53) (h54 : x54) (h55 : x55) : False := by
    have r48 : ¬ x48 := fun no => c336 no h55 h49
    have r47 : ¬ x47 := fun no => c331 no h54 h49
    exact c582 h37 r47 r48 h50 h53
  have c609 (h37 : ¬ x37) (h50 : ¬ x50) (h52 : x52) (h53 : ¬ x53) (h54 : x54) (h55 : x55) : False := by
    have r49 : x49 := by
      by_contra no
      exact c608 no h37 h50 h53 h54 h55
    have r48 : ¬ x48 := fun no => c340 no r49 h52 h55
    have r51 : ¬ x51 := fun no => c581 r49 h50 no h52 h53 h54 h55
    have r47 : x47 := by
      by_contra no
      exact c582 h37 no r48 h50 h53
    exact c332 r47 h54 r51
  have c610 (h52 : x52) (h54 : x54) (h55 : x55) (h56 : x56) : False := by
    have r53 : ¬ x53 := fun no => c350 no h54 h55 h56
    have r41 : ¬ x41 := fun no => c593 no h54
    have r23 : x23 := by
      by_contra no
      exact c599 no r41 r53
    have r1 : ¬ x1 := fun no => c603 no r23
    have r39 : ¬ x39 := fun no => c605 no h52
    have r50 : ¬ x50 := fun no => c607 no h52 h56
    have r37 : x37 := by
      by_contra no
      exact c609 no r50 h52 r53 h54 h55
    have r22 : ¬ x22 := fun no => c587 no r37
    have r2 : ¬ x2 := fun no => c3 r1 r22 no
    have r29 : ¬ x29 := fun no => c189 r22 r39 no
    have r25 : ¬ x25 := fun no => c188 r22 r39 no
    have r5 : ¬ x5 := fun no => c38 r2 r29 no
    have r14 : ¬ x14 := fun no => c39 r2 r29 no
    exact c601 r1 r14 r5 r39 r22 r25
  have c611 (h22 : ¬ x22) (h48 : ¬ x48) (h50 : ¬ x50) (h41 : ¬ x41) (h53 : ¬ x53) : False := by
    have r23 : x23 := by
      by_contra no
      exact c599 no h41 h53
    have r1 : ¬ x1 := fun no => c603 no r23
    have r44 : ¬ x44 := fun no => c309 h41 h53 no
    have r42 : ¬ x42 := fun no => c308 h41 h53 no
    have r37 : x37 := by
      by_contra no
      exact c178 h22 no r23
    have r7 : ¬ x7 := fun no => c4 r1 h22 no
    have r47 : ¬ x47 := fun no => c277 r37 no h41
    have r38 : x38 := by
      by_contra no
      exact c592 h41 no r37 h50 h53
    have r39 : ¬ x39 := fun no => c552 no r38 r37 r44 r42 h41 h50 h48 r47 h53
    have r25 : ¬ x25 := fun no => c188 h22 r39 no
    have r14 : ¬ x14 := fun no => c89 r7 r39 no
    have r5 : ¬ x5 := fun no => c18 r1 r25 no
    exact c601 r1 r14 r5 r39 h22 r25
  have c612 (h54 : x54) (h55 : x55) (h56 : x56) : False := by
    have r53 : ¬ x53 := fun no => c350 no h54 h55 h56
    have r41 : ¬ x41 := fun no => c593 no h54
    have r52 : ¬ x52 := fun no => c610 no h54 h55 h56
    have r50 : ¬ x50 := fun no => c342 no h56 r52
    have r48 : ¬ x48 := fun no => c337 no h55 r52
    have r22 : x22 := by
      by_contra no
      exact c611 no r48 r50 r41 r53
    have r37 : ¬ x37 := fun no => c587 r22 no
    have r49 : x49 := by
      by_contra no
      exact c608 no r37 r50 r53 h54 h55
    have r47 : x47 := by
      by_contra no
      exact c582 r37 no r48 r50 r53
    have r51 : x51 := by
      by_contra no
      exact c332 r47 h54 no
    exact c335 r47 r49 r51 h54
  have c613 (h25 : ¬ x25) (h1 : ¬ x1) (h46 : ¬ x46) : False := by
    have r5 : ¬ x5 := fun no => c18 h1 h25 no
    have r10 : ¬ x10 := fun no => c19 h1 h25 no
    have r26 : ¬ x26 := fun no => c223 h25 h46 no
    have r36 : ¬ x36 := fun no => c224 h25 h46 no
    have r11 : ¬ x11 := fun no => c123 r10 h46 no
    have r21 : ¬ x21 := fun no => c124 r10 h46 no
    have r6 : ¬ x6 := fun no => c23 h1 r26 no
    exact c387 h46 r36 r21 r26 r11 r6 h25 r10 r5 h1
  have c614 (h29 : ¬ x29) (h31 : x31) (h32 : ¬ x32) (h34 : ¬ x34) (h38 : ¬ x38) (h25 : x25) (h23 : x23) (h44 : ¬ x44) (h47 : x47) (h22 : x22) (h48 : ¬ x48) (h50 : ¬ x50) : False := by
    have r24 : x24 := by
      by_contra no
      exact c213 no h44 h25
    have r37 : ¬ x37 := fun no => c587 h22 no
    have r42 : ¬ x42 := fun no => c284 r37 h48 no
    have r39 : ¬ x39 := fun no => c283 r37 h48 no
    have r28 : x28 := by
      by_contra no
      exact c504 h25 r24 h22 h34 h29 no h44 r39 h38 h50
    have r27 : x27 := by
      by_contra no
      exact c496 h25 h23 h22 h32 h29 no r42 r39 r37 h48
    exact c230 r27 r28 h31 h47
  have c615 (h31 : x31) (h32 : ¬ x32) (h50 : ¬ x50) (h34 : ¬ x34) (h38 : ¬ x38) (h25 : x25) (h23 : x23) (h44 : ¬ x44) (h47 : x47) (h22 : x22) (h48 : ¬ x48) : False := by
    have r29 : x29 := by
      by_contra no
      exact c614 no h31 h32 h34 h38 h25 h23 h44 h47 h22 h48 h50
    have r27 : x27 := by
      by_contra no
      exact c233 no h48 r29
    have r28 : x28 := by
      by_contra no
      exact c243 no h50 r29
    exact c230 r27 r28 h31 h47
  have c616 (h36 : ¬ x36) (h38 : ¬ x38) (h41 : ¬ x41) (h22 : x22) (h52 : ¬ x52) (h55 : x55) (h56 : x56) : False := by
    have r48 : ¬ x48 := fun no => c337 no h55 h52
    have r37 : ¬ x37 := fun no => c587 h22 no
    have r39 : ¬ x39 := fun no => c283 r37 r48 no
    have r46 : ¬ x46 := fun no => c304 r39 h52 no
    have r44 : ¬ x44 := fun no => c322 no h56 r46
    have r54 : ¬ x54 := fun no => c612 no h55 h56
    have r53 : ¬ x53 := fun no => c346 no h56 r54
    have r23 : x23 := by
      by_contra no
      exact c599 no h41 r53
    have r1 : ¬ x1 := fun no => c603 no r23
    have r25 : x25 := by
      by_contra no
      exact c613 no r1 r46
    have r24 : x24 := by
      by_contra no
      exact c213 no r44 r25
    have r50 : ¬ x50 := fun no => c342 no h56 h52
    have r47 : x47 := by
      by_contra no
      exact c582 r37 no r48 r50 r53
    have r42 : ¬ x42 := fun no => c284 r37 r48 no
    have r34 : ¬ x34 := fun no => c272 no h56 h36
    have r32 : ¬ x32 := fun no => c267 no h55 h36
    have r31 : x31 := by
      by_contra no
      exact c516 r25 r24 r23 r34 r32 no r44 r42 h41 r53
    exact c615 r31 r32 r50 r34 h38 r25 r23 r44 r47 h22 r48
  have c617 (h29 : x29) (h47 : x47) (h48 : ¬ x48) (h50 : ¬ x50) : False := by
    have r27 : x27 := by
      by_contra no
      exact c233 no h48 h29
    have r28 : x28 := by
      by_contra no
      exact c243 no h50 h29
    have r31 : x31 := by
      by_contra no
      exact c227 r27 h47 no
    exact c230 r27 r28 r31 h47
  have c618 (h41 : ¬ x41) (h22 : x22) (h52 : ¬ x52) (h55 : x55) (h56 : x56) : False := by
    have r50 : ¬ x50 := fun no => c342 no h56 h52
    have r48 : ¬ x48 := fun no => c337 no h55 h52
    have r54 : ¬ x54 := fun no => c612 no h55 h56
    have r53 : ¬ x53 := fun no => c346 no h56 r54
    have r37 : ¬ x37 := fun no => c587 h22 no
    have r47 : x47 := by
      by_contra no
      exact c582 r37 no r48 r50 r53
    have r29 : ¬ x29 := fun no => c617 no r47 r48 r50
    have r36 : ¬ x36 := fun no => c254 r29 h52 no
    have r39 : ¬ x39 := fun no => c283 r37 r48 no
    have r46 : ¬ x46 := fun no => c304 r39 h52 no
    have r44 : ¬ x44 := fun no => c322 no h56 r46
    have r23 : x23 := by
      by_contra no
      exact c599 no h41 r53
    have r1 : ¬ x1 := fun no => c603 no r23
    have r25 : x25 := by
      by_contra no
      exact c613 no r1 r46
    have r24 : x24 := by
      by_contra no
      exact c213 no r44 r25
    have r38 : x38 := by
      by_contra no
      exact c616 r36 no h41 h22 h52 h55 h56
    have r28 : x28 := by
      by_contra no
      exact c182 h22 r38 no
    exact c185 h22 r24 r28 r38
  have c619 (h25 : x25) (h41 : x41) (h44 : ¬ x44) (h42 : ¬ x42) : False := by
    have r23 : x23 := by
      by_contra no
      exact c203 no h42 h25
    have r24 : x24 := by
      by_contra no
      exact c213 no h44 h25
    have r31 : x31 := by
      by_contra no
      exact c197 r23 h41 no
    exact c200 r23 r24 r31 h41
  have c620 (h1 : x1) (h22 : x22) : False := by
    have r2 : x2 := by
      by_contra no
      exact c1 h1 h22 no
    have r7 : x7 := by
      by_contra no
      exact c2 h1 h22 no
    exact c5 h1 r2 r7 h22
  have c621 (h22 : x22) (h52 : ¬ x52) (h55 : x55) (h56 : x56) : False := by
    have r48 : ¬ x48 := fun no => c337 no h55 h52
    have r37 : ¬ x37 := fun no => c587 h22 no
    have r39 : ¬ x39 := fun no => c283 r37 r48 no
    have r42 : ¬ x42 := fun no => c284 r37 r48 no
    have r46 : ¬ x46 := fun no => c304 r39 h52 no
    have r44 : ¬ x44 := fun no => c322 no h56 r46
    have r41 : x41 := by
      by_contra no
      exact c618 no h22 h52 h55 h56
    have r25 : ¬ x25 := fun no => c619 no r41 r44 r42
    have r1 : x1 := by
      by_contra no
      exact c613 r25 no r46
    exact c620 r1 h22
  have c622 (h37 : ¬ x37) (h42 : ¬ x42) (h25 : ¬ x25) (h23 : ¬ x23) (h22 : ¬ x22) (h48 : ¬ x48) : False := by
    have r32 : ¬ x32 := fun no => c204 h23 h42 no
    have r39 : ¬ x39 := fun no => c283 h37 h48 no
    have r27 : ¬ x27 := fun no => c179 h22 h37 no
    have r29 : ¬ x29 := fun no => c189 h22 r39 no
    exact c495 h48 h42 r32 r39 r29 h25 h37 r27 h23 h22
  have c623 (h39 : ¬ x39) (h46 : ¬ x46) (h25 : ¬ x25) (h22 : ¬ x22) (h52 : ¬ x52) : False := by
    have r36 : ¬ x36 := fun no => c224 h25 h46 no
    have r26 : ¬ x26 := fun no => c223 h25 h46 no
    have r40 : ¬ x40 := fun no => c303 h39 h52 no
    have r29 : ¬ x29 := fun no => c189 h22 h39 no
    have r30 : ¬ x30 := fun no => c194 h22 r40 no
    exact c511 h52 h46 r36 r40 r30 r26 h39 r29 h25 h22
  have c624 (h7 : x7) (h37 : x37) : False := by
    have r8 : x8 := by
      by_contra no
      exact c76 h7 h37 no
    have r12 : x12 := by
      by_contra no
      exact c77 h7 h37 no
    exact c80 h7 r8 r12 h37
  have c625 (h8 : x8) (h41 : x41) : False := by
    have r9 : x9 := by
      by_contra no
      exact c96 h8 h41 no
    have r16 : x16 := by
      by_contra no
      exact c97 h8 h41 no
    exact c100 h8 r9 r16 h41
  have c626 (h2 : x2) (h12 : x12) (h27 : x27) : False := by
    have r3 : x3 := by
      by_contra no
      exact c26 h2 h27 no
    exact c30 h2 r3 h12 h27
  have c627 (h12 : x12) (h15 : ¬ x15) (h27 : x27) (h29 : ¬ x29) (h21 : ¬ x21) (h39 : x39) (h37 : x37) (h36 : ¬ x36) (h42 : ¬ x42) (h8 : ¬ x8) (h48 : ¬ x48) (h52 : ¬ x52) : False := by
    have r30 : ¬ x30 := fun no => c253 h29 h52 no
    have r17 : ¬ x17 := fun no => c104 h8 h42 no
    have r10 : ¬ x10 := fun no => c103 h8 h42 no
    have r7 : ¬ x7 := fun no => c624 no h37
    have r14 : ¬ x14 := fun no => c437 no h12 r7 r17 r10 h8 h48 h39 h37 h42
    have r2 : ¬ x2 := fun no => c626 no h12 h27
    have r5 : ¬ x5 := fun no => c38 r2 h29 no
    have r6 : ¬ x6 := fun no => c43 r2 r30 no
    exact c411 h52 h36 h21 r30 h15 r6 h29 r14 r5 r2
  have c628 (h12 : ¬ x12) (h19 : ¬ x19) (h17 : ¬ x17) (h47 : ¬ x47) (h48 : ¬ x48) (h50 : ¬ x50) (h53 : ¬ x53) : False := by
    have r14 : ¬ x14 := fun no => c133 h12 h48 no
    have r13 : ¬ x13 := fun no => c128 h12 h47 no
    have r16 : ¬ x16 := fun no => c129 h12 h47 no
    exact c471 h53 h50 h19 h48 h17 r14 h47 r16 r13 h12
  have c629 (h29 : ¬ x29) (h12 : x12) (h21 : ¬ x21) (h47 : ¬ x47) (h39 : x39) (h37 : x37) (h36 : ¬ x36) (h42 : ¬ x42) (h8 : ¬ x8) (h48 : ¬ x48) (h50 : ¬ x50) (h52 : ¬ x52) (h53 : ¬ x53) : False := by
    have r10 : ¬ x10 := fun no => c103 h8 h42 no
    have r17 : ¬ x17 := fun no => c104 h8 h42 no
    have r7 : ¬ x7 := fun no => c624 no h37
    have r14 : ¬ x14 := fun no => c437 no h12 r7 r17 r10 h8 h48 h39 h37 h42
    have r15 : ¬ x15 := fun no => c153 r14 h52 no
    have r27 : x27 := by
      by_contra no
      exact c589 no h29 h47 h48 h50 h53
    exact c627 h12 r15 r27 h29 h21 h39 h37 h36 h42 h8 h48 h52
  have c630 (h29 : x29) (h42 : ¬ x42) (h22 : ¬ x22) (h32 : ¬ x32) (h25 : ¬ x25) (h23 : ¬ x23) (h48 : ¬ x48) (h39 : x39) (h37 : x37) : False := by
    have r27 : ¬ x27 := fun no => c497 h29 no h22 h32 h25 h23 h48 h39 h37 h42
    exact c233 r27 h48 h29
  have c631 (h46 : ¬ x46) (h25 : ¬ x25) (h23 : ¬ x23) (h52 : ¬ x52) (h55 : x55) (h56 : x56) : False := by
    have r54 : ¬ x54 := fun no => c612 no h55 h56
    have r53 : ¬ x53 := fun no => c346 no h56 r54
    have r48 : ¬ x48 := fun no => c337 no h55 h52
    have r50 : ¬ x50 := fun no => c342 no h56 h52
    have r22 : ¬ x22 := fun no => c621 no h52 h55 h56
    have r41 : x41 := by
      by_contra no
      exact c611 r22 r48 r50 no r53
    have r8 : ¬ x8 := fun no => c625 no r41
    have r42 : ¬ x42 := fun no => c317 no h55 h46
    have r36 : ¬ x36 := fun no => c224 h25 h46 no
    have r32 : ¬ x32 := fun no => c204 h23 r42 no
    have r37 : x37 := by
      by_contra no
      exact c622 no r42 h25 h23 r22 r48
    have r39 : x39 := by
      by_contra no
      exact c623 no h46 h25 r22 h52
    have r38 : x38 := by
      by_contra no
      exact c293 no r50 r39
    have r47 : ¬ x47 := fun no => c280 r37 r38 r41 no
    have r10 : ¬ x10 := fun no => c103 r8 r42 no
    have r17 : ¬ x17 := fun no => c104 r8 r42 no
    have r21 : ¬ x21 := fun no => c124 r10 h46 no
    have r19 : ¬ x19 := fun no => c172 no h56 r21
    have r12 : x12 := by
      by_contra no
      exact c628 no r19 r17 r47 r48 r50 r53
    have r29 : x29 := by
      by_contra no
      exact c629 no r12 r21 r47 r39 r37 r36 r42 r8 r48 r50 h52 r53
    exact c630 r29 r42 r22 r32 h25 h23 r48 r39 r37
  have c632 (h42 : ¬ x42) (h29 : x29) (h39 : x39) (h25 : ¬ x25) (h23 : ¬ x23) (h22 : ¬ x22) (h48 : ¬ x48) : False := by
    have r37 : x37 := by
      by_contra no
      exact c283 no h48 h39
    have r32 : ¬ x32 := fun no => c204 h23 h42 no
    exact c630 h29 h42 h22 r32 h25 h23 h48 h39 r37
  have c633 (h42 : x42) (h46 : x46) (h55 : x55) : False := by
    have r43 : x43 := by
      by_contra no
      exact c316 h42 h55 no
    exact c320 h42 r43 h46 h55
  have c634 (h12 : x12) (h29 : ¬ x29) (h42 : ¬ x42) (h47 : ¬ x47) (h39 : x39) (h8 : ¬ x8) (h48 : ¬ x48) (h50 : ¬ x50) (h52 : ¬ x52) (h53 : ¬ x53) : False := by
    have r36 : ¬ x36 := fun no => c254 h29 h52 no
    have r17 : ¬ x17 := fun no => c104 h8 h42 no
    have r10 : ¬ x10 := fun no => c103 h8 h42 no
    have r37 : x37 := by
      by_contra no
      exact c283 no h48 h39
    have r7 : ¬ x7 := fun no => c624 no r37
    have r14 : ¬ x14 := fun no => c437 no h12 r7 r17 r10 h8 h48 h39 r37 h42
    have r21 : x21 := by
      by_contra no
      exact c629 h29 h12 no h47 h39 r37 r36 h42 h8 h48 h50 h52 h53
    exact c154 r14 h52 r21
  have c635 (h25 : ¬ x25) (h23 : ¬ x23) (h52 : ¬ x52) (h55 : x55) (h56 : x56) : False := by
    have r54 : ¬ x54 := fun no => c612 no h55 h56
    have r53 : ¬ x53 := fun no => c346 no h56 r54
    have r48 : ¬ x48 := fun no => c337 no h55 h52
    have r50 : ¬ x50 := fun no => c342 no h56 h52
    have r22 : ¬ x22 := fun no => c621 no h52 h55 h56
    have r41 : x41 := by
      by_contra no
      exact c611 r22 r48 r50 no r53
    have r8 : ¬ x8 := fun no => c625 no r41
    have r46 : x46 := by
      by_contra no
      exact c631 no h25 h23 h52 h55 h56
    have r39 : x39 := by
      by_contra no
      exact c304 no h52 r46
    have r37 : x37 := by
      by_contra no
      exact c283 no r48 r39
    have r38 : x38 := by
      by_contra no
      exact c293 no r50 r39
    have r47 : ¬ x47 := fun no => c280 r37 r38 r41 no
    have r42 : ¬ x42 := fun no => c633 no r46 h55
    have r17 : ¬ x17 := fun no => c104 r8 r42 no
    have r29 : ¬ x29 := fun no => c632 r42 no r39 h25 h23 r22 r48
    have r12 : ¬ x12 := fun no => c634 no r29 r42 r47 r39 r8 r48 r50 h52 r53
    have r13 : ¬ x13 := fun no => c128 r12 r47 no
    have r19 : x19 := by
      by_contra no
      exact c628 r12 no r17 r47 r48 r50 r53
    exact c144 r13 r50 r19
  have c636 (h25 : x25) (h1 : x1) : False := by
    have r5 : x5 := by
      by_contra no
      exact c16 h1 h25 no
    have r10 : x10 := by
      by_contra no
      exact c17 h1 h25 no
    exact c20 h1 r5 r10 h25
  have c638 (h42 : x42) (h55 : x55) : False := by
    have r43 : x43 := by
      by_contra no
      exact c316 h42 h55 no
    have r46 : x46 := by
      by_contra no
      exact c317 h42 h55 no
    exact c320 h42 r43 r46 h55
  have c639 (h44 : x44) (h56 : x56) : False := by
    have r45 : x45 := by
      by_contra no
      exact c321 h44 h56 no
    have r46 : x46 := by
      by_contra no
      exact c322 h44 h56 no
    exact c325 h44 r45 r46 h56
  have c640 (h23 : x23) (h41 : x41) : False := by
    have r24 : x24 := by
      by_contra no
      exact c196 h23 h41 no
    have r31 : x31 := by
      by_contra no
      exact c197 h23 h41 no
    exact c200 h23 r24 r31 h41
  have c641 (h52 : ¬ x52) (h55 : x55) (h56 : x56) : False := by
    have r42 : ¬ x42 := fun no => c638 no h55
    have r54 : ¬ x54 := fun no => c612 no h55 h56
    have r53 : ¬ x53 := fun no => c346 no h56 r54
    have r44 : ¬ x44 := fun no => c639 no h56
    have r50 : ¬ x50 := fun no => c342 no h56 h52
    have r48 : ¬ x48 := fun no => c337 no h55 h52
    have r22 : ¬ x22 := fun no => c621 no h52 h55 h56
    have r41 : x41 := by
      by_contra no
      exact c611 r22 r48 r50 no r53
    have r25 : ¬ x25 := fun no => c619 no r41 r44 r42
    have r23 : x23 := by
      by_contra no
      exact c635 r25 no h52 h55 h56
    exact c640 r23 r41
  have c642 (h38 : x38) (h24 : x24) (h22 : x22) : False := by
    have r28 : x28 := by
      by_contra no
      exact c182 h22 h38 no
    exact c185 h22 h24 r28 h38
  have c643 (h27 : ¬ x27) (h29 : ¬ x29) (h48 : ¬ x48) (h25 : x25) (h23 : x23) (h39 : ¬ x39) (h42 : ¬ x42) : False := by
    have r22 : x22 := by
      by_contra no
      exact c188 no h39 h25
    have r37 : ¬ x37 := fun no => c587 r22 no
    have r32 : ¬ x32 := fun no => c234 h27 h48 no
    exact c496 h25 h23 r22 r32 h29 h27 h42 h39 r37 h48
  have c644 (h27 : x27) (h47 : x47) (h28 : x28) : False := by
    have r31 : ¬ x31 := fun no => c230 h27 h28 no h47
    exact c227 h27 h47 r31
  have c645 (h27 : x27) (h47 : x47) : False := by
    have r28 : x28 := by
      by_contra no
      exact c226 h27 h47 no
    exact c644 h27 h47 r28
  have c646 (h48 : ¬ x48) (h25 : x25) (h23 : x23) (h50 : ¬ x50) (h39 : ¬ x39) (h42 : ¬ x42) (h53 : ¬ x53) : False := by
    have r22 : x22 := by
      by_contra no
      exact c188 no h39 h25
    have r37 : ¬ x37 := fun no => c587 r22 no
    have r47 : x47 := by
      by_contra no
      exact c582 r37 no h48 h50 h53
    have r29 : ¬ x29 := fun no => c617 no r47 h48 h50
    have r27 : x27 := by
      by_contra no
      exact c643 no r29 h48 h25 h23 h39 h42
    exact c645 r27 r47
  have c647 (h48 : x48) (h52 : x52) (h55 : x55) : False := by
    have r49 : x49 := by
      by_contra no
      exact c336 h48 h55 no
    exact c340 h48 r49 h52 h55
  have c648 (h25 : x25) (h48 : ¬ x48) (h50 : ¬ x50) (h39 : ¬ x39) (h42 : ¬ x42) (h53 : ¬ x53) : False := by
    have r23 : x23 := by
      by_contra no
      exact c203 no h42 h25
    exact c646 h48 h25 r23 h50 h39 h42 h53
  have c649 (h23 : x23) (h55 : x55) (h56 : x56) : False := by
    have r54 : ¬ x54 := fun no => c612 no h55 h56
    have r53 : ¬ x53 := fun no => c346 no h56 r54
    have r42 : ¬ x42 := fun no => c638 no h55
    have r52 : x52 := by
      by_contra no
      exact c641 no h55 h56
    have r39 : ¬ x39 := fun no => c605 no r52
    have r50 : ¬ x50 := fun no => c607 no r52 h56
    have r48 : ¬ x48 := fun no => c647 no r52 h55
    have r25 : ¬ x25 := fun no => c648 no r48 r50 r39 r42 r53
    have r44 : ¬ x44 := fun no => c639 no h56
    have r43 : ¬ x43 := fun no => c595 h23 no
    have r1 : ¬ x1 := fun no => c603 no h23
    have r41 : ¬ x41 := fun no => c640 h23 no
    have r46 : x46 := by
      by_contra no
      exact c613 r25 r1 no
    have r45 : ¬ x45 := fun no => c314 r41 r54 no
    exact c570 r46 r44 r42 r45 r43 r41 h56 h55 r53 r54
  have c650 (h1 : ¬ x1) (h8 : ¬ x8) (h23 : ¬ x23) (h25 : ¬ x25) (h42 : ¬ x42) : False := by
    have r17 : ¬ x17 := fun no => c104 h8 h42 no
    have r10 : ¬ x10 := fun no => c103 h8 h42 no
    have r32 : ¬ x32 := fun no => c204 h23 h42 no
    have r5 : ¬ x5 := fun no => c18 h1 h25 no
    have r3 : ¬ x3 := fun no => c8 h1 h23 no
    exact c371 h42 r32 r17 h25 r10 r5 h23 h8 r3 h1
  have c651 (h47 : x47) (h37 : x37) (h41 : x41) : False := by
    have r38 : x38 := by
      by_contra no
      exact c276 h37 h47 no
    exact c280 h37 r38 h41 h47
  have c652 (h55 : x55) (h56 : x56) : False := by
    have r54 : ¬ x54 := fun no => c612 no h55 h56
    have r53 : ¬ x53 := fun no => c346 no h56 r54
    have r42 : ¬ x42 := fun no => c638 no h55
    have r52 : x52 := by
      by_contra no
      exact c641 no h55 h56
    have r39 : ¬ x39 := fun no => c605 no r52
    have r50 : ¬ x50 := fun no => c607 no r52 h56
    have r48 : ¬ x48 := fun no => c647 no r52 h55
    have r25 : ¬ x25 := fun no => c648 no r48 r50 r39 r42 r53
    have r23 : ¬ x23 := fun no => c649 no h55 h56
    have r41 : x41 := by
      by_contra no
      exact c599 r23 no r53
    have r8 : ¬ x8 := fun no => c625 no r41
    have r1 : x1 := by
      by_contra no
      exact c650 no r8 r23 r25 r42
    have r22 : ¬ x22 := fun no => c620 r1 no
    have r37 : x37 := by
      by_contra no
      exact c622 no r42 r25 r23 r22 r48
    have r49 : ¬ x49 := fun no => c579 r37 no
    have r47 : ¬ x47 := fun no => c651 no r37 r41
    have r51 : ¬ x51 := fun no => c334 r47 r54 no
    exact c574 r52 r50 r48 r51 r49 r47 h56 h55 r53 r54
  have c653 (h42 : ¬ x42) (h23 : ¬ x23) (h25 : ¬ x25) (h55 : ¬ x55) : False := by
    have r43 : ¬ x43 := fun no => c318 h42 h55 no
    have r46 : ¬ x46 := fun no => c319 h42 h55 no
    have r32 : ¬ x32 := fun no => c204 h23 h42 no
    have r26 : ¬ x26 := fun no => c208 h23 r43 no
    have r33 : ¬ x33 := fun no => c209 h23 r43 no
    have r36 : ¬ x36 := fun no => c224 h25 r46 no
    exact c523 h55 r46 r36 r43 r33 r26 h42 r32 h25 h23
  have c654 (h29 : ¬ x29) (h2 : ¬ x2) (h5 : ¬ x5) (h21 : ¬ x21) (h52 : ¬ x52) (h36 : ¬ x36) : False := by
    have r6 : ¬ x6 := fun no => c73 h5 h36 no
    have r30 : ¬ x30 := fun no => c253 h29 h52 no
    have r14 : ¬ x14 := fun no => c39 h2 h29 no
    have r15 : ¬ x15 := fun no => c44 h2 r30 no
    exact c411 h52 h36 h21 r30 r15 r6 h29 r14 h5 h2
  have c655 (h27 : x27) (h12 : x12) (h3 : x3) (h5 : ¬ x5) (h21 : ¬ x21) (h47 : ¬ x47) (h39 : x39) (h48 : ¬ x48) (h1 : x1) (h32 : ¬ x32) (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r52 : ¬ x52 := fun no => c339 h48 r55 no
    have r50 : ¬ x50 := fun no => c342 no h56 r52
    have r38 : x38 := by
      by_contra no
      exact c293 no r50 h39
    have r22 : ¬ x22 := fun no => c620 h1 no
    have r36 : ¬ x36 := fun no => c269 h32 r55 no
    have r34 : ¬ x34 := fun no => c272 no h56 r36
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r44 : ¬ x44 := fun no => c639 no h56
    have r2 : ¬ x2 := fun no => c30 no h3 h12 h27
    have r29 : x29 := by
      by_contra no
      exact c654 no r2 h5 h21 r52 r36
    have r28 : x28 := by
      by_contra no
      exact c243 no r50 r29
    have r31 : x31 := by
      by_contra no
      exact c532 r29 r28 h27 r34 h32 no r50 h48 h47 r53
    have r24 : x24 := by
      by_contra no
      exact c505 r29 r28 r22 r34 h25 no r50 h39 r38 r44
    have r4 : x4 := by
      by_contra no
      exact c46 h3 r31 no
    have r9 : x9 := by
      by_contra no
      exact c12 h1 r24 no
    exact c15 h1 r4 r9 r24
  have c656 (h27 : ¬ x27) (h47 : ¬ x47) (h50 : ¬ x50) (h48 : ¬ x48) (h32 : ¬ x32) (h53 : ¬ x53) : False := by
    have r29 : ¬ x29 := fun no => c233 h27 h48 no
    have r28 : ¬ x28 := fun no => c228 h27 h47 no
    have r31 : ¬ x31 := fun no => c229 h27 h47 no
    exact c588 h32 h27 h53 h50 h48 r29 h47 r31 r28
  have c657 (h12 : ¬ x12) (h19 : ¬ x19) (h47 : ¬ x47) (h50 : ¬ x50) (h48 : ¬ x48) (h53 : ¬ x53) : False := by
    have r17 : ¬ x17 := fun no => c134 h12 h48 no
    exact c628 h12 h19 r17 h47 h48 h50 h53
  have c658 (h5 : ¬ x5) (h21 : ¬ x21) (h47 : ¬ x47) (h39 : x39) (h48 : ¬ x48) (h18 : ¬ x18) (h1 : x1) (h32 : ¬ x32) (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r52 : ¬ x52 := fun no => c339 h48 r55 no
    have r50 : ¬ x50 := fun no => c342 no h56 r52
    have r19 : ¬ x19 := fun no => c172 no h56 h21
    have r12 : x12 := by
      by_contra no
      exact c657 no r19 h47 r50 h48 r53
    have r27 : x27 := by
      by_contra no
      exact c656 no h47 r50 h48 h32 r53
    have r36 : ¬ x36 := fun no => c269 h32 r55 no
    have r33 : ¬ x33 := fun no => c268 h32 r55 no
    have r6 : ¬ x6 := fun no => c73 h5 r36 no
    have r3 : ¬ x3 := fun no => c655 r27 r12 no h5 h21 h47 h39 h48 h1 h32 h25 h56
    have r17 : ¬ x17 := fun no => c54 r3 h32 no
    exact c423 r55 r36 h21 r33 h18 r6 h32 r17 h5 r3
  have c659 (h21 : ¬ x21) (h47 : ¬ x47) (h39 : x39) (h48 : ¬ x48) (h18 : ¬ x18) (h1 : x1) (h32 : ¬ x32) (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r52 : ¬ x52 := fun no => c339 h48 r55 no
    have r50 : ¬ x50 := fun no => c342 no h56 r52
    have r27 : x27 := by
      by_contra no
      exact c656 no h47 r50 h48 h32 r53
    have r36 : ¬ x36 := fun no => c269 h32 r55 no
    have r34 : ¬ x34 := fun no => c272 no h56 r36
    have r19 : ¬ x19 := fun no => c172 no h56 h21
    have r12 : x12 := by
      by_contra no
      exact c657 no r19 h47 r50 h48 r53
    have r2 : ¬ x2 := fun no => c626 no r12 r27
    have r5 : x5 := by
      by_contra no
      exact c658 no h21 h47 h39 h48 h18 h1 h32 h25 h56
    have r29 : x29 := by
      by_contra no
      exact c38 r2 no r5
    have r3 : x3 := by
      by_contra no
      exact c53 no h32 r5
    have r4 : x4 := by
      by_contra no
      exact c63 no r34 r5
    have r28 : x28 := by
      by_contra no
      exact c243 no r50 r29
    have r31 : x31 := by
      by_contra no
      exact c532 r29 r28 r27 r34 h32 no r50 h48 h47 r53
    have r16 : x16 := by
      by_contra no
      exact c47 r3 r31 no
    exact c50 r3 r4 r16 r31
  have c660 (h48 : ¬ x48) (h18 : ¬ x18) (h46 : ¬ x46) (h32 : ¬ x32) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r1 : x1 := by
      by_contra no
      exact c613 h25 no h46
    have r22 : ¬ x22 := fun no => c620 r1 no
    have r55 : ¬ x55 := fun no => c652 no h56
    have r36 : ¬ x36 := fun no => c269 h32 r55 no
    have r34 : ¬ x34 := fun no => c272 no h56 r36
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r52 : ¬ x52 := fun no => c339 h48 r55 no
    have r37 : x37 := by
      by_contra no
      exact c284 no h48 r42
    have r50 : ¬ x50 := fun no => c342 no h56 r52
    have r39 : x39 := by
      by_contra no
      exact c623 no h46 h25 r22 r52
    have r47 : ¬ x47 := fun no => c651 no r37 r41
    have r27 : x27 := by
      by_contra no
      exact c656 no r47 r50 h48 h32 r53
    have r21 : x21 := by
      by_contra no
      exact c659 no r47 r39 h48 h18 r1 h32 h25 h56
    have r5 : x5 := by
      by_contra no
      exact c74 no r36 r21
    have r14 : x14 := by
      by_contra no
      exact c154 no r52 r21
    have r17 : x17 := by
      by_contra no
      exact c169 no r55 r21
    have r3 : x3 := by
      by_contra no
      exact c53 no h32 r5
    have r4 : x4 := by
      by_contra no
      exact c63 no r34 r5
    have r12 : x12 := by
      by_contra no
      exact c133 no h48 r14
    have r13 : x13 := by
      by_contra no
      exact c143 no r50 r14
    have r16 : x16 := by
      by_contra no
      exact c158 no r53 r17
    have r2 : ¬ x2 := fun no => c626 no r12 r27
    have r28 : x28 := by
      by_contra no
      exact c34 r2 no r13
    have r31 : ¬ x31 := fun no => c50 r3 r4 r16 no
    have r29 : x29 := by
      by_contra no
      exact c38 r2 no r5
    exact c532 r29 r28 r27 r34 h32 r31 r50 h48 r47 r53
  have c662 (h7 : x7) (h39 : x39) : False := by
    have r10 : x10 := by
      by_contra no
      exact c86 h7 h39 no
    have r14 : x14 := by
      by_contra no
      exact c87 h7 h39 no
    exact c90 h7 r10 r14 h39
  have c663 (h3 : ¬ x3) (h18 : ¬ x18) (h32 : ¬ x32) (h55 : ¬ x55) : False := by
    have r36 : ¬ x36 := fun no => c269 h32 h55 no
    have r33 : ¬ x33 := fun no => c268 h32 h55 no
    have r5 : ¬ x5 := fun no => c53 h3 h32 no
    have r17 : ¬ x17 := fun no => c54 h3 h32 no
    have r6 : ¬ x6 := fun no => c58 h3 r33 no
    have r21 : ¬ x21 := fun no => c74 r5 r36 no
    exact c423 h55 r36 r21 r33 h18 r6 h32 r17 r5 h3
  have c664 (h7 : ¬ x7) (h3 : x3) (h37 : ¬ x37) (h27 : ¬ x27) (h1 : x1) (h8 : ¬ x8) (h23 : ¬ x23) : False := by
    have r2 : x2 := by
      by_contra no
      exact c28 no h27 h3
    have r22 : ¬ x22 := fun no => c620 h1 no
    have r12 : ¬ x12 := fun no => c79 h7 h37 no
    exact c352 h3 r2 h1 r12 h8 h7 h27 h23 r22 h37
  have c665 (h38 : x38) (h7 : x7) : False := by
    have r9 : x9 := by
      by_contra no
      exact c81 h7 h38 no
    have r13 : x13 := by
      by_contra no
      exact c82 h7 h38 no
    exact c85 h7 r9 r13 h38
  have c666 (h18 : ¬ x18) (h46 : ¬ x46) (h32 : ¬ x32) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r1 : x1 := by
      by_contra no
      exact c613 h25 no h46
    have r22 : ¬ x22 := fun no => c620 r1 no
    have r55 : ¬ x55 := fun no => c652 no h56
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r8 : ¬ x8 := fun no => c625 no r41
    have r44 : ¬ x44 := fun no => c639 no h56
    have r48 : x48 := by
      by_contra no
      exact c660 no h18 h46 h32 h23 h25 h56
    have r47 : x47 := by
      by_contra no
      exact c328 no r53 r48
    have r27 : ¬ x27 := fun no => c232 no r48 h32
    have r37 : ¬ x37 := fun no => c651 r47 no r41
    have r3 : x3 := by
      by_contra no
      exact c663 no h18 h32 r55
    have r7 : x7 := by
      by_contra no
      exact c664 no r3 r37 r27 r1 r8 h23
    have r39 : ¬ x39 := fun no => c662 r7 no
    have r52 : x52 := by
      by_contra no
      exact c623 r39 h46 h25 r22 no
    have r50 : ¬ x50 := fun no => c607 no r52 h56
    have r38 : x38 := by
      by_contra no
      exact c553 r42 r41 r37 r44 r39 no r53 r48 r47 r50
    exact c665 r38 r7
  have c667 (h7 : x7) (h46 : ¬ x46) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r1 : x1 := by
      by_contra no
      exact c613 h25 no h46
    have r22 : ¬ x22 := fun no => c620 r1 no
    have r55 : ¬ x55 := fun no => c652 no h56
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r44 : ¬ x44 := fun no => c639 no h56
    have r37 : ¬ x37 := fun no => c624 h7 no
    have r39 : ¬ x39 := fun no => c662 h7 no
    have r38 : ¬ x38 := fun no => c665 no h7
    have r48 : x48 := by
      by_contra no
      exact c284 r37 no r42
    have r47 : x47 := by
      by_contra no
      exact c279 r37 no r41
    have r52 : x52 := by
      by_contra no
      exact c623 r39 h46 h25 r22 no
    have r50 : x50 := by
      by_contra no
      exact c553 r42 r41 r37 r44 r39 r38 r53 r48 r47 no
    exact c607 r50 r52 h56
  have c668 (h9 : ¬ x9) (h18 : x18) (h42 : x42) (h41 : x41) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r17 : x17 := by
      by_contra no
      exact c168 no r55 h18
    have r54 : ¬ x54 := fun no => c593 h41 no
    have r16 : x16 := by
      by_contra no
      exact c163 no r54 h18
    have r8 : ¬ x8 := fun no => c625 no h41
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r44 : ¬ x44 := fun no => c639 no h56
    have r10 : ¬ x10 := fun no => c113 h9 r44 no
    have r19 : ¬ x19 := fun no => c114 h9 r44 no
    exact c457 r17 r16 r8 r19 r10 h9 r53 h42 h41 r44
  have c669 (h10 : ¬ x10) (h18 : x18) (h46 : ¬ x46) (h42 : x42) (h8 : ¬ x8) (h55 : ¬ x55) : False := by
    have r17 : x17 := by
      by_contra no
      exact c168 no h55 h18
    have r43 : x43 := by
      by_contra no
      exact c109 h8 no h18
    have r11 : ¬ x11 := fun no => c123 h10 h46 no
    have r21 : ¬ x21 := fun no => c124 h10 h46 no
    exact c465 h18 r17 h8 r21 r11 h10 h55 r43 h42 h46
  have c670 (h37 : ¬ x37) (h7 : ¬ x7) (h3 : x3) (h1 : x1) (h8 : ¬ x8) (h23 : ¬ x23) : False := by
    have r22 : ¬ x22 := fun no => c620 h1 no
    have r27 : ¬ x27 := fun no => c179 r22 h37 no
    exact c664 h7 h3 h37 r27 h1 h8 h23
  have c671 (h5 : x5) (h2 : ¬ x2) (h39 : x39) (h38 : x38) (h9 : x9) (h1 : x1) (h34 : ¬ x34) (h25 : ¬ x25) (h44 : ¬ x44) : False := by
    have r50 : ¬ x50 := fun no => c292 h38 no h44
    have r22 : ¬ x22 := fun no => c620 h1 no
    have r4 : x4 := by
      by_contra no
      exact c63 no h34 h5
    have r29 : x29 := by
      by_contra no
      exact c38 h2 no h5
    have r24 : ¬ x24 := fun no => c15 h1 r4 h9 no
    have r28 : x28 := by
      by_contra no
      exact c33 h2 no r4
    exact c505 r29 r28 r22 h34 h25 r24 r50 h39 h38 h44
  have c672 (h46 : ¬ x46) (h32 : ¬ x32) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r36 : ¬ x36 := fun no => c269 h32 r55 no
    have r34 : ¬ x34 := fun no => c272 no h56 r36
    have r33 : ¬ x33 := fun no => c268 h32 r55 no
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r8 : ¬ x8 := fun no => c625 no r41
    have r44 : ¬ x44 := fun no => c639 no h56
    have r1 : x1 := by
      by_contra no
      exact c613 h25 no h46
    have r18 : x18 := by
      by_contra no
      exact c666 no h46 h32 h23 h25 h56
    have r3 : x3 := by
      by_contra no
      exact c59 no r33 r18
    have r7 : ¬ x7 := fun no => c667 no h46 h23 h25 h56
    have r9 : x9 := by
      by_contra no
      exact c668 no r18 r42 r41 h56
    have r38 : x38 := by
      by_contra no
      exact c83 r7 no r9
    have r50 : ¬ x50 := fun no => c292 r38 no r44
    have r10 : x10 := by
      by_contra no
      exact c669 no r18 h46 r42 r8 r55
    have r39 : x39 := by
      by_contra no
      exact c88 r7 no r10
    have r37 : x37 := by
      by_contra no
      exact c670 no r7 r3 r1 r8 h23
    have r49 : ¬ x49 := fun no => c579 r37 no
    have r47 : ¬ x47 := fun no => c651 no r37 r41
    have r48 : ¬ x48 := fun no => c285 r37 r39 r42 no
    have r12 : x12 := by
      by_contra no
      exact c139 no r49 r18
    have r27 : x27 := by
      by_contra no
      exact c656 no r47 r50 r48 h32 r53
    have r2 : ¬ x2 := fun no => c626 no r12 r27
    have r5 : ¬ x5 := fun no => c671 no r2 r39 r38 r9 r1 r34 h25 r44
    have r21 : ¬ x21 := fun no => c74 r5 r36 no
    exact c655 r27 r12 r3 r5 r21 r47 r39 r48 r1 h32 h25 h56
  have c673 (h7 : ¬ x7) (h18 : x18) (h32 : ¬ x32) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r33 : ¬ x33 := fun no => c268 h32 r55 no
    have r3 : x3 := by
      by_contra no
      exact c59 no r33 h18
    have r1 : x1 := by
      by_contra no
      exact c8 no h23 r3
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r9 : x9 := by
      by_contra no
      exact c668 no h18 r42 r41 h56
    have r46 : x46 := by
      by_contra no
      exact c672 no h32 h23 h25 h56
    have r36 : ¬ x36 := fun no => c269 h32 r55 no
    have r34 : ¬ x34 := fun no => c272 no h56 r36
    have r8 : ¬ x8 := fun no => c625 no r41
    have r44 : ¬ x44 := fun no => c639 no h56
    have r37 : x37 := by
      by_contra no
      exact c670 no h7 r3 r1 r8 h23
    have r38 : x38 := by
      by_contra no
      exact c83 h7 no r9
    have r49 : ¬ x49 := fun no => c579 r37 no
    have r47 : ¬ x47 := fun no => c651 no r37 r41
    have r50 : ¬ x50 := fun no => c292 r38 no r44
    have r12 : x12 := by
      by_contra no
      exact c139 no r49 h18
    have r48 : ¬ x48 := fun no => c328 r47 r53 no
    have r27 : x27 := by
      by_contra no
      exact c656 no r47 r50 r48 h32 r53
    have r2 : ¬ x2 := fun no => c626 no r12 r27
    have r52 : ¬ x52 := fun no => c339 r48 r55 no
    have r39 : x39 := by
      by_contra no
      exact c304 no r52 r46
    have r5 : ¬ x5 := fun no => c671 no r2 r39 r38 r9 r1 r34 h25 r44
    have r21 : ¬ x21 := fun no => c74 r5 r36 no
    exact c655 r27 r12 r3 r5 r21 r47 r39 r48 r1 h32 h25 h56
  have c674 (h7 : x7) (h46 : x46) (h42 : x42) (h41 : x41) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r44 : ¬ x44 := fun no => c639 no h56
    have r37 : ¬ x37 := fun no => c624 h7 no
    have r39 : ¬ x39 := fun no => c662 h7 no
    have r38 : ¬ x38 := fun no => c665 no h7
    have r48 : x48 := by
      by_contra no
      exact c284 r37 no h42
    have r47 : x47 := by
      by_contra no
      exact c279 r37 no h41
    have r52 : x52 := by
      by_contra no
      exact c304 r39 no h46
    have r50 : x50 := by
      by_contra no
      exact c553 h42 h41 r37 r44 r39 r38 r53 r48 r47 no
    exact c607 r50 r52 h56
  have c675 (h32 : ¬ x32) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r8 : ¬ x8 := fun no => c625 no r41
    have r36 : ¬ x36 := fun no => c269 h32 r55 no
    have r34 : ¬ x34 := fun no => c272 no h56 r36
    have r46 : x46 := by
      by_contra no
      exact c672 no h32 h23 h25 h56
    have r7 : ¬ x7 := fun no => c674 no r46 r42 r41 h56
    have r18 : ¬ x18 := fun no => c673 r7 no h32 h23 h25 h56
    have r3 : x3 := by
      by_contra no
      exact c663 no r18 h32 r55
    have r1 : x1 := by
      by_contra no
      exact c8 no h23 r3
    have r37 : x37 := by
      by_contra no
      exact c670 no r7 r3 r1 r8 h23
    have r47 : ¬ x47 := fun no => c651 no r37 r41
    have r48 : ¬ x48 := fun no => c328 r47 r53 no
    have r50 : ¬ x50 := fun no => c329 r47 r53 no
    have r27 : x27 := by
      by_contra no
      exact c656 no r47 r50 r48 h32 r53
    have r52 : ¬ x52 := fun no => c339 r48 r55 no
    have r39 : x39 := by
      by_contra no
      exact c304 no r52 r46
    have r21 : x21 := by
      by_contra no
      exact c659 no r47 r39 r48 r18 r1 h32 h25 h56
    have r5 : x5 := by
      by_contra no
      exact c74 no r36 r21
    have r14 : x14 := by
      by_contra no
      exact c154 no r52 r21
    have r17 : x17 := by
      by_contra no
      exact c169 no r55 r21
    have r4 : x4 := by
      by_contra no
      exact c63 no r34 r5
    have r12 : x12 := by
      by_contra no
      exact c133 no r48 r14
    have r13 : x13 := by
      by_contra no
      exact c143 no r50 r14
    have r16 : x16 := by
      by_contra no
      exact c158 no r53 r17
    have r31 : ¬ x31 := fun no => c50 r3 r4 r16 no
    have r2 : ¬ x2 := fun no => c626 no r12 r27
    have r28 : x28 := by
      by_contra no
      exact c34 r2 no r13
    have r29 : x29 := by
      by_contra no
      exact c38 r2 no r5
    exact c532 r29 r28 r27 r34 h32 r31 r50 r48 r47 r53
  have c676 (h3 : x3) (h32 : x32) : False := by
    have r17 : x17 := by
      by_contra no
      exact c52 h3 h32 no
    have r5 : x5 := by
      by_contra no
      exact c51 h3 h32 no
    exact c55 h3 r5 r17 h32
  have c678 (h34 : x34) (h56 : x56) : False := by
    have r35 : x35 := by
      by_contra no
      exact c271 h34 h56 no
    have r36 : x36 := by
      by_contra no
      exact c272 h34 h56 no
    exact c275 h34 r35 r36 h56
  have c679 (h24 : x24) (h1 : x1) : False := by
    have r4 : x4 := by
      by_contra no
      exact c11 h1 h24 no
    have r9 : x9 := by
      by_contra no
      exact c12 h1 h24 no
    exact c15 h1 r4 r9 h24
  have c680 (h13 : ¬ x13) (h12 : ¬ x12) (h54 : ¬ x54) (h51 : ¬ x51) (h49 : ¬ x49) (h15 : ¬ x15) (h47 : ¬ x47) (h16 : ¬ x16) (h18 : ¬ x18) : False := by
    have r20 : x20 := by
      by_contra no
      exact c475 h54 h51 no h49 h18 h15 h47 h16 h13 h12
    exact c149 h13 h51 r20
  have c681 (h48 : ¬ x48) (h51 : ¬ x51) (h22 : ¬ x22) (h18 : ¬ x18) (h7 : ¬ x7) (h1 : ¬ x1) (h32 : x32) (h42 : x42) (h41 : x41) (h23 : ¬ x23) (h55 : ¬ x55) : False := by
    have r3 : ¬ x3 := fun no => c676 no h32
    have r8 : ¬ x8 := fun no => c625 no h41
    have r54 : ¬ x54 := fun no => c593 h41 no
    have r49 : ¬ x49 := fun no => c338 h48 h55 no
    have r37 : x37 := by
      by_contra no
      exact c284 no h48 h42
    have r27 : x27 := by
      by_contra no
      exact c234 no h48 h32
    have r47 : ¬ x47 := fun no => c651 no r37 h41
    have r2 : ¬ x2 := fun no => c26 no r27 r3
    have r12 : ¬ x12 := fun no => c354 no h7 r2 r8 r3 h1 r37 r27 h22 h23
    have r13 : ¬ x13 := fun no => c128 r12 r47 no
    have r16 : ¬ x16 := fun no => c129 r12 r47 no
    have r15 : ¬ x15 := fun no => c138 r12 r49 no
    exact c680 r13 r12 r54 h51 r49 r15 r47 r16 h18
  have c682 (h39 : x39) (h18 : ¬ x18) (h7 : ¬ x7) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r32 : x32 := by
      by_contra no
      exact c675 no h23 h25 h56
    have r55 : ¬ x55 := fun no => c652 no h56
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r44 : ¬ x44 := fun no => c639 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r31 : x31 := by
      by_contra no
      exact c258 no r53 r32
    have r34 : ¬ x34 := fun no => c678 no h56
    have r24 : x24 := by
      by_contra no
      exact c517 r32 r31 h23 r34 h25 no r53 r42 r41 r44
    have r1 : ¬ x1 := fun no => c679 r24 no
    have r5 : ¬ x5 := fun no => c18 r1 h25 no
    have r8 : ¬ x8 := fun no => c625 no r41
    have r3 : ¬ x3 := fun no => c676 no r32
    have r10 : ¬ x10 := fun no => c19 r1 h25 no
    have r17 : ¬ x17 := fun no => c374 no r8 r3 r10 r5 r1 r42 r32 h23 h25
    have r22 : ¬ x22 := fun no => c186 no h39 h25
    have r52 : ¬ x52 := fun no => c605 h39 no
    have r50 : ¬ x50 := fun no => c342 no h56 r52
    have r38 : x38 := by
      by_contra no
      exact c293 no r50 h39
    have r51 : ¬ x51 := fun no => c591 r38 no
    have r48 : x48 := by
      by_contra no
      exact c681 no r51 r22 h18 h7 r1 r32 r42 r41 h23 r55
    have r2 : ¬ x2 := fun no => c3 r1 r22 no
    have r47 : x47 := by
      by_contra no
      exact c328 no r53 r48
    have r37 : ¬ x37 := fun no => c285 no h39 r42 r48
    have r12 : ¬ x12 := fun no => c132 no r48 r17
    have r27 : ¬ x27 := fun no => c645 no r47
    exact c351 r37 r27 r12 h23 r8 r3 r22 h7 r2 r1
  have c683 (h39 : ¬ x39) (h46 : x46) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r7 : ¬ x7 := fun no => c674 no h46 r42 r41 h56
    have r44 : ¬ x44 := fun no => c639 no h56
    have r32 : x32 := by
      by_contra no
      exact c675 no h23 h25 h56
    have r31 : x31 := by
      by_contra no
      exact c258 no r53 r32
    have r34 : ¬ x34 := fun no => c678 no h56
    have r24 : x24 := by
      by_contra no
      exact c517 r32 r31 h23 r34 h25 no r53 r42 r41 r44
    have r1 : ¬ x1 := fun no => c679 r24 no
    have r5 : ¬ x5 := fun no => c18 r1 h25 no
    have r52 : x52 := by
      by_contra no
      exact c304 h39 no h46
    have r14 : ¬ x14 := fun no => c89 r7 h39 no
    have r48 : x48 := by
      by_contra no
      exact c339 no r55 r52
    have r50 : ¬ x50 := fun no => c607 no r52 h56
    have r22 : x22 := by
      by_contra no
      exact c601 r1 r14 r5 h39 no h25
    have r47 : x47 := by
      by_contra no
      exact c328 no r53 r48
    have r37 : ¬ x37 := fun no => c281 no r48 h39
    have r38 : x38 := by
      by_contra no
      exact c553 r42 r41 r37 r44 h39 no r53 r48 r47 r50
    exact c642 r38 r24 r22
  have c684 (h46 : x46) (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r32 : x32 := by
      by_contra no
      exact c675 no h23 h25 h56
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r44 : ¬ x44 := fun no => c639 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r31 : x31 := by
      by_contra no
      exact c258 no r53 r32
    have r34 : ¬ x34 := fun no => c678 no h56
    have r24 : x24 := by
      by_contra no
      exact c517 r32 r31 h23 r34 h25 no r53 r42 r41 r44
    have r1 : ¬ x1 := fun no => c679 r24 no
    have r5 : ¬ x5 := fun no => c18 r1 h25 no
    have r8 : ¬ x8 := fun no => c625 no r41
    have r3 : ¬ x3 := fun no => c676 no r32
    have r10 : ¬ x10 := fun no => c19 r1 h25 no
    have r17 : ¬ x17 := fun no => c374 no r8 r3 r10 r5 r1 r42 r32 h23 h25
    have r18 : ¬ x18 := fun no => c168 r17 r55 no
    have r7 : ¬ x7 := fun no => c674 no h46 r42 r41 h56
    have r39 : x39 := by
      by_contra no
      exact c683 no h46 h23 h25 h56
    exact c682 r39 r18 r7 h23 h25 h56
  have c685 (h23 : ¬ x23) (h25 : ¬ x25) (h56 : x56) : False := by
    have r34 : ¬ x34 := fun no => c678 no h56
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r44 : ¬ x44 := fun no => c639 no h56
    have r41 : x41 := by
      by_contra no
      exact c599 h23 no r53
    have r42 : x42 := by
      by_contra no
      exact c653 no h23 h25 r55
    have r32 : x32 := by
      by_contra no
      exact c675 no h23 h25 h56
    have r31 : x31 := by
      by_contra no
      exact c258 no r53 r32
    have r24 : x24 := by
      by_contra no
      exact c517 r32 r31 h23 r34 h25 no r53 r42 r41 r44
    have r1 : ¬ x1 := fun no => c679 r24 no
    have r46 : ¬ x46 := fun no => c684 no h23 h25 h56
    exact c613 h25 r1 r46
  have c686 (h25 : ¬ x25) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r23 : x23 := by
      by_contra no
      exact c685 no h25 h56
    have r1 : ¬ x1 := fun no => c603 no r23
    have r42 : ¬ x42 := fun no => c201 r23 no h25
    have r46 : x46 := by
      by_contra no
      exact c613 h25 r1 no
    exact c319 r42 r55 r46
  have c687 (h39 : x39) (h41 : ¬ x41) (h56 : x56) : False := by
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r8 : x8 := by
      by_contra no
      exact c604 no h41 r53
    have r42 : ¬ x42 := fun no => c308 h41 r53 no
    have r44 : ¬ x44 := fun no => c639 no h56
    have r52 : ¬ x52 := fun no => c605 h39 no
    have r7 : ¬ x7 := fun no => c662 no h39
    have r50 : ¬ x50 := fun no => c342 no h56 r52
    have r37 : x37 := by
      by_contra no
      exact c78 r7 no r8
    have r38 : x38 := by
      by_contra no
      exact c293 no r50 h39
    have r47 : ¬ x47 := fun no => c277 r37 no h41
    have r48 : ¬ x48 := fun no => c282 r37 no r42
    exact c552 h39 r38 r37 r44 r42 h41 r50 r48 r47 r53
  have c688 (h47 : ¬ x47) (h37 : ¬ x37) (h53 : ¬ x53) : False := by
    have r48 : ¬ x48 := fun no => c328 h47 h53 no
    have r50 : ¬ x50 := fun no => c329 h47 h53 no
    exact c582 h37 h47 r48 r50 h53
  have c689 (h28 : x28) (h13 : x13) (h2 : x2) : False := by
    have r4 : ¬ x4 := fun no => c35 h2 no h13 h28
    exact c31 h2 h28 r4
  have c690 (h28 : x28) (h2 : x2) : False := by
    have r13 : x13 := by
      by_contra no
      exact c32 h2 h28 no
    exact c689 h28 r13 h2
  have c692 (h2 : ¬ x2) (h3 : ¬ x3) (h7 : x7) (h1 : ¬ x1) (h8 : x8) (h27 : ¬ x27) (h37 : ¬ x37) (h23 : x23) (h22 : x22) : False := by
    have r12 : x12 := by
      by_contra no
      exact c353 h8 h7 h1 no h3 h2 h37 h23 h22 h27
    exact c29 h2 h27 r12
  have c693 (h28 : ¬ x28) (h50 : ¬ x50) (h34 : ¬ x34) (h24 : x24) (h22 : x22) (h25 : x25) (h44 : ¬ x44) (h39 : ¬ x39) (h38 : ¬ x38) : False := by
    have r29 : x29 := by
      by_contra no
      exact c504 h25 h24 h22 h34 no h28 h44 h39 h38 h50
    exact c243 h28 h50 r29
  have c694 (h50 : x50) (h56 : x56) : False := by
    have r51 : x51 := by
      by_contra no
      exact c341 h50 h56 no
    have r52 : x52 := by
      by_contra no
      exact c342 h50 h56 no
    exact c345 h50 r51 r52 h56
  have c695 (h23 : x23) (h56 : x56) : False := by
    have r50 : ¬ x50 := fun no => c694 no h56
    have r44 : ¬ x44 := fun no => c639 no h56
    have r25 : x25 := by
      by_contra no
      exact c686 no h56
    have r24 : x24 := by
      by_contra no
      exact c213 no r44 r25
    have r1 : ¬ x1 := fun no => c636 r25 no
    have r34 : ¬ x34 := fun no => c678 no h56
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : ¬ x41 := fun no => c640 h23 no
    have r8 : x8 := by
      by_contra no
      exact c604 no r41 r53
    have r39 : ¬ x39 := fun no => c687 no r41 h56
    have r22 : x22 := by
      by_contra no
      exact c188 no r39 r25
    have r37 : ¬ x37 := fun no => c587 r22 no
    have r38 : ¬ x38 := fun no => c642 no r24 r22
    have r7 : x7 := by
      by_contra no
      exact c78 no r37 r8
    have r47 : x47 := by
      by_contra no
      exact c688 no r37 r53
    have r27 : ¬ x27 := fun no => c645 no r47
    have r28 : x28 := by
      by_contra no
      exact c693 no r50 r34 r24 r22 r25 r44 r39 r38
    have r2 : ¬ x2 := fun no => c690 r28 no
    have r3 : ¬ x3 := fun no => c28 r2 r27 no
    exact c692 r2 r3 r7 r1 r8 r27 r37 h23 r22
  have c696 (h38 : ¬ x38) (h37 : ¬ x37) (h50 : ¬ x50) (h44 : ¬ x44) (h42 : x42) (h41 : x41) (h53 : ¬ x53) (h48 : x48) (h47 : x47) : False := by
    have r39 : x39 := by
      by_contra no
      exact c553 h42 h41 h37 h44 no h38 h53 h48 h47 h50
    exact c293 h38 h50 r39
  have c697 (h22 : x22) (h56 : x56) : False := by
    have r25 : x25 := by
      by_contra no
      exact c686 no h56
    have r23 : ¬ x23 := fun no => c695 no h56
    have r42 : x42 := by
      by_contra no
      exact c203 r23 no r25
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 r23 no r53
    have r50 : ¬ x50 := fun no => c694 no h56
    have r44 : ¬ x44 := fun no => c639 no h56
    have r24 : x24 := by
      by_contra no
      exact c213 no r44 r25
    have r37 : ¬ x37 := fun no => c587 h22 no
    have r38 : ¬ x38 := fun no => c642 no r24 h22
    have r48 : x48 := by
      by_contra no
      exact c284 r37 no r42
    have r47 : x47 := by
      by_contra no
      exact c279 r37 no r41
    exact c696 r38 r37 r50 r44 r42 r41 r53 r48 r47
  have c698 (h47 : x47) (h2 : ¬ x2) (h56 : x56) : False := by
    have r25 : x25 := by
      by_contra no
      exact c686 no h56
    have r1 : ¬ x1 := fun no => c636 r25 no
    have r22 : ¬ x22 := fun no => c697 no h56
    have r7 : ¬ x7 := fun no => c4 r1 r22 no
    have r23 : ¬ x23 := fun no => c695 no h56
    have r3 : ¬ x3 := fun no => c8 r1 r23 no
    have r8 : ¬ x8 := fun no => c9 r1 r23 no
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r41 : x41 := by
      by_contra no
      exact c599 r23 no r53
    have r27 : ¬ x27 := fun no => c645 no h47
    have r37 : ¬ x37 := fun no => c651 h47 no r41
    have r12 : ¬ x12 := fun no => c29 h2 r27 no
    exact c351 r37 r27 r12 r23 r8 r3 r22 r7 h2 r1
  have c699 (h27 : ¬ x27) (h48 : ¬ x48) (h50 : ¬ x50) (h53 : ¬ x53) (h47 : ¬ x47) : False := by
    have r32 : x32 := by
      by_contra no
      exact c656 h27 h47 h50 h48 no h53
    exact c234 h27 h48 r32
  have c700 (h2 : ¬ x2) (h56 : x56) : False := by
    have r44 : ¬ x44 := fun no => c639 no h56
    have r25 : x25 := by
      by_contra no
      exact c686 no h56
    have r24 : x24 := by
      by_contra no
      exact c213 no r44 r25
    have r22 : ¬ x22 := fun no => c697 no h56
    have r38 : x38 := by
      by_contra no
      exact c183 r22 no r24
    have r51 : ¬ x51 := fun no => c591 r38 no
    have r1 : ¬ x1 := fun no => c636 r25 no
    have r7 : ¬ x7 := fun no => c4 r1 r22 no
    have r55 : ¬ x55 := fun no => c652 no h56
    have r53 : ¬ x53 := fun no => c347 no h56 r55
    have r23 : ¬ x23 := fun no => c695 no h56
    have r41 : x41 := by
      by_contra no
      exact c599 r23 no r53
    have r54 : ¬ x54 := fun no => c593 r41 no
    have r3 : ¬ x3 := fun no => c8 r1 r23 no
    have r8 : ¬ x8 := fun no => c9 r1 r23 no
    have r50 : ¬ x50 := fun no => c694 no h56
    have r47 : ¬ x47 := fun no => c698 no h2 h56
    have r48 : ¬ x48 := fun no => c328 r47 r53 no
    have r37 : x37 := by
      by_contra no
      exact c278 no r47 r38
    have r49 : ¬ x49 := fun no => c333 r47 r54 no
    have r27 : x27 := by
      by_contra no
      exact c699 no r48 r50 r53 r47
    have r12 : ¬ x12 := fun no => c354 no r7 h2 r8 r3 r1 r37 r27 r22 r23
    have r13 : ¬ x13 := fun no => c128 r12 r47 no
    have r16 : ¬ x16 := fun no => c129 r12 r47 no
    have r18 : ¬ x18 := fun no => c139 r12 r49 no
    have r15 : ¬ x15 := fun no => c138 r12 r49 no
    exact c680 r13 r12 r54 r51 r49 r15 r47 r16 r18
  have c701 (h56 : x56) : False := by
    have r25 : x25 := by
      by_contra no
      exact c686 no h56
    have r1 : ¬ x1 := fun no => c636 r25 no
    have r22 : ¬ x22 := fun no => c697 no h56
    have r2 : x2 := by
      by_contra no
      exact c700 no h56
    exact c3 r1 r22 r2
  have c702 (h27 : x27) (h2 : x2) : False := by
    have r3 : x3 := by
      by_contra no
      exact c26 h2 h27 no
    have r12 : x12 := by
      by_contra no
      exact c27 h2 h27 no
    exact c30 h2 r3 r12 h27
  have c703 (h50 : ¬ x50) (h28 : ¬ x28) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r51 : ¬ x51 := fun no => c343 h50 r56 no
    have r52 : ¬ x52 := fun no => c344 h50 r56 no
    have r34 : ¬ x34 := fun no => c244 h28 h50 no
    have r29 : ¬ x29 := fun no => c243 h28 h50 no
    have r30 : ¬ x30 := fun no => c248 h28 r51 no
    have r35 : ¬ x35 := fun no => c249 h28 r51 no
    have r36 : ¬ x36 := fun no => c274 r34 r56 no
    exact c543 r56 r52 r36 r51 r35 r30 h50 r34 r29 h28
  have c705 (h4 : ¬ x4) (h5 : ¬ x5) (h34 : ¬ x34) (h35 : ¬ x35) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r36 : ¬ x36 := fun no => c274 h34 r56 no
    have r21 : ¬ x21 := fun no => c74 h5 r36 no
    have r6 : ¬ x6 := fun no => c73 h5 r36 no
    have r19 : ¬ x19 := fun no => c64 h4 h34 no
    have r20 : ¬ x20 := fun no => c69 h4 h35 no
    exact c427 r56 r36 r21 h35 r20 r6 h34 r19 h5 h4
  have c706 (h38 : x38) (h50 : x50) : False := by
    have r44 : x44 := by
      by_contra no
      exact c292 h38 h50 no
    have r39 : x39 := by
      by_contra no
      exact c291 h38 h50 no
    exact c295 h38 r39 r44 h50
  have c707 (h51 : ¬ x51) (h30 : ¬ x30) (h22 : ¬ x22) (h28 : ¬ x28) : False := by
    have r50 : x50 := by
      by_contra no
      exact c703 no h28
    have r38 : ¬ x38 := fun no => c706 no r50
    have r24 : ¬ x24 := fun no => c183 h22 r38 no
    have r35 : ¬ x35 := fun no => c249 h28 h51 no
    have r40 : ¬ x40 := fun no => c298 r38 h51 no
    have r45 : ¬ x45 := fun no => c299 r38 h51 no
    have r26 : ¬ x26 := fun no => c193 h22 r40 no
    exact c507 h51 r45 r35 r40 h30 r26 r38 h28 r24 h22
  have c708 (h34 : ¬ x34) (h35 : ¬ x35) (h4 : ¬ x4) : False := by
    have r5 : ¬ x5 := fun no => c63 h4 h34 no
    exact c705 h4 r5 h34 h35
  have c709 (h39 : x39) (h44 : x44) (h12 : x12) (h32 : ¬ x32) (h2 : x2) (h47 : ¬ x47) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r38 : ¬ x38 := fun no => c706 no r50
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r52 : ¬ x52 := fun no => c605 h39 no
    have r7 : ¬ x7 := fun no => c662 no h39
    have r37 : x37 := by
      by_contra no
      exact c79 r7 no h12
    have r13 : ¬ x13 := fun no => c84 r7 r38 no
    have r9 : ¬ x9 := fun no => c83 r7 r38 no
    have r49 : ¬ x49 := fun no => c579 r37 no
    have r22 : ¬ x22 := fun no => c587 no r37
    have r33 : ¬ x33 := fun no => c239 r27 r49 no
    have r30 : ¬ x30 := fun no => c238 r27 r49 no
    have r1 : x1 := by
      by_contra no
      exact c3 no r22 h2
    have r24 : ¬ x24 := fun no => c183 r22 r38 no
    have r23 : ¬ x23 := fun no => c603 r1 no
    have r25 : ¬ x25 := fun no => c636 no r1
    have r4 : ¬ x4 := fun no => c356 no h2 r1 r13 r9 r7 r28 r24 r22 r38
    have r51 : x51 := by
      by_contra no
      exact c707 no r30 r22 r28
    have r54 : x54 := by
      by_contra no
      exact c334 h47 no r51
    have r41 : ¬ x41 := fun no => c593 no r54
    have r35 : ¬ x35 := fun no => c538 no r31 r28 r33 r30 r27 r54 r51 h47 r49
    have r34 : x34 := by
      by_contra no
      exact c708 no r35 r4
    have r42 : x42 := by
      by_contra no
      exact c518 r34 r31 r24 h32 r25 r23 r53 h44 r41 no
    have r55 : ¬ x55 := fun no => c638 r42 no
    have r48 : ¬ x48 := fun no => c285 r37 h39 r42 no
    exact c573 r51 r50 h47 r52 r49 r48 r56 r54 r53 r55
  have c710 (h22 : ¬ x22) (h35 : ¬ x35) (h41 : ¬ x41) (h39 : ¬ x39) (h44 : x44) (h2 : x2) (h47 : ¬ x47) : False := by
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r38 : ¬ x38 := fun no => c706 no r50
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r1 : x1 := by
      by_contra no
      exact c3 no h22 h2
    have r29 : ¬ x29 := fun no => c189 h22 h39 no
    have r24 : ¬ x24 := fun no => c183 h22 r38 no
    have r25 : ¬ x25 := fun no => c188 h22 h39 no
    have r23 : ¬ x23 := fun no => c603 r1 no
    have r34 : ¬ x34 := fun no => c506 no r28 r24 r29 r25 h22 r50 h44 r38 h39
    have r37 : x37 := by
      by_contra no
      exact c491 h47 h41 r31 r38 r28 r24 no r27 r23 h22
    have r4 : x4 := by
      by_contra no
      exact c708 r34 h35 no
    have r7 : ¬ x7 := fun no => c624 no r37
    have r13 : ¬ x13 := fun no => c84 r7 r38 no
    have r9 : ¬ x9 := fun no => c83 r7 r38 no
    exact c356 r4 h2 r1 r13 r9 r7 r28 r24 h22 r38
  have c711 (h48 : x48) (h12 : x12) : False := by
    have r17 : x17 := by
      by_contra no
      exact c132 h12 h48 no
    have r14 : x14 := by
      by_contra no
      exact c131 h12 h48 no
    exact c135 h12 r14 r17 h48
  have c712 (h44 : x44) (h12 : x12) (h32 : ¬ x32) (h2 : x2) (h47 : ¬ x47) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r27 : ¬ x27 := fun no => c702 no h2
    have r48 : ¬ x48 := fun no => c711 no h12
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r29 : ¬ x29 := fun no => c233 r27 r48 no
    have r34 : ¬ x34 := fun no => c534 no r31 r28 h32 r29 r27 r53 r50 h47 r48
    have r35 : ¬ x35 := fun no => c273 r34 r56 no
    have r4 : x4 := by
      by_contra no
      exact c708 r34 r35 no
    have r39 : ¬ x39 := fun no => c709 no h44 h12 h32 h2 h47
    have r24 : ¬ x24 := fun no => c212 no h44 r34
    have r1 : x1 := by
      by_contra no
      exact c13 no r24 r4
    have r22 : ¬ x22 := fun no => c620 r1 no
    have r41 : x41 := by
      by_contra no
      exact c710 r22 r35 no r39 h44 h2 h47
    have r42 : x42 := by
      by_contra no
      exact c306 r41 r53 no
    exact c310 r41 r42 h44 r53
  have c713 (h22 : ¬ x22) (h44 : ¬ x44) (h34 : ¬ x34) (h2 : x2) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r46 : ¬ x46 := fun no => c324 h44 r56 no
    have r45 : ¬ x45 := fun no => c323 h44 r56 no
    have r36 : ¬ x36 := fun no => c274 h34 r56 no
    have r35 : ¬ x35 := fun no => c273 h34 r56 no
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r38 : ¬ x38 := fun no => c706 no r50
    have r1 : x1 := by
      by_contra no
      exact c3 no h22 h2
    have r24 : ¬ x24 := fun no => c183 h22 r38 no
    have r25 : ¬ x25 := fun no => c636 no r1
    have r26 : ¬ x26 := fun no => c218 r24 r45 no
    exact c527 r56 r46 r36 r45 r35 r26 h44 h34 r25 r24
  have c714 (h12 : x12) (h3 : x3) (h2 : x2) (h47 : ¬ x47) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r32 : ¬ x32 := fun no => c676 h3 no
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r48 : ¬ x48 := fun no => c711 no h12
    have r29 : ¬ x29 := fun no => c233 r27 r48 no
    have r34 : ¬ x34 := fun no => c534 no r31 r28 r32 r29 r27 r53 r50 h47 r48
    have r44 : ¬ x44 := fun no => c712 no h12 r32 h2 h47
    have r46 : ¬ x46 := fun no => c324 r44 r56 no
    have r22 : x22 := by
      by_contra no
      exact c713 no r44 r34 h2
    have r37 : ¬ x37 := fun no => c587 r22 no
    have r1 : ¬ x1 := fun no => c620 no r22
    have r39 : ¬ x39 := fun no => c187 r22 no r29
    have r42 : ¬ x42 := fun no => c284 r37 r48 no
    have r23 : x23 := by
      by_contra no
      exact c8 r1 no h3
    have r25 : x25 := by
      by_contra no
      exact c613 no r1 r46
    exact c496 r25 r23 r22 r32 r29 r27 r42 r39 r37 r48
  have c715 (h34 : ¬ x34) (h4 : ¬ x4) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r35 : ¬ x35 := fun no => c273 h34 r56 no
    exact c708 h34 r35 h4
  have c716 (h48 : ¬ x48) (h3 : x3) (h2 : x2) (h47 : ¬ x47) : False := by
    have r27 : ¬ x27 := fun no => c702 no h2
    have r28 : ¬ x28 := fun no => c690 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r12 : ¬ x12 := fun no => c714 no h3 h2 h47
    have r16 : ¬ x16 := fun no => c129 r12 h47 no
    have r13 : ¬ x13 := fun no => c128 r12 h47 no
    have r4 : ¬ x4 := fun no => c392 no h3 h2 r16 r13 r12 r31 r28 r27 h47
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r32 : ¬ x32 := fun no => c676 h3 no
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r29 : ¬ x29 := fun no => c233 r27 h48 no
    exact c534 r34 r31 r28 r32 r29 r27 r53 r50 h47 h48
  have c718 (h55 : x55) (h48 : x48) : False := by
    have r52 : x52 := by
      by_contra no
      exact c337 h48 h55 no
    exact c647 h48 r52 h55
  have c719 (h45 : x45) (h41 : ¬ x41) (h55 : ¬ x55) (h44 : x44) (h43 : ¬ x43) (h42 : ¬ x42) (h46 : ¬ x46) (h53 : x53) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r54 : ¬ x54 := fun no => c569 h45 h44 h41 h46 h43 h42 r56 no h53 h55
    exact c314 h41 r54 h45
  have c720 (h45 : ¬ x45) (h1 : ¬ x1) (h4 : ¬ x4) (h26 : ¬ x26) (h11 : ¬ x11) (h6 : ¬ x6) (h24 : ¬ x24) (h35 : ¬ x35) (h9 : ¬ x9) : False := by
    have r20 : x20 := by
      by_contra no
      exact c383 h45 h35 no h26 h11 h6 h24 h9 h4 h1
    exact c119 h9 h45 r20
  have c721 (h22 : x22) (h3 : x3) (h2 : x2) (h47 : ¬ x47) : False := by
    have r32 : ¬ x32 := fun no => c676 h3 no
    have r48 : x48 := by
      by_contra no
      exact c716 no h3 h2 h47
    have r55 : ¬ x55 := fun no => c718 no r48
    have r36 : ¬ x36 := fun no => c269 r32 r55 no
    have r33 : ¬ x33 := fun no => c268 r32 r55 no
    have r27 : ¬ x27 := fun no => c702 no h2
    have r28 : ¬ x28 := fun no => c690 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r12 : ¬ x12 := fun no => c714 no h3 h2 h47
    have r16 : ¬ x16 := fun no => c129 r12 h47 no
    have r13 : ¬ x13 := fun no => c128 r12 h47 no
    have r4 : ¬ x4 := fun no => c392 no h3 h2 r16 r13 r12 r31 r28 r27 h47
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r38 : ¬ x38 := fun no => c706 no r50
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r37 : ¬ x37 := fun no => c587 h22 no
    have r1 : ¬ x1 := fun no => c620 no h22
    have r41 : ¬ x41 := fun no => c279 r37 h47 no
    have r23 : x23 := by
      by_contra no
      exact c8 r1 no h3
    have r43 : ¬ x43 := fun no => c595 r23 no
    have r42 : ¬ x42 := fun no => c202 r23 no r32
    have r24 : ¬ x24 := fun no => c492 no r23 h22 r31 r28 r27 r41 r38 r37 h47
    have r9 : ¬ x9 := fun no => c14 r1 r24 no
    have r44 : x44 := by
      by_contra no
      exact c214 r24 no r34
    have r46 : ¬ x46 := fun no => c319 r42 r55 no
    have r25 : x25 := by
      by_contra no
      exact c613 no r1 r46
    have r26 : ¬ x26 := fun no => c524 no r25 r23 r36 r33 r32 r46 r43 r42 r55
    have r6 : ¬ x6 := fun no => c23 r1 r26 no
    have r11 : ¬ x11 := fun no => c24 r1 r26 no
    have r45 : ¬ x45 := fun no => c719 no r41 r55 r44 r43 r42 r46 r53
    have r35 : ¬ x35 := fun no => c219 r24 r45 no
    exact c720 r45 r1 r4 r26 r11 r6 r24 r35 r9
  have c722 (h3 : x3) (h2 : x2) (h47 : ¬ x47) : False := by
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r38 : ¬ x38 := fun no => c706 no r50
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r12 : ¬ x12 := fun no => c714 no h3 h2 h47
    have r13 : ¬ x13 := fun no => c128 r12 h47 no
    have r16 : ¬ x16 := fun no => c129 r12 h47 no
    have r4 : ¬ x4 := fun no => c392 no h3 h2 r16 r13 r12 r31 r28 r27 h47
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r48 : x48 := by
      by_contra no
      exact c716 no h3 h2 h47
    have r55 : ¬ x55 := fun no => c718 no r48
    have r22 : ¬ x22 := fun no => c721 no h3 h2 h47
    have r1 : x1 := by
      by_contra no
      exact c3 no r22 h2
    have r24 : ¬ x24 := fun no => c183 r22 r38 no
    have r23 : ¬ x23 := fun no => c603 r1 no
    have r25 : ¬ x25 := fun no => c636 no r1
    have r44 : x44 := by
      by_contra no
      exact c214 r24 no r34
    have r42 : x42 := by
      by_contra no
      exact c653 no r23 r25 r55
    have r41 : ¬ x41 := fun no => c310 no r42 r44 r53
    have r37 : x37 := by
      by_contra no
      exact c491 h47 r41 r31 r38 r28 r24 no r27 r23 r22
    have r39 : x39 := by
      by_contra no
      exact c281 r37 r48 no
    exact c285 r37 r39 r42 r48
  have c723 (h55 : ¬ x55) (h1 : x1) (h24 : ¬ x24) (h2 : x2) (h47 : ¬ x47) : False := by
    have r25 : ¬ x25 := fun no => c636 no h1
    have r23 : ¬ x23 := fun no => c603 h1 no
    have r22 : ¬ x22 := fun no => c620 h1 no
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r3 : ¬ x3 := fun no => c722 no h2 h47
    have r4 : ¬ x4 := fun no => c48 r3 r31 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r44 : x44 := by
      by_contra no
      exact c214 h24 no r34
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r38 : ¬ x38 := fun no => c706 no r50
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r42 : x42 := by
      by_contra no
      exact c653 no r23 r25 h55
    have r41 : ¬ x41 := fun no => c310 no r42 r44 r53
    have r37 : x37 := by
      by_contra no
      exact c491 h47 r41 r31 r38 r28 h24 no r27 r23 r22
    have r49 : ¬ x49 := fun no => c579 r37 no
    have r33 : ¬ x33 := fun no => c239 r27 r49 no
    have r18 : ¬ x18 := fun no => c59 r3 r33 no
    have r32 : x32 := by
      by_contra no
      exact c663 r3 r18 no h55
    have r48 : x48 := by
      by_contra no
      exact c234 r27 no r32
    have r39 : x39 := by
      by_contra no
      exact c281 r37 r48 no
    exact c285 r37 r39 r42 r48
  have c724 (h1 : x1) (h24 : ¬ x24) (h2 : x2) (h47 : ¬ x47) : False := by
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r3 : ¬ x3 := fun no => c722 no h2 h47
    have r4 : ¬ x4 := fun no => c48 r3 r31 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r44 : x44 := by
      by_contra no
      exact c214 h24 no r34
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r23 : ¬ x23 := fun no => c603 h1 no
    have r25 : ¬ x25 := fun no => c636 no h1
    have r55 : x55 := by
      by_contra no
      exact c723 no h1 h24 h2 h47
    have r42 : ¬ x42 := fun no => c638 no r55
    have r41 : ¬ x41 := fun no => c306 no r53 r42
    have r32 : ¬ x32 := fun no => c204 r23 r42 no
    exact c518 r34 r31 h24 r32 r25 r23 r53 r44 r41 r42
  have c725 (h48 : ¬ x48) (h2 : x2) (h47 : ¬ x47) : False := by
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r3 : ¬ x3 := fun no => c722 no h2 h47
    have r4 : ¬ x4 := fun no => c48 r3 r31 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r32 : ¬ x32 := fun no => c234 r27 h48 no
    have r29 : ¬ x29 := fun no => c233 r27 h48 no
    exact c534 r34 r31 r28 r32 r29 r27 r53 r50 h47 h48
  have c726 (h32 : ¬ x32) (h55 : ¬ x55) (h3 : ¬ x3) : False := by
    have r17 : ¬ x17 := fun no => c54 h3 h32 no
    have r18 : x18 := by
      by_contra no
      exact c663 h3 no h32 h55
    exact c168 r17 h55 r18
  have c727 (h45 : ¬ x45) (h1 : ¬ x1) (h24 : ¬ x24) (h4 : ¬ x4) : False := by
    have r9 : ¬ x9 := fun no => c14 h1 h24 no
    have r35 : ¬ x35 := fun no => c219 h24 h45 no
    have r26 : ¬ x26 := fun no => c218 h24 h45 no
    have r11 : ¬ x11 := fun no => c118 r9 h45 no
    have r6 : ¬ x6 := fun no => c68 h4 r35 no
    exact c720 h45 h1 h4 r26 r11 r6 h24 r35 r9
  have c728 (h42 : ¬ x42) (h45 : x45) (h41 : ¬ x41) (h44 : x44) (h55 : ¬ x55) (h53 : x53) : False := by
    have r46 : ¬ x46 := fun no => c319 h42 h55 no
    have r43 : ¬ x43 := fun no => c318 h42 h55 no
    exact c719 h45 h41 h55 h44 r43 h42 r46 h53
  have c729 (h23 : ¬ x23) (h41 : ¬ x41) (h1 : ¬ x1) (h24 : ¬ x24) (h3 : ¬ x3) (h31 : ¬ x31) : False := by
    have r9 : ¬ x9 := fun no => c14 h1 h24 no
    have r4 : ¬ x4 := fun no => c48 h3 h31 no
    have r16 : ¬ x16 := fun no => c49 h3 h31 no
    have r8 : ¬ x8 := fun no => c9 h1 h23 no
    exact c367 h41 h31 r16 h24 r9 r4 h23 r8 h3 h1
  have c730 (h23 : x23) (h42 : x42) (h32 : x32) : False := by
    have r25 : ¬ x25 := fun no => c205 h23 no h32 h42
    exact c201 h23 h42 r25
  have c731 (h24 : ¬ x24) (h2 : x2) (h47 : ¬ x47) : False := by
    have r3 : ¬ x3 := fun no => c722 no h2 h47
    have r48 : x48 := by
      by_contra no
      exact c725 no h2 h47
    have r55 : ¬ x55 := fun no => c718 no r48
    have r32 : x32 := by
      by_contra no
      exact c726 no r55 r3
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r4 : ¬ x4 := fun no => c48 r3 r31 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r28 : ¬ x28 := fun no => c690 no h2
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r44 : x44 := by
      by_contra no
      exact c214 h24 no r34
    have r1 : ¬ x1 := fun no => c724 no h24 h2 h47
    have r22 : x22 := by
      by_contra no
      exact c3 r1 no h2
    have r37 : ¬ x37 := fun no => c587 r22 no
    have r41 : ¬ x41 := fun no => c279 r37 h47 no
    have r45 : x45 := by
      by_contra no
      exact c727 no r1 h24 r4
    have r42 : x42 := by
      by_contra no
      exact c728 no r45 r41 r44 r55 r53
    have r23 : x23 := by
      by_contra no
      exact c729 no r41 r1 h24 r3 r31
    exact c730 r23 r42 r32
  have c732 (h37 : ¬ x37) (h28 : ¬ x28) (h47 : ¬ x47) (h22 : x22) (h24 : x24) (h27 : ¬ x27) (h41 : ¬ x41) (h38 : ¬ x38) (h31 : ¬ x31) : False := by
    have r23 : ¬ x23 := fun no => c492 h24 no h22 h31 h28 h27 h41 h38 h37 h47
    exact c198 r23 h41 h24
  have c733 (h2 : x2) (h47 : ¬ x47) : False := by
    have r28 : ¬ x28 := fun no => c690 no h2
    have r27 : ¬ x27 := fun no => c702 no h2
    have r31 : ¬ x31 := fun no => c229 r27 h47 no
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r38 : ¬ x38 := fun no => c706 no r50
    have r24 : x24 := by
      by_contra no
      exact c731 no h2 h47
    have r22 : x22 := by
      by_contra no
      exact c183 no r38 r24
    have r37 : ¬ x37 := fun no => c587 r22 no
    have r41 : ¬ x41 := fun no => c279 r37 h47 no
    exact c732 r37 r28 h47 r22 r24 r27 r41 r38 r31
  have c735 (h42 : x42) (h23 : x23) : False := by
    have r32 : x32 := by
      by_contra no
      exact c202 h23 h42 no
    exact c730 h23 h42 r32
  have c736 (h9 : ¬ x9) (h44 : ¬ x44) (h46 : ¬ x46) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r45 : ¬ x45 := fun no => c323 h44 r56 no
    have r19 : ¬ x19 := fun no => c114 h9 h44 no
    have r10 : ¬ x10 := fun no => c113 h9 h44 no
    have r11 : ¬ x11 := fun no => c118 h9 r45 no
    have r20 : ¬ x20 := fun no => c119 h9 r45 no
    have r21 : ¬ x21 := fun no => c174 r19 r56 no
    exact c467 r56 h46 r21 r45 r20 r11 h44 r19 r10 h9
  have c737 (h9 : x9) (h28 : ¬ x28) (h38 : ¬ x38) (h22 : x22) (h24 : x24) (h2 : ¬ x2) : False := by
    have r4 : ¬ x4 := fun no => c33 h2 h28 no
    have r13 : ¬ x13 := fun no => c34 h2 h28 no
    have r1 : ¬ x1 := fun no => c679 h24 no
    have r7 : x7 := by
      by_contra no
      exact c83 no h38 h9
    exact c357 h9 r7 r1 r13 r4 h2 h38 h24 h22 h28
  have c738 (h44 : ¬ x44) (h9 : ¬ x9) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r46 : ¬ x46 := fun no => c324 h44 r56 no
    exact c736 h9 h44 r46
  have c739 (h28 : ¬ x28) (h38 : ¬ x38) (h22 : x22) (h24 : x24) (h2 : ¬ x2) : False := by
    have r4 : ¬ x4 := fun no => c33 h2 h28 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r9 : ¬ x9 := fun no => c737 no h28 h38 h22 h24 h2
    have r44 : x44 := by
      by_contra no
      exact c738 no r9
    have r25 : x25 := by
      by_contra no
      exact c211 h24 r44 no
    exact c215 h24 r25 r34 r44
  have c740 (h44 : x44) (h28 : x28) (h38 : ¬ x38) (h24 : x24) : False := by
    have r50 : x50 := by
      by_contra no
      exact c294 h38 no h44
    have r34 : x34 := by
      by_contra no
      exact c212 h24 h44 no
    have r29 : x29 := by
      by_contra no
      exact c241 h28 r50 no
    exact c245 h28 r29 r34 r50
  have c742 (h50 : ¬ x50) (h51 : ¬ x51) (h39 : ¬ x39) (h38 : ¬ x38) (h52 : ¬ x52) (h46 : ¬ x46) (h45 : ¬ x45) (h44 : ¬ x44) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r40 : x40 := by
      by_contra no
      exact c563 r56 h52 h46 h51 h45 no h50 h44 h39 h38
    exact c298 h38 h51 r40
  have c743 (h50 : ¬ x50) (h44 : ¬ x44) (h38 : ¬ x38) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r9 : x9 := by
      by_contra no
      exact c738 h44 no
    have r7 : x7 := by
      by_contra no
      exact c83 no h38 r9
    have r39 : ¬ x39 := fun no => c662 r7 no
    have r46 : ¬ x46 := fun no => c324 h44 r56 no
    have r45 : ¬ x45 := fun no => c323 h44 r56 no
    have r51 : ¬ x51 := fun no => c343 h50 r56 no
    have r52 : ¬ x52 := fun no => c344 h50 r56 no
    exact c742 h50 r51 r39 h38 r52 r46 r45 h44
  have c744 (h50 : x50) (h28 : x28) : False := by
    have r34 : x34 := by
      by_contra no
      exact c242 h28 h50 no
    have r29 : x29 := by
      by_contra no
      exact c241 h28 h50 no
    exact c245 h28 r29 r34 h50
  have c745 (h28 : x28) (h38 : ¬ x38) (h24 : x24) : False := by
    have r44 : ¬ x44 := fun no => c740 no h28 h38 h24
    have r50 : x50 := by
      by_contra no
      exact c743 no r44 h38
    exact c744 r50 h28
  have c746 (h38 : ¬ x38) (h22 : x22) (h2 : ¬ x2) (h24 : x24) : False := by
    have r28 : x28 := by
      by_contra no
      exact c739 no h38 h22 h24 h2
    exact c745 r28 h38 h24
  have c748 (h40 : ¬ x40) (h37 : x37) (h1 : ¬ x1) (h2 : ¬ x2) : False := by
    have r7 : ¬ x7 := fun no => c624 no h37
    have r22 : ¬ x22 := fun no => c587 no h37
    have r26 : ¬ x26 := fun no => c193 r22 h40 no
    have r30 : ¬ x30 := fun no => c194 r22 h40 no
    have r11 : ¬ x11 := fun no => c93 r7 h40 no
    have r15 : ¬ x15 := fun no => c94 r7 h40 no
    have r6 : ¬ x6 := fun no => c23 h1 r26 no
    exact c363 h40 r30 r15 r26 r11 r6 r22 r7 h2 h1
  have c749 (h44 : ¬ x44) (h40 : x40) (h38 : x38) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r50 : ¬ x50 := fun no => c706 h38 no
    have r52 : ¬ x52 := fun no => c344 r50 r56 no
    have r39 : x39 := by
      by_contra no
      exact c303 no r52 h40
    have r51 : ¬ x51 := fun no => c591 h38 no
    have r45 : ¬ x45 := fun no => c323 h44 r56 no
    have r46 : ¬ x46 := fun no => c324 h44 r56 no
    exact c564 h40 r39 h38 r46 r45 h44 r52 r51 r50 r56
  have c750 (h44 : x44) (h24 : x24) : False := by
    have r25 : x25 := by
      by_contra no
      exact c211 h24 h44 no
    have r34 : x34 := by
      by_contra no
      exact c212 h24 h44 no
    exact c215 h24 r25 r34 h44
  have c751 (h38 : x38) (h24 : x24) (h47 : ¬ x47) : False := by
    have r44 : ¬ x44 := fun no => c750 no h24
    have r1 : ¬ x1 := fun no => c679 h24 no
    have r2 : ¬ x2 := fun no => c733 no h47
    have r37 : x37 := by
      by_contra no
      exact c278 no h47 h38
    have r40 : ¬ x40 := fun no => c749 r44 no h38
    exact c748 r40 r37 r1 r2
  have c752 (h24 : x24) (h47 : ¬ x47) : False := by
    have r2 : ¬ x2 := fun no => c733 no h47
    have r38 : ¬ x38 := fun no => c751 no h24 h47
    have r22 : x22 := by
      by_contra no
      exact c183 no r38 h24
    exact c746 r38 r22 r2 h24
  have c754 (h29 : x29) (h52 : x52) : False := by
    have r30 : x30 := by
      by_contra no
      exact c251 h29 h52 no
    have r36 : x36 := by
      by_contra no
      exact c252 h29 h52 no
    exact c255 h29 r30 r36 h52
  have c755 (h23 : x23) (h52 : x52) (h39 : ¬ x39) (h40 : ¬ x40) (h22 : x22) (h38 : ¬ x38) (h47 : ¬ x47) : False := by
    have r24 : ¬ x24 := fun no => c752 no h47
    have r1 : ¬ x1 := fun no => c620 no h22
    have r9 : ¬ x9 := fun no => c14 r1 r24 no
    have r44 : x44 := by
      by_contra no
      exact c738 no r9
    have r50 : x50 := by
      by_contra no
      exact c294 h38 no r44
    have r4 : ¬ x4 := fun no => c13 r1 r24 no
    have r45 : x45 := by
      by_contra no
      exact c727 no r1 r24 r4
    have r51 : x51 := by
      by_contra no
      exact c299 h38 no r45
    have r37 : ¬ x37 := fun no => c587 h22 no
    have r41 : ¬ x41 := fun no => c279 r37 h47 no
    have r54 : x54 := by
      by_contra no
      exact c314 r41 no r45
    have r53 : x53 := by
      by_contra no
      exact c688 h47 r37 no
    have r43 : ¬ x43 := fun no => c595 h23 no
    have r42 : ¬ x42 := fun no => c735 no h23
    have r49 : x49 := by
      by_contra no
      exact c558 r45 r41 h38 r43 h40 r37 r54 r51 h47 no
    have r55 : x55 := by
      by_contra no
      exact c728 r42 r45 r41 r44 no r53
    have r48 : x48 := by
      by_contra no
      exact c554 r44 r41 h38 r42 h39 r37 r53 r50 h47 no
    exact c340 r48 r49 h52 r55
  have c756 (h52 : x52) (h39 : ¬ x39) (h40 : ¬ x40) (h22 : x22) (h38 : ¬ x38) (h47 : ¬ x47) : False := by
    have r2 : ¬ x2 := fun no => c733 no h47
    have r24 : ¬ x24 := fun no => c752 no h47
    have r1 : ¬ x1 := fun no => c620 no h22
    have r9 : ¬ x9 := fun no => c14 r1 r24 no
    have r44 : x44 := by
      by_contra no
      exact c738 no r9
    have r50 : x50 := by
      by_contra no
      exact c294 h38 no r44
    have r28 : ¬ x28 := fun no => c744 r50 no
    have r13 : ¬ x13 := fun no => c34 r2 r28 no
    have r4 : ¬ x4 := fun no => c13 r1 r24 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r37 : ¬ x37 := fun no => c587 h22 no
    have r53 : x53 := by
      by_contra no
      exact c688 h47 r37 no
    have r41 : ¬ x41 := fun no => c279 r37 h47 no
    have r29 : ¬ x29 := fun no => c754 no h52
    have r14 : ¬ x14 := fun no => c39 r2 r29 no
    have r5 : ¬ x5 := fun no => c38 r2 r29 no
    have r19 : ¬ x19 := fun no => c406 no r13 r4 r14 r5 r2 r50 r34 r28 r29
    have r16 : ¬ x16 := fun no => c157 no r53 r19
    have r23 : ¬ x23 := fun no => c755 no h52 h39 h40 h22 h38 h47
    have r8 : ¬ x8 := fun no => c9 r1 r23 no
    have r3 : ¬ x3 := fun no => c8 r1 r23 no
    have r31 : ¬ x31 := fun no => c199 r23 r41 no
    exact c367 r41 r31 r16 r24 r9 r4 r23 r8 r3 r1
  have c757 (h39 : ¬ x39) (h40 : ¬ x40) (h22 : x22) (h38 : ¬ x38) (h47 : ¬ x47) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r24 : ¬ x24 := fun no => c752 no h47
    have r1 : ¬ x1 := fun no => c620 no h22
    have r9 : ¬ x9 := fun no => c14 r1 r24 no
    have r44 : x44 := by
      by_contra no
      exact c738 no r9
    have r50 : x50 := by
      by_contra no
      exact c294 h38 no r44
    have r4 : ¬ x4 := fun no => c13 r1 r24 no
    have r45 : x45 := by
      by_contra no
      exact c727 no r1 r24 r4
    have r51 : x51 := by
      by_contra no
      exact c299 h38 no r45
    have r52 : ¬ x52 := fun no => c756 no h39 h40 h22 h38 h47
    have r46 : ¬ x46 := fun no => c304 h39 r52 no
    exact c565 r45 r44 h38 r46 h40 h39 r56 r51 r50 r52
  have c758 (h39 : x39) (h22 : x22) : False := by
    have r29 : x29 := by
      by_contra no
      exact c187 h22 h39 no
    have r25 : x25 := by
      by_contra no
      exact c186 h22 h39 no
    exact c190 h22 r25 r29 h39
  have c759 (h40 : x40) (h22 : x22) : False := by
    have r26 : x26 := by
      by_contra no
      exact c191 h22 h40 no
    have r30 : x30 := by
      by_contra no
      exact c192 h22 h40 no
    exact c195 h22 r26 r30 h40
  have c760 (h39 : ¬ x39) (h22 : x22) (h47 : ¬ x47) (h38 : ¬ x38) : False := by
    have r40 : x40 := by
      by_contra no
      exact c757 h39 no h22 h38 h47
    exact c759 r40 h22
  have c761 (h22 : x22) (h38 : ¬ x38) (h47 : ¬ x47) : False := by
    have r39 : ¬ x39 := fun no => c758 no h22
    exact c760 r39 h22 h47 h38
  have c762 (h39 : ¬ x39) (h34 : x34) (h22 : ¬ x22) (h38 : ¬ x38) (h24 : ¬ x24) : False := by
    have r44 : x44 := by
      by_contra no
      exact c214 h24 no h34
    have r28 : ¬ x28 := fun no => c184 h22 h38 no
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r25 : ¬ x25 := fun no => c188 h22 h39 no
    have r29 : ¬ x29 := fun no => c189 h22 h39 no
    exact c506 h34 r28 h24 r29 r25 h22 r50 r44 h38 h39
  have c763 (h29 : ¬ x29) (h52 : ¬ x52) (h2 : ¬ x2) : False := by
    have r14 : ¬ x14 := fun no => c39 h2 h29 no
    have r5 : ¬ x5 := fun no => c38 h2 h29 no
    have r30 : ¬ x30 := fun no => c253 h29 h52 no
    have r36 : ¬ x36 := fun no => c254 h29 h52 no
    have r15 : ¬ x15 := fun no => c153 r14 h52 no
    have r21 : ¬ x21 := fun no => c154 r14 h52 no
    have r6 : ¬ x6 := fun no => c43 h2 r30 no
    exact c411 h52 r36 r21 r30 r15 r6 h29 r14 r5 h2
  have c764 (h37 : ¬ x37) (h41 : ¬ x41) (h38 : ¬ x38) (h47 : ¬ x47) : False := by
    have r24 : ¬ x24 := fun no => c752 no h47
    have r22 : ¬ x22 := fun no => c761 no h38 h47
    have r2 : ¬ x2 := fun no => c733 no h47
    have r28 : ¬ x28 := fun no => c184 r22 h38 no
    have r4 : ¬ x4 := fun no => c33 r2 r28 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r39 : x39 := by
      by_contra no
      exact c762 no r34 r22 h38 r24
    have r7 : ¬ x7 := fun no => c662 no r39
    have r13 : ¬ x13 := fun no => c34 r2 r28 no
    have r9 : ¬ x9 := fun no => c83 r7 h38 no
    have r1 : x1 := by
      by_contra no
      exact c355 h38 r28 r13 r24 r9 r4 r22 r7 r2 no
    have r23 : ¬ x23 := fun no => c603 r1 no
    have r31 : ¬ x31 := fun no => c199 r23 h41 no
    have r27 : ¬ x27 := fun no => c179 r22 h37 no
    exact c491 h47 h41 r31 h38 r28 r24 h37 r27 r23 r22
  have c766 (h42 : x42) (h51 : x51) (h38 : ¬ x38) (h47 : ¬ x47) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r54 : x54 := by
      by_contra no
      exact c334 h47 no h51
    have r41 : ¬ x41 := fun no => c593 no r54
    have r37 : x37 := by
      by_contra no
      exact c764 no r41 h38 h47
    have r49 : ¬ x49 := fun no => c579 r37 no
    have r24 : ¬ x24 := fun no => c752 no h47
    have r22 : ¬ x22 := fun no => c761 no h38 h47
    have r2 : ¬ x2 := fun no => c733 no h47
    have r28 : ¬ x28 := fun no => c184 r22 h38 no
    have r4 : ¬ x4 := fun no => c33 r2 r28 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r39 : x39 := by
      by_contra no
      exact c762 no r34 r22 h38 r24
    have r52 : ¬ x52 := fun no => c605 r39 no
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r55 : ¬ x55 := fun no => c638 h42 no
    have r48 : ¬ x48 := fun no => c285 r37 r39 h42 no
    exact c573 h51 r50 h47 r52 r49 r48 r56 r54 r53 r55
  have c767 (h51 : x51) (h38 : ¬ x38) (h47 : ¬ x47) : False := by
    have r24 : ¬ x24 := fun no => c752 no h47
    have r22 : ¬ x22 := fun no => c761 no h38 h47
    have r2 : ¬ x2 := fun no => c733 no h47
    have r28 : ¬ x28 := fun no => c184 r22 h38 no
    have r4 : ¬ x4 := fun no => c33 r2 r28 no
    have r34 : x34 := by
      by_contra no
      exact c715 no r4
    have r39 : x39 := by
      by_contra no
      exact c762 no r34 r22 h38 r24
    have r7 : ¬ x7 := fun no => c662 no r39
    have r13 : ¬ x13 := fun no => c34 r2 r28 no
    have r9 : ¬ x9 := fun no => c83 r7 h38 no
    have r1 : x1 := by
      by_contra no
      exact c355 h38 r28 r13 r24 r9 r4 r22 r7 r2 no
    have r25 : ¬ x25 := fun no => c636 no r1
    have r23 : ¬ x23 := fun no => c603 r1 no
    have r44 : x44 := by
      by_contra no
      exact c214 r24 no r34
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : x53 := by
      by_contra no
      exact c329 h47 no r50
    have r54 : x54 := by
      by_contra no
      exact c334 h47 no h51
    have r41 : ¬ x41 := fun no => c593 no r54
    have r31 : ¬ x31 := fun no => c199 r23 r41 no
    have r42 : ¬ x42 := fun no => c766 no h51 h38 h47
    have r32 : ¬ x32 := fun no => c204 r23 r42 no
    exact c518 r34 r31 r24 r32 r25 r23 r53 r44 r41 r42
  have c768 (h38 : ¬ x38) (h47 : ¬ x47) : False := by
    have r22 : ¬ x22 := fun no => c761 no h38 h47
    have r28 : ¬ x28 := fun no => c184 r22 h38 no
    have r51 : ¬ x51 := fun no => c767 no h38 h47
    have r30 : ¬ x30 := fun no => c248 r28 r51 no
    exact c707 r51 r30 r22 r28
  have c769 (h23 : ¬ x23) (h41 : ¬ x41) (h22 : ¬ x22) (h27 : x27) (h24 : ¬ x24) (h28 : x28) (h47 : ¬ x47) (h38 : x38) (h37 : x37) : False := by
    have r31 : x31 := by
      by_contra no
      exact c493 h28 h27 h22 no h24 h23 h47 h38 h37 h41
    exact c199 h23 h41 r31
  have c770 (h13 : ¬ x13) (h15 : ¬ x15) (h38 : x38) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r50 : ¬ x50 := fun no => c706 h38 no
    have r52 : ¬ x52 := fun no => c344 r50 r56 no
    have r51 : ¬ x51 := fun no => c591 h38 no
    have r14 : ¬ x14 := fun no => c143 h13 r50 no
    have r19 : ¬ x19 := fun no => c144 h13 r50 no
    have r20 : ¬ x20 := fun no => c149 h13 r51 no
    have r21 : ¬ x21 := fun no => c154 r14 r52 no
    exact c483 r56 r52 r21 r51 r20 h15 r50 r19 r14 h13
  have c771 (h1 : ¬ x1) (h4 : ¬ x4) (h13 : x13) (h47 : ¬ x47) : False := by
    have r38 : x38 := by
      by_contra no
      exact c768 no h47
    have r50 : ¬ x50 := fun no => c706 r38 no
    have r28 : x28 := by
      by_contra no
      exact c703 r50 no
    have r7 : ¬ x7 := fun no => c665 r38 no
    have r24 : ¬ x24 := fun no => c752 no h47
    have r22 : ¬ x22 := fun no => c181 no r38 r24
    have r2 : ¬ x2 := fun no => c733 no h47
    have r9 : ¬ x9 := fun no => c14 h1 r24 no
    exact c358 h13 r7 r2 r9 h4 h1 r38 r28 r22 r24
  have c772 (h4 : ¬ x4) (h13 : x13) (h47 : ¬ x47) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r12 : x12 := by
      by_contra no
      exact c128 no h47 h13
    have r48 : ¬ x48 := fun no => c711 no r12
    have r24 : ¬ x24 := fun no => c752 no h47
    have r38 : x38 := by
      by_contra no
      exact c768 no h47
    have r22 : ¬ x22 := fun no => c181 no r38 r24
    have r2 : ¬ x2 := fun no => c733 no h47
    have r50 : ¬ x50 := fun no => c706 r38 no
    have r52 : ¬ x52 := fun no => c344 r50 r56 no
    have r29 : x29 := by
      by_contra no
      exact c763 no r52 r2
    have r39 : x39 := by
      by_contra no
      exact c189 r22 no r29
    have r28 : x28 := by
      by_contra no
      exact c703 r50 no
    have r27 : x27 := by
      by_contra no
      exact c228 no h47 r28
    have r37 : x37 := by
      by_contra no
      exact c278 no h47 r38
    have r49 : ¬ x49 := fun no => c579 r37 no
    have r51 : ¬ x51 := fun no => c591 r38 no
    have r34 : x34 := by
      by_contra no
      exact c715 no h4
    have r44 : x44 := by
      by_contra no
      exact c214 r24 no r34
    have r1 : x1 := by
      by_contra no
      exact c771 no h4 h13 h47
    have r23 : ¬ x23 := fun no => c603 r1 no
    have r25 : ¬ x25 := fun no => c636 no r1
    have r41 : x41 := by
      by_contra no
      exact c769 r23 no r22 r27 r24 r28 h47 r38 r37
    have r42 : x42 := by
      by_contra no
      exact c632 no r29 r39 r25 r23 r22 r48
    have r54 : ¬ x54 := fun no => c593 r41 no
    have r53 : ¬ x53 := fun no => c310 r41 r42 r44 no
    have r55 : ¬ x55 := fun no => c638 r42 no
    exact c571 r56 r55 r52 r54 r51 r49 r53 r50 r48 h47
  have c773 (h13 : x13) (h47 : ¬ x47) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r24 : ¬ x24 := fun no => c752 no h47
    have r38 : x38 := by
      by_contra no
      exact c768 no h47
    have r22 : ¬ x22 := fun no => c181 no r38 r24
    have r2 : ¬ x2 := fun no => c733 no h47
    have r50 : ¬ x50 := fun no => c706 r38 no
    have r52 : ¬ x52 := fun no => c344 r50 r56 no
    have r29 : x29 := by
      by_contra no
      exact c763 no r52 r2
    have r39 : x39 := by
      by_contra no
      exact c189 r22 no r29
    have r28 : x28 := by
      by_contra no
      exact c703 r50 no
    have r27 : x27 := by
      by_contra no
      exact c228 no h47 r28
    have r37 : x37 := by
      by_contra no
      exact c278 no h47 r38
    have r49 : ¬ x49 := fun no => c579 r37 no
    have r51 : ¬ x51 := fun no => c591 r38 no
    have r12 : x12 := by
      by_contra no
      exact c128 no h47 h13
    have r48 : ¬ x48 := fun no => c711 no r12
    have r4 : x4 := by
      by_contra no
      exact c772 no h13 h47
    have r1 : x1 := by
      by_contra no
      exact c13 no r24 r4
    have r23 : ¬ x23 := fun no => c603 r1 no
    have r25 : ¬ x25 := fun no => c636 no r1
    have r41 : x41 := by
      by_contra no
      exact c769 r23 no r22 r27 r24 r28 h47 r38 r37
    have r42 : x42 := by
      by_contra no
      exact c632 no r29 r39 r25 r23 r22 r48
    have r54 : ¬ x54 := fun no => c593 r41 no
    have r55 : ¬ x55 := fun no => c638 r42 no
    have r53 : x53 := by
      by_contra no
      exact c571 r56 r55 r52 r54 r51 r49 no r50 r48 h47
    have r44 : x44 := by
      by_contra no
      exact c307 r41 r53 no
    exact c310 r41 r42 r44 r53
  have c774 (h47 : ¬ x47) : False := by
    have r38 : x38 := by
      by_contra no
      exact c768 no h47
    have r51 : ¬ x51 := fun no => c591 r38 no
    have r13 : ¬ x13 := fun no => c773 no h47
    have r15 : ¬ x15 := fun no => c148 r13 r51 no
    exact c770 r13 r15 r38
  have c775 (h27 : x27) : False := by
    have r47 : x47 := by
      by_contra no
      exact c774 no
    exact c645 h27 r47
  have c776 (h38 : x38) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r47 : x47 := by
      by_contra no
      exact c774 no
    have r27 : ¬ x27 := fun no => c775 no
    have r51 : ¬ x51 := fun no => c591 h38 no
    have r50 : ¬ x50 := fun no => c706 h38 no
    have r54 : ¬ x54 := fun no => c332 r47 no r51
    have r52 : ¬ x52 := fun no => c344 r50 r56 no
    have r53 : ¬ x53 := fun no => c327 r47 no r50
    have r28 : x28 := by
      by_contra no
      exact c703 r50 no
    have r55 : ¬ x55 := fun no => c349 r53 r56 no
    have r2 : ¬ x2 := fun no => c690 r28 no
    have r12 : ¬ x12 := fun no => c29 r2 r27 no
    have r3 : ¬ x3 := fun no => c28 r2 r27 no
    have r29 : x29 := by
      by_contra no
      exact c763 no r52 r2
    have r48 : x48 := by
      by_contra no
      exact c617 r29 r47 no r50
    have r49 : ¬ x49 := fun no => c572 no r48 r47 r52 r51 r50 r55 r54 r53 r56
    have r30 : ¬ x30 := fun no => c238 r27 r49 no
    have r33 : ¬ x33 := fun no => c239 r27 r49 no
    have r18 : ¬ x18 := fun no => c139 r12 r49 no
    have r15 : ¬ x15 := fun no => c138 r12 r49 no
    have r6 : ¬ x6 := fun no => c43 r2 r30 no
    exact c399 r49 r33 r18 r30 r15 r6 r27 r12 r3 r2
  have c777 (h37 : x37) : False := by
    have r38 : ¬ x38 := fun no => c776 no
    have r47 : x47 := by
      by_contra no
      exact c774 no
    exact c276 h37 r47 r38
  have c780 (h53 : ¬ x53) (h32 : ¬ x32) (h31 : ¬ x31) (h54 : ¬ x54) (h34 : ¬ x34) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r33 : ¬ x33 := fun no => c263 h31 h54 no
    have r36 : ¬ x36 := fun no => c274 h34 r56 no
    have r35 : ¬ x35 := fun no => c273 h34 r56 no
    have r55 : ¬ x55 := fun no => c349 h53 r56 no
    exact c547 r56 r55 r36 h54 r35 r33 h53 h34 h32 h31
  have c781 (h53 : x53) (h50 : x50) : False := by
    have r47 : x47 := by
      by_contra no
      exact c774 no
    have r48 : x48 := by
      by_contra no
      exact c326 r47 h53 no
    exact c330 r47 r48 h50 h53
  have c782 (h22 : ¬ x22) : False := by
    have r38 : ¬ x38 := fun no => c776 no
    have r47 : x47 := by
      by_contra no
      exact c774 no
    have r27 : ¬ x27 := fun no => c775 no
    have r37 : ¬ x37 := fun no => c777 no
    have r56 : ¬ x56 := fun no => c701 no
    have r24 : ¬ x24 := fun no => c183 h22 r38 no
    have r28 : ¬ x28 := fun no => c184 h22 r38 no
    have r23 : ¬ x23 := fun no => c178 h22 r37 no
    have r50 : x50 := by
      by_contra no
      exact c703 no r28
    have r53 : ¬ x53 := fun no => c781 no r50
    have r41 : x41 := by
      by_contra no
      exact c599 r23 no r53
    have r31 : ¬ x31 := fun no => c494 no r27 r23 r28 r24 h22 r47 r41 r37 r38
    have r54 : ¬ x54 := fun no => c348 r53 r56 no
    have r34 : ¬ x34 := fun no => c259 r31 r53 no
    have r32 : ¬ x32 := fun no => c258 r31 r53 no
    exact c780 r53 r32 r31 r54 r34
  have c783 (h1 : x1) : False := by
    have r22 : x22 := by
      by_contra no
      exact c782 no
    exact c620 h1 r22
  have c786 (h31 : ¬ x31) (h34 : ¬ x34) (h53 : ¬ x53) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r54 : ¬ x54 := fun no => c348 h53 r56 no
    have r32 : ¬ x32 := fun no => c258 h31 h53 no
    exact c780 h53 r32 h31 r54 h34
  have c787 (h3 : x3) (h31 : x31) (h4 : x4) : False := by
    have r16 : x16 := by
      by_contra no
      exact c47 h3 h31 no
    exact c50 h3 h4 r16 h31
  have c788 (h41 : x41) (h34 : ¬ x34) (h53 : ¬ x53) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r1 : ¬ x1 := fun no => c783 no
    have r4 : x4 := by
      by_contra no
      exact c715 h34 no
    have r31 : x31 := by
      by_contra no
      exact c786 no h34 h53
    have r3 : ¬ x3 := fun no => c787 no r31 r4
    have r54 : ¬ x54 := fun no => c348 h53 r56 no
    have r36 : ¬ x36 := fun no => c274 h34 r56 no
    have r55 : ¬ x55 := fun no => c349 h53 r56 no
    have r35 : ¬ x35 := fun no => c273 h34 r56 no
    have r32 : x32 := by
      by_contra no
      exact c726 no r55 r3
    have r33 : ¬ x33 := fun no => c548 no r32 r31 r36 r35 h34 r55 r54 h53 r56
    have r18 : ¬ x18 := fun no => c59 r3 r33 no
    have r24 : x24 := by
      by_contra no
      exact c13 r1 no r4
    have r44 : ¬ x44 := fun no => c750 no r24
    have r45 : ¬ x45 := fun no => c217 r24 no r35
    have r46 : ¬ x46 := fun no => c324 r44 r56 no
    have r25 : x25 := by
      by_contra no
      exact c613 no r1 r46
    have r26 : ¬ x26 := fun no => c528 no r25 r24 r36 r35 h34 r46 r45 r44 r56
    have r11 : ¬ x11 := fun no => c24 r1 r26 no
    have r6 : ¬ x6 := fun no => c23 r1 r26 no
    have r8 : ¬ x8 := fun no => c625 no h41
    have r23 : ¬ x23 := fun no => c640 no h41
    have r42 : x42 := by
      by_contra no
      exact c619 r25 h41 r44 no
    have r43 : ¬ x43 := fun no => c568 no r42 h41 r46 r45 r44 r55 r54 h53 r56
    exact c375 r43 r33 r18 r26 r11 r6 r23 r8 r3 r1
  have c789 (h34 : ¬ x34) (h53 : ¬ x53) : False := by
    have r1 : ¬ x1 := fun no => c783 no
    have r56 : ¬ x56 := fun no => c701 no
    have r55 : ¬ x55 := fun no => c349 h53 r56 no
    have r54 : ¬ x54 := fun no => c348 h53 r56 no
    have r35 : ¬ x35 := fun no => c273 h34 r56 no
    have r4 : x4 := by
      by_contra no
      exact c715 h34 no
    have r24 : x24 := by
      by_contra no
      exact c13 r1 no r4
    have r44 : ¬ x44 := fun no => c750 no r24
    have r45 : ¬ x45 := fun no => c217 r24 no r35
    have r46 : ¬ x46 := fun no => c324 r44 r56 no
    have r41 : ¬ x41 := fun no => c788 no h34 h53
    have r43 : ¬ x43 := fun no => c313 r41 r54 no
    have r42 : ¬ x42 := fun no => c308 r41 h53 no
    exact c567 r56 r55 r46 r54 r45 r43 h53 r44 r42 r41
  have c790 (h41 : ¬ x41) (h53 : ¬ x53) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r55 : ¬ x55 := fun no => c349 h53 r56 no
    have r54 : ¬ x54 := fun no => c348 h53 r56 no
    have r44 : ¬ x44 := fun no => c309 h41 h53 no
    have r45 : ¬ x45 := fun no => c314 h41 r54 no
    have r43 : ¬ x43 := fun no => c313 h41 r54 no
    have r42 : ¬ x42 := fun no => c308 h41 h53 no
    have r46 : ¬ x46 := fun no => c324 r44 r56 no
    exact c567 r56 r55 r46 r54 r45 r43 h53 r44 r42 h41
  have c791 (h43 : ¬ x43) (h41 : x41) : False := by
    have r1 : ¬ x1 := fun no => c783 no
    have r23 : ¬ x23 := fun no => c640 no h41
    have r3 : ¬ x3 := fun no => c8 r1 r23 no
    have r8 : ¬ x8 := fun no => c625 no h41
    have r26 : ¬ x26 := fun no => c208 r23 h43 no
    have r33 : ¬ x33 := fun no => c209 r23 h43 no
    have r18 : ¬ x18 := fun no => c109 r8 h43 no
    have r11 : ¬ x11 := fun no => c108 r8 h43 no
    have r6 : ¬ x6 := fun no => c23 r1 r26 no
    exact c375 h43 r33 r18 r26 r11 r6 r23 r8 r3 r1
  have c793 (h16 : ¬ x16) (h53 : ¬ x53) : False := by
    have r56 : ¬ x56 := fun no => c701 no
    have r55 : ¬ x55 := fun no => c349 h53 r56 no
    have r54 : ¬ x54 := fun no => c348 h53 r56 no
    have r17 : ¬ x17 := fun no => c158 h16 h53 no
    have r19 : ¬ x19 := fun no => c159 h16 h53 no
    have r18 : ¬ x18 := fun no => c163 h16 r54 no
    have r20 : ¬ x20 := fun no => c164 h16 r54 no
    have r21 : ¬ x21 := fun no => c169 r17 r55 no
    exact c487 r56 r55 r21 r54 r20 r18 h53 r19 r17 h16
  have c795 (h44 : ¬ x44) (h53 : ¬ x53) : False := by
    have r1 : ¬ x1 := fun no => c783 no
    have r56 : ¬ x56 := fun no => c701 no
    have r41 : x41 := by
      by_contra no
      exact c790 no h53
    have r43 : x43 := by
      by_contra no
      exact c791 no r41
    have r23 : ¬ x23 := fun no => c640 no r41
    have r55 : ¬ x55 := fun no => c349 h53 r56 no
    have r3 : ¬ x3 := fun no => c8 r1 r23 no
    have r32 : x32 := by
      by_contra no
      exact c726 no r55 r3
    have r42 : x42 := by
      by_contra no
      exact c204 r23 no r32
    have r54 : ¬ x54 := fun no => c348 h53 r56 no
    have r45 : ¬ x45 := fun no => c323 h44 r56 no
    have r46 : ¬ x46 := fun no => c324 h44 r56 no
    exact c568 r43 r42 r41 r46 r45 h44 r55 r54 h53 r56
  have c796 (h34 : x34) (h53 : ¬ x53) : False := by
    have r1 : ¬ x1 := fun no => c783 no
    have r31 : x31 := by
      by_contra no
      exact c259 no h53 h34
    have r41 : x41 := by
      by_contra no
      exact c790 no h53
    have r8 : ¬ x8 := fun no => c625 no r41
    have r23 : ¬ x23 := fun no => c640 no r41
    have r3 : ¬ x3 := fun no => c8 r1 r23 no
    have r16 : x16 := by
      by_contra no
      exact c793 no h53
    have r44 : x44 := by
      by_contra no
      exact c795 no h53
    have r24 : ¬ x24 := fun no => c750 r44 no
    have r4 : ¬ x4 := fun no => c13 r1 r24 no
    have r9 : ¬ x9 := fun no => c14 r1 r24 no
    exact c370 r16 r8 r3 r9 r4 r1 r41 r31 r23 r24
  have c797 (h53 : ¬ x53) : False := by
    have r34 : x34 := by
      by_contra no
      exact c789 no h53
    exact c796 r34 h53
  have c798 (h48 : ¬ x48) : False := by
    have r53 : x53 := by
      by_contra no
      exact c797 no
    have r47 : x47 := by
      by_contra no
      exact c774 no
    exact c326 r47 r53 h48
  have c799 (h50 : ¬ x50) : False := by
    have r53 : x53 := by
      by_contra no
      exact c797 no
    have r47 : x47 := by
      by_contra no
      exact c774 no
    exact c327 r47 r53 h50
  have c800  : False := by
    have r48 : x48 := by
      by_contra no
      exact c798 no
    have r53 : x53 := by
      by_contra no
      exact c797 no
    have r47 : x47 := by
      by_contra no
      exact c774 no
    have r50 : x50 := by
      by_contra no
      exact c799 no
    exact c330 r47 r48 r50 r53
  exact c800
end Erdos107.FiveTurn
