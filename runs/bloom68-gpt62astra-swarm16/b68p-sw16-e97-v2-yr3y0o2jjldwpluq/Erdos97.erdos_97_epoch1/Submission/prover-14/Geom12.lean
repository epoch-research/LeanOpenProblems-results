import Submission.GeomCore12
import Submission.GeomData12
import Submission.CertData

/-! # Geometry of the certified root box -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
open E97Geo E97Geometry
namespace E97Geo

private def VC (i : Fin 168) : Prop := ilin (X i) E97Cert.C = cx i ∧ ilin (Y i) E97Cert.C = cy i
private def VW (i : Fin 168) : Prop := (∑ k, |X i k| : ℤ) ≤ 4 ∧ (∑ k, |Y i k| : ℤ) ≤ 4
private def VS (i : Fin 168) : Prop := ∀ j, i ≠ j → 2*(4*(2^48))*(|U i| + |V i| ) < U i*(cx i-cx j) + V i*(cy i-cy j)
private def VN (i : Fin 168) : Prop := ∀ a b, N i a = N i b → a = b
private def VM (i : Fin 168) : Prop := ∀ b, m0 i b*m0 i b+3*m2 i b*m2 i b=4 ∧ m1 i b*m1 i b+3*m3 i b*m3 i b=12 ∧ m0 i b*m1 i b+3*m2 i b*m3 i b=0
private def VE (i : Fin 168) : Prop := ∀ b k, 2*(X i k-X (N i b) k) = m0 i b * E97Cert.H (E i b) k + m1 i b * E97Cert.L (E i b) k ∧ 2*(Y i k-Y (N i b) k) = m2 i b * E97Cert.H (E i b) k + m3 i b * E97Cert.L (E i b) k
private abbrev tests (i : Fin 168) : Prop := VC i ∧ VW i ∧ VS i ∧ VN i ∧ VM i ∧ VE i
private theorem ok0 : tests 0 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok1 : tests 1 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok2 : tests 2 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok3 : tests 3 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok4 : tests 4 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok5 : tests 5 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok6 : tests 6 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok7 : tests 7 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok8 : tests 8 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok9 : tests 9 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok10 : tests 10 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok11 : tests 11 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok12 : tests 12 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok13 : tests 13 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok14 : tests 14 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok15 : tests 15 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok16 : tests 16 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok17 : tests 17 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok18 : tests 18 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok19 : tests 19 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok20 : tests 20 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok21 : tests 21 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok22 : tests 22 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok23 : tests 23 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok24 : tests 24 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok25 : tests 25 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok26 : tests 26 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok27 : tests 27 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok28 : tests 28 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok29 : tests 29 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok30 : tests 30 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok31 : tests 31 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok32 : tests 32 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok33 : tests 33 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok34 : tests 34 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok35 : tests 35 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok36 : tests 36 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok37 : tests 37 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok38 : tests 38 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok39 : tests 39 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok40 : tests 40 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok41 : tests 41 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok42 : tests 42 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok43 : tests 43 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok44 : tests 44 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok45 : tests 45 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok46 : tests 46 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok47 : tests 47 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok48 : tests 48 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok49 : tests 49 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok50 : tests 50 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok51 : tests 51 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok52 : tests 52 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok53 : tests 53 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok54 : tests 54 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok55 : tests 55 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok56 : tests 56 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok57 : tests 57 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok58 : tests 58 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok59 : tests 59 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok60 : tests 60 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok61 : tests 61 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok62 : tests 62 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok63 : tests 63 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok64 : tests 64 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok65 : tests 65 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok66 : tests 66 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok67 : tests 67 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok68 : tests 68 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok69 : tests 69 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok70 : tests 70 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok71 : tests 71 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok72 : tests 72 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok73 : tests 73 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok74 : tests 74 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok75 : tests 75 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok76 : tests 76 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok77 : tests 77 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok78 : tests 78 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok79 : tests 79 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok80 : tests 80 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok81 : tests 81 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok82 : tests 82 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok83 : tests 83 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok84 : tests 84 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok85 : tests 85 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok86 : tests 86 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok87 : tests 87 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok88 : tests 88 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok89 : tests 89 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok90 : tests 90 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok91 : tests 91 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok92 : tests 92 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok93 : tests 93 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok94 : tests 94 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok95 : tests 95 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok96 : tests 96 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok97 : tests 97 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok98 : tests 98 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok99 : tests 99 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok100 : tests 100 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok101 : tests 101 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok102 : tests 102 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok103 : tests 103 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok104 : tests 104 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok105 : tests 105 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok106 : tests 106 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok107 : tests 107 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok108 : tests 108 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok109 : tests 109 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok110 : tests 110 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok111 : tests 111 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok112 : tests 112 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok113 : tests 113 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok114 : tests 114 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok115 : tests 115 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok116 : tests 116 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok117 : tests 117 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok118 : tests 118 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok119 : tests 119 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok120 : tests 120 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok121 : tests 121 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok122 : tests 122 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok123 : tests 123 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok124 : tests 124 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok125 : tests 125 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok126 : tests 126 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok127 : tests 127 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok128 : tests 128 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok129 : tests 129 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok130 : tests 130 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok131 : tests 131 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok132 : tests 132 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok133 : tests 133 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok134 : tests 134 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok135 : tests 135 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok136 : tests 136 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok137 : tests 137 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok138 : tests 138 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok139 : tests 139 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok140 : tests 140 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok141 : tests 141 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok142 : tests 142 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok143 : tests 143 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok144 : tests 144 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok145 : tests 145 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok146 : tests 146 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok147 : tests 147 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok148 : tests 148 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok149 : tests 149 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok150 : tests 150 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok151 : tests 151 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok152 : tests 152 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok153 : tests 153 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok154 : tests 154 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok155 : tests 155 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok156 : tests 156 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok157 : tests 157 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok158 : tests 158 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok159 : tests 159 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok160 : tests 160 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok161 : tests 161 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok162 : tests 162 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok163 : tests 163 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok164 : tests 164 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok165 : tests 165 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok166 : tests 166 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem ok167 : tests 167 := by
  unfold tests VC VW VS VN VM VE; decide +kernel
private theorem certified (i : Fin 168) : tests i := by
  fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
  · exact ok39
  · exact ok40
  · exact ok41
  · exact ok42
  · exact ok43
  · exact ok44
  · exact ok45
  · exact ok46
  · exact ok47
  · exact ok48
  · exact ok49
  · exact ok50
  · exact ok51
  · exact ok52
  · exact ok53
  · exact ok54
  · exact ok55
  · exact ok56
  · exact ok57
  · exact ok58
  · exact ok59
  · exact ok60
  · exact ok61
  · exact ok62
  · exact ok63
  · exact ok64
  · exact ok65
  · exact ok66
  · exact ok67
  · exact ok68
  · exact ok69
  · exact ok70
  · exact ok71
  · exact ok72
  · exact ok73
  · exact ok74
  · exact ok75
  · exact ok76
  · exact ok77
  · exact ok78
  · exact ok79
  · exact ok80
  · exact ok81
  · exact ok82
  · exact ok83
  · exact ok84
  · exact ok85
  · exact ok86
  · exact ok87
  · exact ok88
  · exact ok89
  · exact ok90
  · exact ok91
  · exact ok92
  · exact ok93
  · exact ok94
  · exact ok95
  · exact ok96
  · exact ok97
  · exact ok98
  · exact ok99
  · exact ok100
  · exact ok101
  · exact ok102
  · exact ok103
  · exact ok104
  · exact ok105
  · exact ok106
  · exact ok107
  · exact ok108
  · exact ok109
  · exact ok110
  · exact ok111
  · exact ok112
  · exact ok113
  · exact ok114
  · exact ok115
  · exact ok116
  · exact ok117
  · exact ok118
  · exact ok119
  · exact ok120
  · exact ok121
  · exact ok122
  · exact ok123
  · exact ok124
  · exact ok125
  · exact ok126
  · exact ok127
  · exact ok128
  · exact ok129
  · exact ok130
  · exact ok131
  · exact ok132
  · exact ok133
  · exact ok134
  · exact ok135
  · exact ok136
  · exact ok137
  · exact ok138
  · exact ok139
  · exact ok140
  · exact ok141
  · exact ok142
  · exact ok143
  · exact ok144
  · exact ok145
  · exact ok146
  · exact ok147
  · exact ok148
  · exact ok149
  · exact ok150
  · exact ok151
  · exact ok152
  · exact ok153
  · exact ok154
  · exact ok155
  · exact ok156
  · exact ok157
  · exact ok158
  · exact ok159
  · exact ok160
  · exact ok161
  · exact ok162
  · exact ok163
  · exact ok164
  · exact ok165
  · exact ok166
  · exact ok167
private lemma chkC (i : Fin 168) : ilin (X i) E97Cert.C = cx i ∧ ilin (Y i) E97Cert.C = cy i := (certified i).1
private lemma chkW (i : Fin 168) : (∑ k, |X i k| : ℤ) ≤ 4 ∧ (∑ k, |Y i k| : ℤ) ≤ 4 := (certified i).2.1
private lemma chkS (i : Fin 168) : ∀ j, i ≠ j → 2*(4*(2^48))*(|U i| + |V i| ) < U i*(cx i-cx j) + V i*(cy i-cy j) := (certified i).2.2.1
private lemma chkN (i : Fin 168) : Function.Injective (N i) := fun {_ _} ↦ (certified i).2.2.2.1 _ _
private lemma chkM (i : Fin 168) : ∀ b, m0 i b*m0 i b+3*m2 i b*m2 i b=4 ∧ m1 i b*m1 i b+3*m3 i b*m3 i b=12 ∧ m0 i b*m1 i b+3*m2 i b*m3 i b=0 := (certified i).2.2.2.2.1
private lemma chkE (i : Fin 168) : ∀ b k, 2*(X i k-X (N i b) k) = m0 i b * E97Cert.H (E i b) k + m1 i b * E97Cert.L (E i b) k ∧ 2*(Y i k-Y (N i b) k) = m2 i b * E97Cert.H (E i b) k + m3 i b * E97Cert.L (E i b) k := (certified i).2.2.2.2.2
/-- Every root of the certifying quadratics inside the box yields the required
finite list of 168 strictly exposed, unit-distance-degree-four sites. -/
theorem from_root (t : Fin 56 → ℝ) (ht : ∀ k, |t k - (E97Cert.C k : ℝ) / 2^96| ≤ 1/2^48)
    (hr : ∀ j, (lin (E97Cert.H j) t)^2 + 3*(lin (E97Cert.L j) t)^2 = 4) :
    ∃ x y u v : Fin 168 → ℝ,
      (∀ i j, i ≠ j → u i*x j + v i*y j < u i*x i + v i*y i) ∧ (∀ i, Function.Injective (N i)) ∧
      (∀ i k, (x i - x (N i k))^2 + (y i - y (N i k))^2 = 1) := by
  apply E97Geometry.realize X Y E97Cert.H E97Cert.L U V cx cy E97Cert.C (2^96) (2^48)
    (by decide) (by decide) N E m0 m1 m2 m3 chkC chkW chkS chkN chkM chkE t _ hr
  intro k
  have t0 := (abs_le.mp (ht k)).1
  have t1 := (abs_le.mp (ht k)).2
  rw [abs_le]
  norm_num at t0 t1 ⊢
  constructor <;> linarith only [t0, t1]

end E97Geo
