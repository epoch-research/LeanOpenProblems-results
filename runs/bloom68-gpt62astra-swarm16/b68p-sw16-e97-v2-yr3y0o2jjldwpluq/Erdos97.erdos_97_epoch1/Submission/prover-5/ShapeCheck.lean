import Submission.ShapeData
import Submission.NumCheck

/-! # Finite verification for all 168 outward normals and all 672 neighbor slots -/
namespace Shape97
open E97Arith E97Cert
private def isoOK (i : Fin 168) (k : Fin 4) : Prop :=
  let a := aa i k; let b := ab i k; let c := ba i k; let d := bb i k
  let r := r0 i k; let j := edge i k
  a^2 + 3*c^2 = 4 ∧ b^2 + 3*d^2 = 12 ∧ a*b+3*c*d=0 ∧
    ∀ p : Fin 56, 2*(X i p-X j p) = a*H r p+b*L r p ∧ 2*(Y i p-Y j p) = c*H r p+d*L r p
private instance decIso (i : Fin 168) (k : Fin 4) : Decidable (isoOK i k) := by unfold isoOK; infer_instance
private def ok (i : Fin 168) : Prop :=
  su (fun p => |Xz i p|) 56 ≤ 4 ∧ su (fun p => |Yz i p|) 56 ≤ 4 ∧
  XC i = su (fun p => Xz i p * Cz p) 56 ∧ YC i = su (fun p => Yz i p * Cz p) 56 ∧
  (∀ j : Fin 168, i = j ∨
    8*2^26*(|nx i|+|ny i|) < nx i*(XC i-XC j)+ny i*(YC i-YC j)) ∧
  Function.Injective (edge i) ∧ ∀ k, isoOK i k
private instance decOk (i : Fin 168) : Decidable (ok i) := by unfold ok; infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem ok0 : ok 0 := by decide +kernel
private theorem ok1 : ok 1 := by decide +kernel
private theorem ok2 : ok 2 := by decide +kernel
private theorem ok3 : ok 3 := by decide +kernel
private theorem ok4 : ok 4 := by decide +kernel
private theorem ok5 : ok 5 := by decide +kernel
private theorem ok6 : ok 6 := by decide +kernel
private theorem ok7 : ok 7 := by decide +kernel
private theorem ok8 : ok 8 := by decide +kernel
private theorem ok9 : ok 9 := by decide +kernel
private theorem ok10 : ok 10 := by decide +kernel
private theorem ok11 : ok 11 := by decide +kernel
private theorem ok12 : ok 12 := by decide +kernel
private theorem ok13 : ok 13 := by decide +kernel
private theorem ok14 : ok 14 := by decide +kernel
private theorem ok15 : ok 15 := by decide +kernel
private theorem ok16 : ok 16 := by decide +kernel
private theorem ok17 : ok 17 := by decide +kernel
private theorem ok18 : ok 18 := by decide +kernel
private theorem ok19 : ok 19 := by decide +kernel
private theorem ok20 : ok 20 := by decide +kernel
private theorem ok21 : ok 21 := by decide +kernel
private theorem ok22 : ok 22 := by decide +kernel
private theorem ok23 : ok 23 := by decide +kernel
private theorem ok24 : ok 24 := by decide +kernel
private theorem ok25 : ok 25 := by decide +kernel
private theorem ok26 : ok 26 := by decide +kernel
private theorem ok27 : ok 27 := by decide +kernel
private theorem ok28 : ok 28 := by decide +kernel
private theorem ok29 : ok 29 := by decide +kernel
private theorem ok30 : ok 30 := by decide +kernel
private theorem ok31 : ok 31 := by decide +kernel
private theorem ok32 : ok 32 := by decide +kernel
private theorem ok33 : ok 33 := by decide +kernel
private theorem ok34 : ok 34 := by decide +kernel
private theorem ok35 : ok 35 := by decide +kernel
private theorem ok36 : ok 36 := by decide +kernel
private theorem ok37 : ok 37 := by decide +kernel
private theorem ok38 : ok 38 := by decide +kernel
private theorem ok39 : ok 39 := by decide +kernel
private theorem ok40 : ok 40 := by decide +kernel
private theorem ok41 : ok 41 := by decide +kernel
private theorem ok42 : ok 42 := by decide +kernel
private theorem ok43 : ok 43 := by decide +kernel
private theorem ok44 : ok 44 := by decide +kernel
private theorem ok45 : ok 45 := by decide +kernel
private theorem ok46 : ok 46 := by decide +kernel
private theorem ok47 : ok 47 := by decide +kernel
private theorem ok48 : ok 48 := by decide +kernel
private theorem ok49 : ok 49 := by decide +kernel
private theorem ok50 : ok 50 := by decide +kernel
private theorem ok51 : ok 51 := by decide +kernel
private theorem ok52 : ok 52 := by decide +kernel
private theorem ok53 : ok 53 := by decide +kernel
private theorem ok54 : ok 54 := by decide +kernel
private theorem ok55 : ok 55 := by decide +kernel
private theorem ok56 : ok 56 := by decide +kernel
private theorem ok57 : ok 57 := by decide +kernel
private theorem ok58 : ok 58 := by decide +kernel
private theorem ok59 : ok 59 := by decide +kernel
private theorem ok60 : ok 60 := by decide +kernel
private theorem ok61 : ok 61 := by decide +kernel
private theorem ok62 : ok 62 := by decide +kernel
private theorem ok63 : ok 63 := by decide +kernel
private theorem ok64 : ok 64 := by decide +kernel
private theorem ok65 : ok 65 := by decide +kernel
private theorem ok66 : ok 66 := by decide +kernel
private theorem ok67 : ok 67 := by decide +kernel
private theorem ok68 : ok 68 := by decide +kernel
private theorem ok69 : ok 69 := by decide +kernel
private theorem ok70 : ok 70 := by decide +kernel
private theorem ok71 : ok 71 := by decide +kernel
private theorem ok72 : ok 72 := by decide +kernel
private theorem ok73 : ok 73 := by decide +kernel
private theorem ok74 : ok 74 := by decide +kernel
private theorem ok75 : ok 75 := by decide +kernel
private theorem ok76 : ok 76 := by decide +kernel
private theorem ok77 : ok 77 := by decide +kernel
private theorem ok78 : ok 78 := by decide +kernel
private theorem ok79 : ok 79 := by decide +kernel
private theorem ok80 : ok 80 := by decide +kernel
private theorem ok81 : ok 81 := by decide +kernel
private theorem ok82 : ok 82 := by decide +kernel
private theorem ok83 : ok 83 := by decide +kernel
private theorem ok84 : ok 84 := by decide +kernel
private theorem ok85 : ok 85 := by decide +kernel
private theorem ok86 : ok 86 := by decide +kernel
private theorem ok87 : ok 87 := by decide +kernel
private theorem ok88 : ok 88 := by decide +kernel
private theorem ok89 : ok 89 := by decide +kernel
private theorem ok90 : ok 90 := by decide +kernel
private theorem ok91 : ok 91 := by decide +kernel
private theorem ok92 : ok 92 := by decide +kernel
private theorem ok93 : ok 93 := by decide +kernel
private theorem ok94 : ok 94 := by decide +kernel
private theorem ok95 : ok 95 := by decide +kernel
private theorem ok96 : ok 96 := by decide +kernel
private theorem ok97 : ok 97 := by decide +kernel
private theorem ok98 : ok 98 := by decide +kernel
private theorem ok99 : ok 99 := by decide +kernel
private theorem ok100 : ok 100 := by decide +kernel
private theorem ok101 : ok 101 := by decide +kernel
private theorem ok102 : ok 102 := by decide +kernel
private theorem ok103 : ok 103 := by decide +kernel
private theorem ok104 : ok 104 := by decide +kernel
private theorem ok105 : ok 105 := by decide +kernel
private theorem ok106 : ok 106 := by decide +kernel
private theorem ok107 : ok 107 := by decide +kernel
private theorem ok108 : ok 108 := by decide +kernel
private theorem ok109 : ok 109 := by decide +kernel
private theorem ok110 : ok 110 := by decide +kernel
private theorem ok111 : ok 111 := by decide +kernel
private theorem ok112 : ok 112 := by decide +kernel
private theorem ok113 : ok 113 := by decide +kernel
private theorem ok114 : ok 114 := by decide +kernel
private theorem ok115 : ok 115 := by decide +kernel
private theorem ok116 : ok 116 := by decide +kernel
private theorem ok117 : ok 117 := by decide +kernel
private theorem ok118 : ok 118 := by decide +kernel
private theorem ok119 : ok 119 := by decide +kernel
private theorem ok120 : ok 120 := by decide +kernel
private theorem ok121 : ok 121 := by decide +kernel
private theorem ok122 : ok 122 := by decide +kernel
private theorem ok123 : ok 123 := by decide +kernel
private theorem ok124 : ok 124 := by decide +kernel
private theorem ok125 : ok 125 := by decide +kernel
private theorem ok126 : ok 126 := by decide +kernel
private theorem ok127 : ok 127 := by decide +kernel
private theorem ok128 : ok 128 := by decide +kernel
private theorem ok129 : ok 129 := by decide +kernel
private theorem ok130 : ok 130 := by decide +kernel
private theorem ok131 : ok 131 := by decide +kernel
private theorem ok132 : ok 132 := by decide +kernel
private theorem ok133 : ok 133 := by decide +kernel
private theorem ok134 : ok 134 := by decide +kernel
private theorem ok135 : ok 135 := by decide +kernel
private theorem ok136 : ok 136 := by decide +kernel
private theorem ok137 : ok 137 := by decide +kernel
private theorem ok138 : ok 138 := by decide +kernel
private theorem ok139 : ok 139 := by decide +kernel
private theorem ok140 : ok 140 := by decide +kernel
private theorem ok141 : ok 141 := by decide +kernel
private theorem ok142 : ok 142 := by decide +kernel
private theorem ok143 : ok 143 := by decide +kernel
private theorem ok144 : ok 144 := by decide +kernel
private theorem ok145 : ok 145 := by decide +kernel
private theorem ok146 : ok 146 := by decide +kernel
private theorem ok147 : ok 147 := by decide +kernel
private theorem ok148 : ok 148 := by decide +kernel
private theorem ok149 : ok 149 := by decide +kernel
private theorem ok150 : ok 150 := by decide +kernel
private theorem ok151 : ok 151 := by decide +kernel
private theorem ok152 : ok 152 := by decide +kernel
private theorem ok153 : ok 153 := by decide +kernel
private theorem ok154 : ok 154 := by decide +kernel
private theorem ok155 : ok 155 := by decide +kernel
private theorem ok156 : ok 156 := by decide +kernel
private theorem ok157 : ok 157 := by decide +kernel
private theorem ok158 : ok 158 := by decide +kernel
private theorem ok159 : ok 159 := by decide +kernel
private theorem ok160 : ok 160 := by decide +kernel
private theorem ok161 : ok 161 := by decide +kernel
private theorem ok162 : ok 162 := by decide +kernel
private theorem ok163 : ok 163 := by decide +kernel
private theorem ok164 : ok 164 := by decide +kernel
private theorem ok165 : ok 165 := by decide +kernel
private theorem ok166 : ok 166 := by decide +kernel
private theorem ok167 : ok 167 := by decide +kernel

private theorem okAll (i : Fin 168) : ok i := by
  fin_cases i
  exact ok0
  exact ok1
  exact ok2
  exact ok3
  exact ok4
  exact ok5
  exact ok6
  exact ok7
  exact ok8
  exact ok9
  exact ok10
  exact ok11
  exact ok12
  exact ok13
  exact ok14
  exact ok15
  exact ok16
  exact ok17
  exact ok18
  exact ok19
  exact ok20
  exact ok21
  exact ok22
  exact ok23
  exact ok24
  exact ok25
  exact ok26
  exact ok27
  exact ok28
  exact ok29
  exact ok30
  exact ok31
  exact ok32
  exact ok33
  exact ok34
  exact ok35
  exact ok36
  exact ok37
  exact ok38
  exact ok39
  exact ok40
  exact ok41
  exact ok42
  exact ok43
  exact ok44
  exact ok45
  exact ok46
  exact ok47
  exact ok48
  exact ok49
  exact ok50
  exact ok51
  exact ok52
  exact ok53
  exact ok54
  exact ok55
  exact ok56
  exact ok57
  exact ok58
  exact ok59
  exact ok60
  exact ok61
  exact ok62
  exact ok63
  exact ok64
  exact ok65
  exact ok66
  exact ok67
  exact ok68
  exact ok69
  exact ok70
  exact ok71
  exact ok72
  exact ok73
  exact ok74
  exact ok75
  exact ok76
  exact ok77
  exact ok78
  exact ok79
  exact ok80
  exact ok81
  exact ok82
  exact ok83
  exact ok84
  exact ok85
  exact ok86
  exact ok87
  exact ok88
  exact ok89
  exact ok90
  exact ok91
  exact ok92
  exact ok93
  exact ok94
  exact ok95
  exact ok96
  exact ok97
  exact ok98
  exact ok99
  exact ok100
  exact ok101
  exact ok102
  exact ok103
  exact ok104
  exact ok105
  exact ok106
  exact ok107
  exact ok108
  exact ok109
  exact ok110
  exact ok111
  exact ok112
  exact ok113
  exact ok114
  exact ok115
  exact ok116
  exact ok117
  exact ok118
  exact ok119
  exact ok120
  exact ok121
  exact ok122
  exact ok123
  exact ok124
  exact ok125
  exact ok126
  exact ok127
  exact ok128
  exact ok129
  exact ok130
  exact ok131
  exact ok132
  exact ok133
  exact ok134
  exact ok135
  exact ok136
  exact ok137
  exact ok138
  exact ok139
  exact ok140
  exact ok141
  exact ok142
  exact ok143
  exact ok144
  exact ok145
  exact ok146
  exact ok147
  exact ok148
  exact ok149
  exact ok150
  exact ok151
  exact ok152
  exact ok153
  exact ok154
  exact ok155
  exact ok156
  exact ok157
  exact ok158
  exact ok159
  exact ok160
  exact ok161
  exact ok162
  exact ok163
  exact ok164
  exact ok165
  exact ok166
  exact ok167

theorem rowX (i : Fin 168) : ∑ p, |X i p| ≤ 4 := by
  simpa only [su_eq_sum, X] using (okAll i).1
theorem rowY (i : Fin 168) : ∑ p, |Y i p| ≤ 4 := by
  simpa only [su_eq_sum, Y] using (okAll i).2.1
theorem xc_eq (i : Fin 168) : XC i = ∑ p, X i p*C p := by
  simpa only [su_eq_sum, X, C] using (okAll i).2.2.1
theorem yc_eq (i : Fin 168) : YC i = ∑ p, Y i p*C p := by
  simpa only [su_eq_sum, Y, C] using (okAll i).2.2.2.1
theorem gap (i j : Fin 168) (h : i ≠ j) : 8*2^26*(|nx i|+|ny i|) < nx i*(XC i-XC j)+ny i*(YC i-YC j) :=
  ((okAll i).2.2.2.2.1 j).resolve_left h
theorem edge_inj (i : Fin 168) : Function.Injective (edge i) := (okAll i).2.2.2.2.2.1
theorem weight (i : Fin 168) (k : Fin 4) :
  (aa i k)^2 + 3*(ba i k)^2 = 4 ∧ (ab i k)^2 + 3*(bb i k)^2 = 12 ∧ aa i k*ab i k+3*(ba i k)*(bb i k)=0 ∧
  ∀ p : Fin 56, 2*(X i p-X (edge i k) p) = aa i k*H (r0 i k) p+ab i k*L (r0 i k) p ∧
    2*(Y i p-Y (edge i k) p) = ba i k*H (r0 i k) p+bb i k*L (r0 i k) p := (okAll i).2.2.2.2.2.2 k
end Shape97
