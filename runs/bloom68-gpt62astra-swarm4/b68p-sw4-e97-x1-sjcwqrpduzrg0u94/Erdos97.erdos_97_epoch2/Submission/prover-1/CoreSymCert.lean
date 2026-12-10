import Submission.CoreOrbit

/-!
# Finite incidence certificate for the signed site graph

Each of the 337 signed rows has four records, selected from `erdos97-core337-cartesian.json`.
A record gives the target row, witnessing bar, whether it is reflected, whether it is read
backwards, and the signed full-sector offset **in the indicated orientation**. The table is
only a witness: `valid_lookup` and `separated` below check it against the original bar data.
No coordinate, distance, or enumeration of `ZMod N` is involved in those kernel computations.
-/

namespace E97Core.EdgeCert

structure Link where
  target : Row
  bar : Row
  reflected : Bool
  reversed : Bool
  offset : ℤ
  deriving Inhabited

/-- Sign of the isometry applied to the cartesian bar (independent of orientation). -/
def Link.sign (w : Link) : ℤ := if w.reflected then -1 else 1

theorem Link.sign_cases (w : Link) : w.sign = 1 ∨ w.sign = -1 := by
  cases h : w.reflected <;> simp [Link.sign, h]

/-- Compatibility of signed endpoint labels and the exact, lifted half-sector equation.
Site 0 is the axis, where either sign denotes the same cartesian point. -/
abbrev Forward (b c e : Row) (a d : ℤ) : Prop :=
  baseVert b = ei e ∧ (signI b = a ∨ ei e = 0) ∧
  baseVert c = ej e ∧ (signI c = a * es e ∨ ej e = 0) ∧
  2*d + sector (ej e) = sector (ei e) + a * (-ek e - (N : ℤ))

abbrev Link.Valid (w : Link) (b : Row) : Prop :=
  if w.reversed then Forward w.target b w.bar w.sign (-w.offset)
  else Forward b w.target w.bar w.sign w.offset

/-- A relative vertex label, retaining the *residue* rather than the lift of the offset. -/
def Link.label (w : Link) : Vertex × ℤ × ℤ :=
  (baseVert w.target, signI w.target, w.offset % (N : ℤ))

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
set_option linter.style.longLine false

set_option Elab.async false

/-- Small independent kernel checks keep resources bounded during recompilation. -/
private structure CheckedRow where
  index : Row
  entries : Array Link
  valid : ∀ t : Fin 4, (entries.getD t.val default).Valid index
  separate : ∀ t u : Fin 4, t ≠ u →
    (entries.getD t.val default).label ≠ (entries.getD u.val default).label

private def row000 : CheckedRow := ⟨0, ⟨[⟨4, 1, true, false, 500000⟩, ⟨105, 0, true, false, 500000⟩, ⟨172, 1, false, false, -500001⟩, ⟨273, 0, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row001 : CheckedRow := ⟨1, ⟨[⟨119, 323, false, false, -500000⟩, ⟨190, 3, false, false, -500001⟩, ⟨260, 322, false, false, -500001⟩, ⟨269, 2, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row002 : CheckedRow := ⟨2, ⟨[⟨4, 7, false, false, -500001⟩, ⟨36, 6, false, false, -500001⟩, ⟨114, 5, false, false, -500001⟩, ⟨266, 4, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row003 : CheckedRow := ⟨3, ⟨[⟨115, 8, false, false, -500001⟩, ⟨117, 326, false, false, -500000⟩, ⟨185, 9, false, false, -500001⟩, ⟨267, 325, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row004 : CheckedRow := ⟨4, ⟨[⟨0, 1, true, true, -500000⟩, ⟨2, 7, false, true, 500001⟩, ⟨6, 16, false, true, 500001⟩, ⟨7, 19, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row005 : CheckedRow := ⟨5, ⟨[⟨38, 12, false, false, -500001⟩, ⟨116, 11, false, false, -500001⟩, ⟨263, 10, false, false, -500001⟩, ⟨265, 327, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row006 : CheckedRow := ⟨6, ⟨[⟨4, 16, false, false, -500001⟩, ⟨40, 15, false, false, -500001⟩, ⟨118, 13, false, false, -500001⟩, ⟨182, 14, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row007 : CheckedRow := ⟨7, ⟨[⟨4, 19, false, false, -500001⟩, ⟨43, 18, false, false, -500001⟩, ⟨120, 17, false, false, -500001⟩, ⟨268, 324, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row008 : CheckedRow := ⟨8, ⟨[⟨10, 23, false, false, -500001⟩, ⟨14, 22, false, false, -500001⟩, ⟨123, 21, false, false, -500001⟩, ⟨254, 20, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row009 : CheckedRow := ⟨9, ⟨[⟨10, 26, false, false, -500001⟩, ⟨16, 25, false, false, -500001⟩, ⟨20, 328, false, false, -500000⟩, ⟨252, 24, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row010 : CheckedRow := ⟨10, ⟨[⟨8, 23, false, true, 500001⟩, ⟨9, 26, false, true, 500001⟩, ⟨11, 29, false, true, 500001⟩, ⟨25, 57, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row011 : CheckedRow := ⟨11, ⟨[⟨10, 29, false, false, -500001⟩, ⟨17, 28, false, false, -500001⟩, ⟨20, 332, false, false, -500001⟩, ⟨126, 27, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row012 : CheckedRow := ⟨12, ⟨[⟨19, 31, false, false, -500001⟩, ⟨21, 333, false, false, -500001⟩, ⟨23, 329, false, false, -500000⟩, ⟨128, 30, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row013 : CheckedRow := ⟨13, ⟨[⟨14, 35, false, false, -500001⟩, ⟨16, 34, false, false, -500001⟩, ⟨130, 33, false, false, -500001⟩, ⟨250, 32, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row014 : CheckedRow := ⟨14, ⟨[⟨8, 22, false, true, 500001⟩, ⟨13, 35, false, true, 500001⟩, ⟨15, 39, false, true, 500001⟩, ⟨174, 14, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row015 : CheckedRow := ⟨15, ⟨[⟨14, 39, false, false, -500001⟩, ⟨17, 38, false, false, -500001⟩, ⟨131, 37, false, false, -500001⟩, ⟨249, 36, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row016 : CheckedRow := ⟨16, ⟨[⟨9, 25, false, true, 500001⟩, ⟨13, 34, false, true, 500001⟩, ⟨18, 42, false, true, 500001⟩, ⟨21, 47, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row017 : CheckedRow := ⟨17, ⟨[⟨11, 28, false, true, 500001⟩, ⟨15, 38, false, true, 500001⟩, ⟨27, 61, false, true, 500001⟩, ⟨171, 9, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row018 : CheckedRow := ⟨18, ⟨[⟨16, 42, false, false, -500001⟩, ⟨19, 43, false, false, -500001⟩, ⟨132, 41, false, false, -500001⟩, ⟨248, 40, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row019 : CheckedRow := ⟨19, ⟨[⟨12, 31, false, true, 500001⟩, ⟨18, 43, false, true, 500001⟩, ⟨24, 54, false, true, 500001⟩, ⟨28, 65, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row020 : CheckedRow := ⟨20, ⟨[⟨9, 328, false, true, 500000⟩, ⟨11, 332, false, true, 500001⟩, ⟨134, 45, false, false, -500001⟩, ⟨246, 44, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row021 : CheckedRow := ⟨21, ⟨[⟨12, 333, false, true, 500001⟩, ⟨16, 47, false, false, -500001⟩, ⟨22, 48, false, false, -500001⟩, ⟨244, 46, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row022 : CheckedRow := ⟨22, ⟨[⟨21, 48, false, true, 500001⟩, ⟨23, 51, false, true, 500001⟩, ⟨24, 55, false, true, 500001⟩, ⟨169, 3, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row023 : CheckedRow := ⟨23, ⟨[⟨12, 329, false, true, 500000⟩, ⟨22, 51, false, false, -500001⟩, ⟨136, 50, false, false, -500001⟩, ⟨243, 49, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row024 : CheckedRow := ⟨24, ⟨[⟨19, 54, false, false, -500001⟩, ⟨22, 55, false, false, -500001⟩, ⟨137, 53, false, false, -500001⟩, ⟨241, 52, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row025 : CheckedRow := ⟨25, ⟨[⟨10, 57, false, false, -500001⟩, ⟨26, 59, false, false, -500001⟩, ⟨32, 58, false, false, -500001⟩, ⟨237, 56, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row026 : CheckedRow := ⟨26, ⟨[⟨25, 59, false, true, 500001⟩, ⟨27, 63, false, true, 500001⟩, ⟨28, 67, false, true, 500001⟩, ⟨29, 71, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row027 : CheckedRow := ⟨27, ⟨[⟨17, 61, false, false, -500001⟩, ⟨26, 63, false, false, -500001⟩, ⟨38, 62, false, false, -500001⟩, ⟨147, 60, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row028 : CheckedRow := ⟨28, ⟨[⟨19, 65, false, false, -500001⟩, ⟨26, 67, false, false, -500001⟩, ⟨40, 66, false, false, -500001⟩, ⟨232, 64, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row029 : CheckedRow := ⟨29, ⟨[⟨26, 71, false, false, -500001⟩, ⟨43, 70, false, false, -500001⟩, ⟨151, 69, false, false, -500001⟩, ⟨229, 68, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row030 : CheckedRow := ⟨30, ⟨[⟨32, 75, false, false, -500001⟩, ⟨36, 74, false, false, -500001⟩, ⟨155, 73, false, false, -500001⟩, ⟨226, 72, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row031 : CheckedRow := ⟨31, ⟨[⟨37, 78, false, false, -500001⟩, ⟨41, 330, false, false, -500000⟩, ⟨156, 77, false, false, -500001⟩, ⟨225, 76, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row032 : CheckedRow := ⟨32, ⟨[⟨25, 58, false, true, 500001⟩, ⟨30, 75, false, true, 500001⟩, ⟨33, 81, false, true, 500001⟩, ⟨34, 83, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row033 : CheckedRow := ⟨33, ⟨[⟨32, 81, false, false, -500001⟩, ⟨38, 80, false, false, -500001⟩, ⟨41, 334, false, false, -500001⟩, ⟨157, 79, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row034 : CheckedRow := ⟨34, ⟨[⟨32, 83, false, false, -500001⟩, ⟨42, 335, false, false, -500001⟩, ⟨44, 331, false, false, -500000⟩, ⟨159, 82, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row035 : CheckedRow := ⟨35, ⟨[⟨36, 87, false, false, -500001⟩, ⟨37, 86, false, false, -500001⟩, ⟨161, 85, false, false, -500001⟩, ⟨223, 84, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row036 : CheckedRow := ⟨36, ⟨[⟨2, 6, false, true, 500001⟩, ⟨30, 74, false, true, 500001⟩, ⟨35, 87, false, true, 500001⟩, ⟨41, 93, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row037 : CheckedRow := ⟨37, ⟨[⟨31, 78, false, true, 500001⟩, ⟨35, 86, false, true, 500001⟩, ⟨39, 90, false, true, 500001⟩, ⟨42, 95, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row038 : CheckedRow := ⟨38, ⟨[⟨5, 12, false, true, 500001⟩, ⟨27, 62, false, true, 500001⟩, ⟨33, 80, false, true, 500001⟩, ⟨44, 99, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row039 : CheckedRow := ⟨39, ⟨[⟨37, 90, false, false, -500001⟩, ⟨40, 91, false, false, -500001⟩, ⟨162, 89, false, false, -500001⟩, ⟨222, 88, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row040 : CheckedRow := ⟨40, ⟨[⟨6, 15, false, true, 500001⟩, ⟨28, 66, false, true, 500001⟩, ⟨39, 91, false, true, 500001⟩, ⟨45, 102, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row041 : CheckedRow := ⟨41, ⟨[⟨31, 330, false, true, 500000⟩, ⟨33, 334, false, true, 500001⟩, ⟨36, 93, false, false, -500001⟩, ⟨164, 92, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row042 : CheckedRow := ⟨42, ⟨[⟨34, 335, false, true, 500001⟩, ⟨37, 95, false, false, -500001⟩, ⟨43, 96, false, false, -500001⟩, ⟨218, 94, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row043 : CheckedRow := ⟨43, ⟨[⟨7, 18, false, true, 500001⟩, ⟨29, 70, false, true, 500001⟩, ⟨42, 96, false, true, 500001⟩, ⟨45, 103, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row044 : CheckedRow := ⟨44, ⟨[⟨34, 331, false, true, 500000⟩, ⟨38, 99, false, false, -500001⟩, ⟨165, 98, false, false, -500001⟩, ⟨217, 97, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row045 : CheckedRow := ⟨45, ⟨[⟨40, 102, false, false, -500001⟩, ⟨43, 103, false, false, -500001⟩, ⟨167, 101, false, false, -500001⟩, ⟨215, 100, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row046 : CheckedRow := ⟨46, ⟨[⟨46, 104, false, true, 500000⟩, ⟨46, 104, false, false, -500000⟩, ⟨47, 106, false, false, -500001⟩, ⟨49, 105, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row047 : CheckedRow := ⟨47, ⟨[⟨46, 106, false, true, 500001⟩, ⟨60, 122, false, true, 500001⟩, ⟨88, 169, false, true, 500001⟩, ⟨213, 100, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row048 : CheckedRow := ⟨48, ⟨[⟨48, 107, false, true, 500000⟩, ⟨48, 107, false, false, -500000⟩, ⟨50, 109, false, false, -500001⟩, ⟨54, 108, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row049 : CheckedRow := ⟨49, ⟨[⟨46, 105, false, true, 500001⟩, ⟨51, 111, false, true, 500001⟩, ⟨89, 173, false, true, 500001⟩, ⟨212, 97, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row050 : CheckedRow := ⟨50, ⟨[⟨48, 109, false, true, 500001⟩, ⟨62, 126, false, true, 500001⟩, ⟨91, 177, false, true, 500001⟩, ⟨210, 94, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row051 : CheckedRow := ⟨51, ⟨[⟨49, 111, false, false, -500001⟩, ⟨51, 110, false, true, 500000⟩, ⟨51, 110, false, false, -500000⟩, ⟨52, 112, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row052 : CheckedRow := ⟨52, ⟨[⟨51, 112, false, true, 500001⟩, ⟨53, 115, false, true, 500001⟩, ⟨63, 130, false, true, 500001⟩, ⟨92, 181, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row053 : CheckedRow := ⟨53, ⟨[⟨52, 115, false, false, -500001⟩, ⟨53, 113, false, true, 500000⟩, ⟨53, 113, false, false, -500000⟩, ⟨55, 114, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row054 : CheckedRow := ⟨54, ⟨[⟨48, 108, false, true, 500001⟩, ⟨56, 117, false, true, 500001⟩, ⟨94, 184, false, true, 500001⟩, ⟨207, 88, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row055 : CheckedRow := ⟨55, ⟨[⟨53, 114, false, true, 500001⟩, ⟨68, 137, false, true, 500001⟩, ⟨99, 191, false, true, 500001⟩, ⟨203, 84, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row056 : CheckedRow := ⟨56, ⟨[⟨54, 117, false, false, -500001⟩, ⟨56, 116, false, true, 500000⟩, ⟨56, 116, false, false, -500000⟩, ⟨57, 118, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row057 : CheckedRow := ⟨57, ⟨[⟨56, 118, false, true, 500001⟩, ⟨59, 120, false, true, 500001⟩, ⟨70, 140, false, true, 500001⟩, ⟨199, 76, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row058 : CheckedRow := ⟨58, ⟨[⟨59, 121, false, true, 500001⟩, ⟨71, 144, false, true, 500001⟩, ⟨102, 197, false, true, 500001⟩, ⟨198, 72, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row059 : CheckedRow := ⟨59, ⟨[⟨57, 120, false, false, -500001⟩, ⟨58, 121, false, false, -500001⟩, ⟨59, 119, false, true, 500000⟩, ⟨59, 119, false, false, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row060 : CheckedRow := ⟨60, ⟨[⟨47, 122, false, false, -500001⟩, ⟨61, 125, false, false, -500001⟩, ⟨64, 124, false, false, -500001⟩, ⟨73, 123, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row061 : CheckedRow := ⟨61, ⟨[⟨60, 125, false, true, 500001⟩, ⟨62, 129, false, true, 500001⟩, ⟨63, 133, false, true, 500001⟩, ⟨197, 68, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row062 : CheckedRow := ⟨62, ⟨[⟨50, 126, false, false, -500001⟩, ⟨61, 129, false, false, -500001⟩, ⟨66, 128, false, false, -500001⟩, ⟨76, 127, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row063 : CheckedRow := ⟨63, ⟨[⟨52, 130, false, false, -500001⟩, ⟨61, 133, false, false, -500001⟩, ⟨67, 132, false, false, -500001⟩, ⟨78, 131, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row064 : CheckedRow := ⟨64, ⟨[⟨60, 124, false, true, 500001⟩, ⟨65, 136, false, true, 500001⟩, ⟨103, 201, false, true, 500001⟩, ⟨196, 64, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row065 : CheckedRow := ⟨65, ⟨[⟨64, 136, false, false, -500001⟩, ⟨66, 135, false, false, -500001⟩, ⟨80, 134, false, false, -500001⟩, ⟨236, 336, false, false, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row066 : CheckedRow := ⟨66, ⟨[⟨62, 128, false, true, 500001⟩, ⟨65, 135, false, true, 500001⟩, ⟨70, 142, false, true, 500001⟩, ⟨106, 209, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row067 : CheckedRow := ⟨67, ⟨[⟨63, 132, false, true, 500001⟩, ⟨68, 139, false, true, 500001⟩, ⟨71, 146, false, true, 500001⟩, ⟨107, 213, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row068 : CheckedRow := ⟨68, ⟨[⟨55, 137, false, false, -500001⟩, ⟨67, 139, false, false, -500001⟩, ⟨82, 138, false, false, -500001⟩, ⟨233, 336, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row069 : CheckedRow := ⟨69, ⟨[⟨70, 143, false, true, 500001⟩, ⟨71, 147, false, true, 500001⟩, ⟨108, 217, false, true, 500001⟩, ⟨193, 56, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row070 : CheckedRow := ⟨70, ⟨[⟨57, 140, false, false, -500001⟩, ⟨66, 142, false, false, -500001⟩, ⟨69, 143, false, false, -500001⟩, ⟨84, 141, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row071 : CheckedRow := ⟨71, ⟨[⟨58, 144, false, false, -500001⟩, ⟨67, 146, false, false, -500001⟩, ⟨69, 147, false, false, -500001⟩, ⟨86, 145, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row072 : CheckedRow := ⟨72, ⟨[⟨72, 148, false, true, 500000⟩, ⟨72, 148, false, false, -500000⟩, ⟨73, 150, false, false, -500001⟩, ⟨75, 149, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row073 : CheckedRow := ⟨73, ⟨[⟨60, 123, false, true, 500001⟩, ⟨72, 150, false, true, 500001⟩, ⟨109, 221, false, true, 500001⟩, ⟨192, 52, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row074 : CheckedRow := ⟨74, ⟨[⟨74, 151, false, true, 500000⟩, ⟨74, 151, false, false, -500000⟩, ⟨76, 153, false, false, -500001⟩, ⟨80, 152, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row075 : CheckedRow := ⟨75, ⟨[⟨72, 149, false, true, 500001⟩, ⟨77, 156, false, true, 500001⟩, ⟨110, 225, false, true, 500001⟩, ⟨191, 49, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row076 : CheckedRow := ⟨76, ⟨[⟨62, 127, false, true, 500001⟩, ⟨74, 153, false, true, 500001⟩, ⟨112, 229, false, true, 500001⟩, ⟨189, 46, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row077 : CheckedRow := ⟨77, ⟨[⟨75, 156, false, false, -500001⟩, ⟨77, 154, false, true, 500000⟩, ⟨77, 154, false, false, -500000⟩, ⟨81, 155, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row078 : CheckedRow := ⟨78, ⟨[⟨63, 131, false, true, 500001⟩, ⟨79, 159, false, true, 500001⟩, ⟨113, 233, false, true, 500001⟩, ⟨188, 44, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row079 : CheckedRow := ⟨79, ⟨[⟨78, 159, false, false, -500001⟩, ⟨79, 157, false, true, 500000⟩, ⟨79, 157, false, false, -500000⟩, ⟨82, 158, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row080 : CheckedRow := ⟨80, ⟨[⟨65, 134, false, true, 500001⟩, ⟨74, 152, false, true, 500001⟩, ⟨83, 161, false, true, 500001⟩, ⟨186, 40, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row081 : CheckedRow := ⟨81, ⟨[⟨77, 155, false, true, 500001⟩, ⟨85, 164, false, true, 500001⟩, ⟨117, 237, false, true, 500001⟩, ⟨183, 36, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row082 : CheckedRow := ⟨82, ⟨[⟨68, 138, false, true, 500001⟩, ⟨79, 158, false, true, 500001⟩, ⟨87, 167, false, true, 500001⟩, ⟨181, 32, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row083 : CheckedRow := ⟨83, ⟨[⟨80, 161, false, false, -500001⟩, ⟨83, 160, false, true, 500000⟩, ⟨83, 160, false, false, -500000⟩, ⟨84, 162, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row084 : CheckedRow := ⟨84, ⟨[⟨70, 141, false, true, 500001⟩, ⟨83, 162, false, true, 500001⟩, ⟨121, 243, false, true, 500001⟩, ⟨177, 24, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row085 : CheckedRow := ⟨85, ⟨[⟨81, 164, false, false, -500001⟩, ⟨85, 163, false, true, 500000⟩, ⟨85, 163, false, false, -500000⟩, ⟨86, 165, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row086 : CheckedRow := ⟨86, ⟨[⟨71, 145, false, true, 500001⟩, ⟨85, 165, false, true, 500001⟩, ⟨87, 168, false, true, 500001⟩, ⟨176, 20, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row087 : CheckedRow := ⟨87, ⟨[⟨82, 167, false, false, -500001⟩, ⟨86, 168, false, false, -500001⟩, ⟨87, 166, false, true, 500000⟩, ⟨87, 166, false, false, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row088 : CheckedRow := ⟨88, ⟨[⟨47, 169, false, false, -500001⟩, ⟨90, 172, false, false, -500001⟩, ⟨93, 171, false, false, -500001⟩, ⟨123, 170, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row089 : CheckedRow := ⟨89, ⟨[⟨49, 173, false, false, -500001⟩, ⟨90, 176, false, false, -500001⟩, ⟨95, 175, false, false, -500001⟩, ⟨125, 174, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row090 : CheckedRow := ⟨90, ⟨[⟨88, 172, false, true, 500001⟩, ⟨89, 176, false, true, 500001⟩, ⟨91, 180, false, true, 500001⟩, ⟨92, 183, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row091 : CheckedRow := ⟨91, ⟨[⟨50, 177, false, false, -500001⟩, ⟨90, 180, false, false, -500001⟩, ⟨96, 179, false, false, -500001⟩, ⟨126, 178, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row092 : CheckedRow := ⟨92, ⟨[⟨52, 181, false, false, -500001⟩, ⟨90, 183, false, false, -500001⟩, ⟨128, 182, false, false, -500001⟩, ⟨169, 322, true, true, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row093 : CheckedRow := ⟨93, ⟨[⟨88, 171, false, true, 500001⟩, ⟨94, 187, false, true, 500001⟩, ⟨100, 195, false, true, 500001⟩, ⟨103, 203, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row094 : CheckedRow := ⟨94, ⟨[⟨54, 184, false, false, -500001⟩, ⟨93, 187, false, false, -500001⟩, ⟨96, 186, false, false, -500001⟩, ⟨131, 185, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row095 : CheckedRow := ⟨95, ⟨[⟨89, 175, false, true, 500001⟩, ⟨97, 189, false, true, 500001⟩, ⟨104, 206, false, true, 500001⟩, ⟨173, 10, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row096 : CheckedRow := ⟨96, ⟨[⟨91, 179, false, true, 500001⟩, ⟨94, 186, false, true, 500001⟩, ⟨99, 192, false, true, 500001⟩, ⟨106, 211, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row097 : CheckedRow := ⟨97, ⟨[⟨95, 189, false, false, -500001⟩, ⟨98, 190, false, false, -500001⟩, ⟨132, 188, false, false, -500001⟩, ⟨173, 327, true, true, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row098 : CheckedRow := ⟨98, ⟨[⟨97, 190, false, true, 500001⟩, ⟨99, 193, false, true, 500001⟩, ⟨102, 199, false, true, 500001⟩, ⟨170, 4, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row099 : CheckedRow := ⟨99, ⟨[⟨55, 191, false, false, -500001⟩, ⟨96, 192, false, false, -500001⟩, ⟨98, 193, false, false, -500001⟩, ⟨171, 325, true, true, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row100 : CheckedRow := ⟨100, ⟨[⟨93, 195, false, false, -500001⟩, ⟨101, 196, false, false, -500001⟩, ⟨134, 194, false, false, -500001⟩, ⟨175, 324, true, true, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row101 : CheckedRow := ⟨101, ⟨[⟨100, 196, false, true, 500001⟩, ⟨102, 200, false, true, 500001⟩, ⟨108, 218, false, true, 500001⟩, ⟨169, 2, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row102 : CheckedRow := ⟨102, ⟨[⟨58, 197, false, false, -500001⟩, ⟨98, 199, false, false, -500001⟩, ⟨101, 200, false, false, -500001⟩, ⟨137, 198, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row103 : CheckedRow := ⟨103, ⟨[⟨64, 201, false, false, -500001⟩, ⟨93, 203, false, false, -500001⟩, ⟨114, 204, false, false, -500001⟩, ⟨145, 202, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row104 : CheckedRow := ⟨104, ⟨[⟨95, 206, false, false, -500001⟩, ⟨105, 208, false, false, -500001⟩, ⟨115, 207, false, false, -500001⟩, ⟨146, 205, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row105 : CheckedRow := ⟨105, ⟨[⟨0, 0, true, true, -500000⟩, ⟨104, 208, false, true, 500001⟩, ⟨107, 216, false, true, 500001⟩, ⟨108, 220, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row106 : CheckedRow := ⟨106, ⟨[⟨66, 209, false, false, -500001⟩, ⟨96, 211, false, false, -500001⟩, ⟨116, 212, false, false, -500001⟩, ⟨147, 210, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row107 : CheckedRow := ⟨107, ⟨[⟨67, 213, false, false, -500001⟩, ⟨105, 216, false, false, -500001⟩, ⟨118, 215, false, false, -500001⟩, ⟨149, 214, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row108 : CheckedRow := ⟨108, ⟨[⟨69, 217, false, false, -500001⟩, ⟨101, 218, false, false, -500001⟩, ⟨105, 220, false, false, -500001⟩, ⟨120, 219, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row109 : CheckedRow := ⟨109, ⟨[⟨73, 221, false, false, -500001⟩, ⟨111, 224, false, false, -500001⟩, ⟨114, 223, false, false, -500001⟩, ⟨155, 222, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row110 : CheckedRow := ⟨110, ⟨[⟨75, 225, false, false, -500001⟩, ⟨111, 228, false, false, -500001⟩, ⟨115, 227, false, false, -500001⟩, ⟨156, 226, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row111 : CheckedRow := ⟨111, ⟨[⟨109, 224, false, true, 500001⟩, ⟨110, 228, false, true, 500001⟩, ⟨112, 232, false, true, 500001⟩, ⟨113, 236, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row112 : CheckedRow := ⟨112, ⟨[⟨76, 229, false, false, -500001⟩, ⟨111, 232, false, false, -500001⟩, ⟨116, 231, false, false, -500001⟩, ⟨157, 230, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row113 : CheckedRow := ⟨113, ⟨[⟨78, 233, false, false, -500001⟩, ⟨111, 236, false, false, -500001⟩, ⟨118, 235, false, false, -500001⟩, ⟨159, 234, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row114 : CheckedRow := ⟨114, ⟨[⟨2, 5, false, true, 500001⟩, ⟨103, 204, false, true, 500001⟩, ⟨109, 223, false, true, 500001⟩, ⟨119, 241, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row115 : CheckedRow := ⟨115, ⟨[⟨3, 8, false, true, 500001⟩, ⟨104, 207, false, true, 500001⟩, ⟨110, 227, false, true, 500001⟩, ⟨117, 238, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row116 : CheckedRow := ⟨116, ⟨[⟨5, 11, false, true, 500001⟩, ⟨106, 212, false, true, 500001⟩, ⟨112, 231, false, true, 500001⟩, ⟨121, 245, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row117 : CheckedRow := ⟨117, ⟨[⟨3, 326, false, true, 500000⟩, ⟨81, 237, false, false, -500001⟩, ⟨115, 238, false, false, -500001⟩, ⟨118, 239, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row118 : CheckedRow := ⟨118, ⟨[⟨6, 13, false, true, 500001⟩, ⟨107, 215, false, true, 500001⟩, ⟨113, 235, false, true, 500001⟩, ⟨117, 239, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row119 : CheckedRow := ⟨119, ⟨[⟨1, 323, false, true, 500000⟩, ⟨114, 241, false, false, -500001⟩, ⟨120, 242, false, false, -500001⟩, ⟨164, 240, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row120 : CheckedRow := ⟨120, ⟨[⟨7, 17, false, true, 500001⟩, ⟨108, 219, false, true, 500001⟩, ⟨119, 242, false, true, 500001⟩, ⟨121, 246, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row121 : CheckedRow := ⟨121, ⟨[⟨84, 243, false, false, -500001⟩, ⟨116, 245, false, false, -500001⟩, ⟨120, 246, false, false, -500001⟩, ⟨165, 244, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row122 : CheckedRow := ⟨122, ⟨[⟨122, 247, false, true, 500000⟩, ⟨122, 247, false, false, -500000⟩, ⟨125, 249, false, false, -500001⟩, ⟨130, 248, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row123 : CheckedRow := ⟨123, ⟨[⟨8, 21, false, true, 500001⟩, ⟨88, 170, false, true, 500001⟩, ⟨124, 252, false, true, 500001⟩, ⟨139, 268, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row124 : CheckedRow := ⟨124, ⟨[⟨123, 252, false, false, -500001⟩, ⟨124, 250, false, true, 500000⟩, ⟨124, 250, false, false, -500000⟩, ⟨131, 251, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row125 : CheckedRow := ⟨125, ⟨[⟨89, 174, false, true, 500001⟩, ⟨122, 249, false, true, 500001⟩, ⟨127, 255, false, true, 500001⟩, ⟨140, 272, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row126 : CheckedRow := ⟨126, ⟨[⟨11, 27, false, true, 500001⟩, ⟨91, 178, false, true, 500001⟩, ⟨129, 257, false, true, 500001⟩, ⟨142, 276, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row127 : CheckedRow := ⟨127, ⟨[⟨125, 255, false, false, -500001⟩, ⟨127, 253, false, true, 500000⟩, ⟨127, 253, false, false, -500000⟩, ⟨132, 254, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row128 : CheckedRow := ⟨128, ⟨[⟨12, 30, false, true, 500001⟩, ⟨92, 182, false, true, 500001⟩, ⟨129, 258, false, true, 500001⟩, ⟨143, 280, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row129 : CheckedRow := ⟨129, ⟨[⟨126, 257, false, false, -500001⟩, ⟨128, 258, false, false, -500001⟩, ⟨129, 256, false, true, 500000⟩, ⟨129, 256, false, false, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row130 : CheckedRow := ⟨130, ⟨[⟨13, 33, false, true, 500001⟩, ⟨122, 248, false, true, 500001⟩, ⟨133, 260, false, true, 500001⟩, ⟨144, 284, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row131 : CheckedRow := ⟨131, ⟨[⟨15, 37, false, true, 500001⟩, ⟨94, 185, false, true, 500001⟩, ⟨124, 251, false, true, 500001⟩, ⟨135, 263, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row132 : CheckedRow := ⟨132, ⟨[⟨18, 41, false, true, 500001⟩, ⟨97, 188, false, true, 500001⟩, ⟨127, 254, false, true, 500001⟩, ⟨148, 288, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row133 : CheckedRow := ⟨133, ⟨[⟨130, 260, false, false, -500001⟩, ⟨133, 259, false, true, 500000⟩, ⟨133, 259, false, false, -500000⟩, ⟨134, 261, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row134 : CheckedRow := ⟨134, ⟨[⟨20, 45, false, true, 500001⟩, ⟨100, 194, false, true, 500001⟩, ⟨133, 261, false, true, 500001⟩, ⟨150, 292, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row135 : CheckedRow := ⟨135, ⟨[⟨131, 263, false, false, -500001⟩, ⟨135, 262, false, true, 500000⟩, ⟨135, 262, false, false, -500000⟩, ⟨136, 264, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row136 : CheckedRow := ⟨136, ⟨[⟨23, 50, false, true, 500001⟩, ⟨135, 264, false, true, 500001⟩, ⟨138, 266, false, true, 500001⟩, ⟨152, 296, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row137 : CheckedRow := ⟨137, ⟨[⟨24, 53, false, true, 500001⟩, ⟨102, 198, false, true, 500001⟩, ⟨138, 267, false, true, 500001⟩, ⟨153, 300, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row138 : CheckedRow := ⟨138, ⟨[⟨136, 266, false, false, -500001⟩, ⟨137, 267, false, false, -500001⟩, ⟨138, 265, false, true, 500000⟩, ⟨138, 265, false, false, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row139 : CheckedRow := ⟨139, ⟨[⟨123, 268, false, false, -500001⟩, ⟨141, 271, false, false, -500001⟩, ⟨145, 270, false, false, -500001⟩, ⟨155, 269, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row140 : CheckedRow := ⟨140, ⟨[⟨125, 272, false, false, -500001⟩, ⟨141, 275, false, false, -500001⟩, ⟨146, 274, false, false, -500001⟩, ⟨156, 273, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row141 : CheckedRow := ⟨141, ⟨[⟨139, 271, false, true, 500001⟩, ⟨140, 275, false, true, 500001⟩, ⟨142, 279, false, true, 500001⟩, ⟨143, 283, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row142 : CheckedRow := ⟨142, ⟨[⟨126, 276, false, false, -500001⟩, ⟨141, 279, false, false, -500001⟩, ⟨147, 278, false, false, -500001⟩, ⟨157, 277, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row143 : CheckedRow := ⟨143, ⟨[⟨128, 280, false, false, -500001⟩, ⟨141, 283, false, false, -500001⟩, ⟨149, 282, false, false, -500001⟩, ⟨159, 281, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row144 : CheckedRow := ⟨144, ⟨[⟨130, 284, false, false, -500001⟩, ⟨145, 287, false, false, -500001⟩, ⟨146, 286, false, false, -500001⟩, ⟨161, 285, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row145 : CheckedRow := ⟨145, ⟨[⟨103, 202, false, true, 500001⟩, ⟨139, 270, false, true, 500001⟩, ⟨144, 287, false, true, 500001⟩, ⟨150, 294, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row146 : CheckedRow := ⟨146, ⟨[⟨104, 205, false, true, 500001⟩, ⟨140, 274, false, true, 500001⟩, ⟨144, 286, false, true, 500001⟩, ⟨148, 290, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row147 : CheckedRow := ⟨147, ⟨[⟨27, 60, false, true, 500001⟩, ⟨106, 210, false, true, 500001⟩, ⟨142, 278, false, true, 500001⟩, ⟨152, 298, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row148 : CheckedRow := ⟨148, ⟨[⟨132, 288, false, false, -500001⟩, ⟨146, 290, false, false, -500001⟩, ⟨149, 291, false, false, -500001⟩, ⟨162, 289, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row149 : CheckedRow := ⟨149, ⟨[⟨107, 214, false, true, 500001⟩, ⟨143, 282, false, true, 500001⟩, ⟨148, 291, false, true, 500001⟩, ⟨153, 302, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row150 : CheckedRow := ⟨150, ⟨[⟨134, 292, false, false, -500001⟩, ⟨145, 294, false, false, -500001⟩, ⟨151, 295, false, false, -500001⟩, ⟨164, 293, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row151 : CheckedRow := ⟨151, ⟨[⟨29, 69, false, true, 500001⟩, ⟨150, 295, false, true, 500001⟩, ⟨152, 299, false, true, 500001⟩, ⟨153, 303, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row152 : CheckedRow := ⟨152, ⟨[⟨136, 296, false, false, -500001⟩, ⟨147, 298, false, false, -500001⟩, ⟨151, 299, false, false, -500001⟩, ⟨165, 297, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row153 : CheckedRow := ⟨153, ⟨[⟨137, 300, false, false, -500001⟩, ⟨149, 302, false, false, -500001⟩, ⟨151, 303, false, false, -500001⟩, ⟨167, 301, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row154 : CheckedRow := ⟨154, ⟨[⟨154, 304, false, true, 500000⟩, ⟨154, 304, false, false, -500000⟩, ⟨155, 306, false, false, -500001⟩, ⟨161, 305, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row155 : CheckedRow := ⟨155, ⟨[⟨30, 73, false, true, 500001⟩, ⟨109, 222, false, true, 500001⟩, ⟨139, 269, false, true, 500001⟩, ⟨154, 306, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row156 : CheckedRow := ⟨156, ⟨[⟨31, 77, false, true, 500001⟩, ⟨110, 226, false, true, 500001⟩, ⟨140, 273, false, true, 500001⟩, ⟨158, 309, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row157 : CheckedRow := ⟨157, ⟨[⟨33, 79, false, true, 500001⟩, ⟨112, 230, false, true, 500001⟩, ⟨142, 277, false, true, 500001⟩, ⟨160, 311, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row158 : CheckedRow := ⟨158, ⟨[⟨156, 309, false, false, -500001⟩, ⟨158, 307, false, true, 500000⟩, ⟨158, 307, false, false, -500000⟩, ⟨162, 308, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row159 : CheckedRow := ⟨159, ⟨[⟨34, 82, false, true, 500001⟩, ⟨113, 234, false, true, 500001⟩, ⟨143, 281, false, true, 500001⟩, ⟨160, 312, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row160 : CheckedRow := ⟨160, ⟨[⟨157, 311, false, false, -500001⟩, ⟨159, 312, false, false, -500001⟩, ⟨160, 310, false, true, 500000⟩, ⟨160, 310, false, false, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row161 : CheckedRow := ⟨161, ⟨[⟨35, 85, false, true, 500001⟩, ⟨144, 285, false, true, 500001⟩, ⟨154, 305, false, true, 500001⟩, ⟨163, 314, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row162 : CheckedRow := ⟨162, ⟨[⟨39, 89, false, true, 500001⟩, ⟨148, 289, false, true, 500001⟩, ⟨158, 308, false, true, 500001⟩, ⟨166, 317, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row163 : CheckedRow := ⟨163, ⟨[⟨161, 314, false, false, -500001⟩, ⟨163, 313, false, true, 500000⟩, ⟨163, 313, false, false, -500000⟩, ⟨164, 315, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row164 : CheckedRow := ⟨164, ⟨[⟨41, 92, false, true, 500001⟩, ⟨119, 240, false, true, 500001⟩, ⟨150, 293, false, true, 500001⟩, ⟨163, 315, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row165 : CheckedRow := ⟨165, ⟨[⟨44, 98, false, true, 500001⟩, ⟨121, 244, false, true, 500001⟩, ⟨152, 297, false, true, 500001⟩, ⟨168, 320, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row166 : CheckedRow := ⟨166, ⟨[⟨162, 317, false, false, -500001⟩, ⟨166, 316, false, true, 500000⟩, ⟨166, 316, false, false, -500000⟩, ⟨167, 318, false, false, -500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row167 : CheckedRow := ⟨167, ⟨[⟨45, 101, false, true, 500001⟩, ⟨153, 301, false, true, 500001⟩, ⟨166, 318, false, true, 500001⟩, ⟨168, 321, false, true, 500001⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row168 : CheckedRow := ⟨168, ⟨[⟨165, 320, false, false, -500001⟩, ⟨167, 321, false, false, -500001⟩, ⟨168, 319, false, true, 500000⟩, ⟨168, 319, false, false, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row169 : CheckedRow := ⟨169, ⟨[⟨22, 3, true, false, 500000⟩, ⟨92, 322, true, false, 500001⟩, ⟨101, 2, true, false, 500000⟩, ⟨287, 323, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row170 : CheckedRow := ⟨170, ⟨[⟨98, 4, true, false, 500000⟩, ⟨172, 7, true, false, 500000⟩, ⟨204, 6, true, false, 500000⟩, ⟨282, 5, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row171 : CheckedRow := ⟨171, ⟨[⟨17, 9, true, false, 500000⟩, ⟨99, 325, true, false, 500001⟩, ⟨283, 8, true, false, 500000⟩, ⟨285, 326, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row172 : CheckedRow := ⟨172, ⟨[⟨0, 1, false, true, 500001⟩, ⟨170, 7, true, true, -500000⟩, ⟨174, 16, true, true, -500000⟩, ⟨175, 19, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row173 : CheckedRow := ⟨173, ⟨[⟨95, 10, true, false, 500000⟩, ⟨97, 327, true, false, 500001⟩, ⟨206, 12, true, false, 500000⟩, ⟨284, 11, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row174 : CheckedRow := ⟨174, ⟨[⟨14, 14, true, false, 500000⟩, ⟨172, 16, true, false, 500000⟩, ⟨208, 15, true, false, 500000⟩, ⟨286, 13, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row175 : CheckedRow := ⟨175, ⟨[⟨100, 324, true, false, 500001⟩, ⟨172, 19, true, false, 500000⟩, ⟨211, 18, true, false, 500000⟩, ⟨288, 17, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row176 : CheckedRow := ⟨176, ⟨[⟨86, 20, true, false, 500000⟩, ⟨178, 23, true, false, 500000⟩, ⟨182, 22, true, false, 500000⟩, ⟨291, 21, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row177 : CheckedRow := ⟨177, ⟨[⟨84, 24, true, false, 500000⟩, ⟨178, 26, true, false, 500000⟩, ⟨184, 25, true, false, 500000⟩, ⟨188, 328, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row178 : CheckedRow := ⟨178, ⟨[⟨176, 23, true, true, -500000⟩, ⟨177, 26, true, true, -500000⟩, ⟨179, 29, true, true, -500000⟩, ⟨193, 57, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row179 : CheckedRow := ⟨179, ⟨[⟨178, 29, true, false, 500000⟩, ⟨185, 28, true, false, 500000⟩, ⟨188, 332, true, false, 500001⟩, ⟨294, 27, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row180 : CheckedRow := ⟨180, ⟨[⟨187, 31, true, false, 500000⟩, ⟨189, 333, true, false, 500001⟩, ⟨191, 329, true, false, 500000⟩, ⟨296, 30, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row181 : CheckedRow := ⟨181, ⟨[⟨82, 32, true, false, 500000⟩, ⟨182, 35, true, false, 500000⟩, ⟨184, 34, true, false, 500000⟩, ⟨298, 33, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row182 : CheckedRow := ⟨182, ⟨[⟨6, 14, false, true, 500001⟩, ⟨176, 22, true, true, -500000⟩, ⟨181, 35, true, true, -500000⟩, ⟨183, 39, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row183 : CheckedRow := ⟨183, ⟨[⟨81, 36, true, false, 500000⟩, ⟨182, 39, true, false, 500000⟩, ⟨185, 38, true, false, 500000⟩, ⟨299, 37, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row184 : CheckedRow := ⟨184, ⟨[⟨177, 25, true, true, -500000⟩, ⟨181, 34, true, true, -500000⟩, ⟨186, 42, true, true, -500000⟩, ⟨189, 47, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row185 : CheckedRow := ⟨185, ⟨[⟨3, 9, false, true, 500001⟩, ⟨179, 28, true, true, -500000⟩, ⟨183, 38, true, true, -500000⟩, ⟨195, 61, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row186 : CheckedRow := ⟨186, ⟨[⟨80, 40, true, false, 500000⟩, ⟨184, 42, true, false, 500000⟩, ⟨187, 43, true, false, 500000⟩, ⟨300, 41, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row187 : CheckedRow := ⟨187, ⟨[⟨180, 31, true, true, -500000⟩, ⟨186, 43, true, true, -500000⟩, ⟨192, 54, true, true, -500000⟩, ⟨196, 65, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row188 : CheckedRow := ⟨188, ⟨[⟨78, 44, true, false, 500000⟩, ⟨177, 328, true, true, -500000⟩, ⟨179, 332, true, true, -500001⟩, ⟨302, 45, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row189 : CheckedRow := ⟨189, ⟨[⟨76, 46, true, false, 500000⟩, ⟨180, 333, true, true, -500001⟩, ⟨184, 47, true, false, 500000⟩, ⟨190, 48, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row190 : CheckedRow := ⟨190, ⟨[⟨1, 3, false, true, 500001⟩, ⟨189, 48, true, true, -500000⟩, ⟨191, 51, true, true, -500000⟩, ⟨192, 55, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row191 : CheckedRow := ⟨191, ⟨[⟨75, 49, true, false, 500000⟩, ⟨180, 329, true, true, -500000⟩, ⟨190, 51, true, false, 500000⟩, ⟨304, 50, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row192 : CheckedRow := ⟨192, ⟨[⟨73, 52, true, false, 500000⟩, ⟨187, 54, true, false, 500000⟩, ⟨190, 55, true, false, 500000⟩, ⟨305, 53, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row193 : CheckedRow := ⟨193, ⟨[⟨69, 56, true, false, 500000⟩, ⟨178, 57, true, false, 500000⟩, ⟨194, 59, true, false, 500000⟩, ⟨200, 58, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row194 : CheckedRow := ⟨194, ⟨[⟨193, 59, true, true, -500000⟩, ⟨195, 63, true, true, -500000⟩, ⟨196, 67, true, true, -500000⟩, ⟨197, 71, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row195 : CheckedRow := ⟨195, ⟨[⟨185, 61, true, false, 500000⟩, ⟨194, 63, true, false, 500000⟩, ⟨206, 62, true, false, 500000⟩, ⟨315, 60, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row196 : CheckedRow := ⟨196, ⟨[⟨64, 64, true, false, 500000⟩, ⟨187, 65, true, false, 500000⟩, ⟨194, 67, true, false, 500000⟩, ⟨208, 66, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row197 : CheckedRow := ⟨197, ⟨[⟨61, 68, true, false, 500000⟩, ⟨194, 71, true, false, 500000⟩, ⟨211, 70, true, false, 500000⟩, ⟨319, 69, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row198 : CheckedRow := ⟨198, ⟨[⟨58, 72, true, false, 500000⟩, ⟨200, 75, true, false, 500000⟩, ⟨204, 74, true, false, 500000⟩, ⟨323, 73, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row199 : CheckedRow := ⟨199, ⟨[⟨57, 76, true, false, 500000⟩, ⟨205, 78, true, false, 500000⟩, ⟨209, 330, true, false, 500000⟩, ⟨324, 77, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row200 : CheckedRow := ⟨200, ⟨[⟨193, 58, true, true, -500000⟩, ⟨198, 75, true, true, -500000⟩, ⟨201, 81, true, true, -500000⟩, ⟨202, 83, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row201 : CheckedRow := ⟨201, ⟨[⟨200, 81, true, false, 500000⟩, ⟨206, 80, true, false, 500000⟩, ⟨209, 334, true, false, 500001⟩, ⟨325, 79, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row202 : CheckedRow := ⟨202, ⟨[⟨200, 83, true, false, 500000⟩, ⟨210, 335, true, false, 500001⟩, ⟨212, 331, true, false, 500000⟩, ⟨327, 82, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row203 : CheckedRow := ⟨203, ⟨[⟨55, 84, true, false, 500000⟩, ⟨204, 87, true, false, 500000⟩, ⟨205, 86, true, false, 500000⟩, ⟨329, 85, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row204 : CheckedRow := ⟨204, ⟨[⟨170, 6, true, true, -500000⟩, ⟨198, 74, true, true, -500000⟩, ⟨203, 87, true, true, -500000⟩, ⟨209, 93, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row205 : CheckedRow := ⟨205, ⟨[⟨199, 78, true, true, -500000⟩, ⟨203, 86, true, true, -500000⟩, ⟨207, 90, true, true, -500000⟩, ⟨210, 95, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row206 : CheckedRow := ⟨206, ⟨[⟨173, 12, true, true, -500000⟩, ⟨195, 62, true, true, -500000⟩, ⟨201, 80, true, true, -500000⟩, ⟨212, 99, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row207 : CheckedRow := ⟨207, ⟨[⟨54, 88, true, false, 500000⟩, ⟨205, 90, true, false, 500000⟩, ⟨208, 91, true, false, 500000⟩, ⟨330, 89, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row208 : CheckedRow := ⟨208, ⟨[⟨174, 15, true, true, -500000⟩, ⟨196, 66, true, true, -500000⟩, ⟨207, 91, true, true, -500000⟩, ⟨213, 102, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row209 : CheckedRow := ⟨209, ⟨[⟨199, 330, true, true, -500000⟩, ⟨201, 334, true, true, -500001⟩, ⟨204, 93, true, false, 500000⟩, ⟨332, 92, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row210 : CheckedRow := ⟨210, ⟨[⟨50, 94, true, false, 500000⟩, ⟨202, 335, true, true, -500001⟩, ⟨205, 95, true, false, 500000⟩, ⟨211, 96, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row211 : CheckedRow := ⟨211, ⟨[⟨175, 18, true, true, -500000⟩, ⟨197, 70, true, true, -500000⟩, ⟨210, 96, true, true, -500000⟩, ⟨213, 103, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row212 : CheckedRow := ⟨212, ⟨[⟨49, 97, true, false, 500000⟩, ⟨202, 331, true, true, -500000⟩, ⟨206, 99, true, false, 500000⟩, ⟨333, 98, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row213 : CheckedRow := ⟨213, ⟨[⟨47, 100, true, false, 500000⟩, ⟨208, 102, true, false, 500000⟩, ⟨211, 103, true, false, 500000⟩, ⟨335, 101, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row214 : CheckedRow := ⟨214, ⟨[⟨214, 104, true, false, 500000⟩, ⟨214, 104, true, true, -500000⟩, ⟨215, 106, true, false, 500000⟩, ⟨217, 105, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row215 : CheckedRow := ⟨215, ⟨[⟨45, 100, false, true, 500001⟩, ⟨214, 106, true, true, -500000⟩, ⟨228, 122, true, true, -500000⟩, ⟨256, 169, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row216 : CheckedRow := ⟨216, ⟨[⟨216, 107, true, false, 500000⟩, ⟨216, 107, true, true, -500000⟩, ⟨218, 109, true, false, 500000⟩, ⟨222, 108, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row217 : CheckedRow := ⟨217, ⟨[⟨44, 97, false, true, 500001⟩, ⟨214, 105, true, true, -500000⟩, ⟨219, 111, true, true, -500000⟩, ⟨257, 173, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row218 : CheckedRow := ⟨218, ⟨[⟨42, 94, false, true, 500001⟩, ⟨216, 109, true, true, -500000⟩, ⟨230, 126, true, true, -500000⟩, ⟨259, 177, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row219 : CheckedRow := ⟨219, ⟨[⟨217, 111, true, false, 500000⟩, ⟨219, 110, true, false, 500000⟩, ⟨219, 110, true, true, -500000⟩, ⟨220, 112, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row220 : CheckedRow := ⟨220, ⟨[⟨219, 112, true, true, -500000⟩, ⟨221, 115, true, true, -500000⟩, ⟨231, 130, true, true, -500000⟩, ⟨260, 181, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row221 : CheckedRow := ⟨221, ⟨[⟨220, 115, true, false, 500000⟩, ⟨221, 113, true, false, 500000⟩, ⟨221, 113, true, true, -500000⟩, ⟨223, 114, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row222 : CheckedRow := ⟨222, ⟨[⟨39, 88, false, true, 500001⟩, ⟨216, 108, true, true, -500000⟩, ⟨224, 117, true, true, -500000⟩, ⟨262, 184, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row223 : CheckedRow := ⟨223, ⟨[⟨35, 84, false, true, 500001⟩, ⟨221, 114, true, true, -500000⟩, ⟨236, 137, true, true, -500000⟩, ⟨267, 191, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row224 : CheckedRow := ⟨224, ⟨[⟨222, 117, true, false, 500000⟩, ⟨224, 116, true, false, 500000⟩, ⟨224, 116, true, true, -500000⟩, ⟨225, 118, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row225 : CheckedRow := ⟨225, ⟨[⟨31, 76, false, true, 500001⟩, ⟨224, 118, true, true, -500000⟩, ⟨227, 120, true, true, -500000⟩, ⟨238, 140, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row226 : CheckedRow := ⟨226, ⟨[⟨30, 72, false, true, 500001⟩, ⟨227, 121, true, true, -500000⟩, ⟨239, 144, true, true, -500000⟩, ⟨270, 197, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row227 : CheckedRow := ⟨227, ⟨[⟨225, 120, true, false, 500000⟩, ⟨226, 121, true, false, 500000⟩, ⟨227, 119, true, false, 500000⟩, ⟨227, 119, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row228 : CheckedRow := ⟨228, ⟨[⟨215, 122, true, false, 500000⟩, ⟨229, 125, true, false, 500000⟩, ⟨232, 124, true, false, 500000⟩, ⟨241, 123, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row229 : CheckedRow := ⟨229, ⟨[⟨29, 68, false, true, 500001⟩, ⟨228, 125, true, true, -500000⟩, ⟨230, 129, true, true, -500000⟩, ⟨231, 133, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row230 : CheckedRow := ⟨230, ⟨[⟨218, 126, true, false, 500000⟩, ⟨229, 129, true, false, 500000⟩, ⟨234, 128, true, false, 500000⟩, ⟨244, 127, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row231 : CheckedRow := ⟨231, ⟨[⟨220, 130, true, false, 500000⟩, ⟨229, 133, true, false, 500000⟩, ⟨235, 132, true, false, 500000⟩, ⟨246, 131, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row232 : CheckedRow := ⟨232, ⟨[⟨28, 64, false, true, 500001⟩, ⟨228, 124, true, true, -500000⟩, ⟨233, 136, true, true, -500000⟩, ⟨271, 201, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row233 : CheckedRow := ⟨233, ⟨[⟨68, 336, true, false, 500000⟩, ⟨232, 136, true, false, 500000⟩, ⟨234, 135, true, false, 500000⟩, ⟨248, 134, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row234 : CheckedRow := ⟨234, ⟨[⟨230, 128, true, true, -500000⟩, ⟨233, 135, true, true, -500000⟩, ⟨238, 142, true, true, -500000⟩, ⟨274, 209, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row235 : CheckedRow := ⟨235, ⟨[⟨231, 132, true, true, -500000⟩, ⟨236, 139, true, true, -500000⟩, ⟨239, 146, true, true, -500000⟩, ⟨275, 213, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row236 : CheckedRow := ⟨236, ⟨[⟨65, 336, false, true, 500000⟩, ⟨223, 137, true, false, 500000⟩, ⟨235, 139, true, false, 500000⟩, ⟨250, 138, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row237 : CheckedRow := ⟨237, ⟨[⟨25, 56, false, true, 500001⟩, ⟨238, 143, true, true, -500000⟩, ⟨239, 147, true, true, -500000⟩, ⟨276, 217, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row238 : CheckedRow := ⟨238, ⟨[⟨225, 140, true, false, 500000⟩, ⟨234, 142, true, false, 500000⟩, ⟨237, 143, true, false, 500000⟩, ⟨252, 141, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row239 : CheckedRow := ⟨239, ⟨[⟨226, 144, true, false, 500000⟩, ⟨235, 146, true, false, 500000⟩, ⟨237, 147, true, false, 500000⟩, ⟨254, 145, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row240 : CheckedRow := ⟨240, ⟨[⟨240, 148, true, false, 500000⟩, ⟨240, 148, true, true, -500000⟩, ⟨241, 150, true, false, 500000⟩, ⟨243, 149, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row241 : CheckedRow := ⟨241, ⟨[⟨24, 52, false, true, 500001⟩, ⟨228, 123, true, true, -500000⟩, ⟨240, 150, true, true, -500000⟩, ⟨277, 221, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row242 : CheckedRow := ⟨242, ⟨[⟨242, 151, true, false, 500000⟩, ⟨242, 151, true, true, -500000⟩, ⟨244, 153, true, false, 500000⟩, ⟨248, 152, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row243 : CheckedRow := ⟨243, ⟨[⟨23, 49, false, true, 500001⟩, ⟨240, 149, true, true, -500000⟩, ⟨245, 156, true, true, -500000⟩, ⟨278, 225, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row244 : CheckedRow := ⟨244, ⟨[⟨21, 46, false, true, 500001⟩, ⟨230, 127, true, true, -500000⟩, ⟨242, 153, true, true, -500000⟩, ⟨280, 229, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row245 : CheckedRow := ⟨245, ⟨[⟨243, 156, true, false, 500000⟩, ⟨245, 154, true, false, 500000⟩, ⟨245, 154, true, true, -500000⟩, ⟨249, 155, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row246 : CheckedRow := ⟨246, ⟨[⟨20, 44, false, true, 500001⟩, ⟨231, 131, true, true, -500000⟩, ⟨247, 159, true, true, -500000⟩, ⟨281, 233, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row247 : CheckedRow := ⟨247, ⟨[⟨246, 159, true, false, 500000⟩, ⟨247, 157, true, false, 500000⟩, ⟨247, 157, true, true, -500000⟩, ⟨250, 158, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row248 : CheckedRow := ⟨248, ⟨[⟨18, 40, false, true, 500001⟩, ⟨233, 134, true, true, -500000⟩, ⟨242, 152, true, true, -500000⟩, ⟨251, 161, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row249 : CheckedRow := ⟨249, ⟨[⟨15, 36, false, true, 500001⟩, ⟨245, 155, true, true, -500000⟩, ⟨253, 164, true, true, -500000⟩, ⟨285, 237, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row250 : CheckedRow := ⟨250, ⟨[⟨13, 32, false, true, 500001⟩, ⟨236, 138, true, true, -500000⟩, ⟨247, 158, true, true, -500000⟩, ⟨255, 167, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row251 : CheckedRow := ⟨251, ⟨[⟨248, 161, true, false, 500000⟩, ⟨251, 160, true, false, 500000⟩, ⟨251, 160, true, true, -500000⟩, ⟨252, 162, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row252 : CheckedRow := ⟨252, ⟨[⟨9, 24, false, true, 500001⟩, ⟨238, 141, true, true, -500000⟩, ⟨251, 162, true, true, -500000⟩, ⟨289, 243, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row253 : CheckedRow := ⟨253, ⟨[⟨249, 164, true, false, 500000⟩, ⟨253, 163, true, false, 500000⟩, ⟨253, 163, true, true, -500000⟩, ⟨254, 165, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row254 : CheckedRow := ⟨254, ⟨[⟨8, 20, false, true, 500001⟩, ⟨239, 145, true, true, -500000⟩, ⟨253, 165, true, true, -500000⟩, ⟨255, 168, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row255 : CheckedRow := ⟨255, ⟨[⟨250, 167, true, false, 500000⟩, ⟨254, 168, true, false, 500000⟩, ⟨255, 166, true, false, 500000⟩, ⟨255, 166, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row256 : CheckedRow := ⟨256, ⟨[⟨215, 169, true, false, 500000⟩, ⟨258, 172, true, false, 500000⟩, ⟨261, 171, true, false, 500000⟩, ⟨291, 170, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row257 : CheckedRow := ⟨257, ⟨[⟨217, 173, true, false, 500000⟩, ⟨258, 176, true, false, 500000⟩, ⟨263, 175, true, false, 500000⟩, ⟨293, 174, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row258 : CheckedRow := ⟨258, ⟨[⟨256, 172, true, true, -500000⟩, ⟨257, 176, true, true, -500000⟩, ⟨259, 180, true, true, -500000⟩, ⟨260, 183, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row259 : CheckedRow := ⟨259, ⟨[⟨218, 177, true, false, 500000⟩, ⟨258, 180, true, false, 500000⟩, ⟨264, 179, true, false, 500000⟩, ⟨294, 178, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row260 : CheckedRow := ⟨260, ⟨[⟨1, 322, false, true, 500001⟩, ⟨220, 181, true, false, 500000⟩, ⟨258, 183, true, false, 500000⟩, ⟨296, 182, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row261 : CheckedRow := ⟨261, ⟨[⟨256, 171, true, true, -500000⟩, ⟨262, 187, true, true, -500000⟩, ⟨268, 195, true, true, -500000⟩, ⟨271, 203, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row262 : CheckedRow := ⟨262, ⟨[⟨222, 184, true, false, 500000⟩, ⟨261, 187, true, false, 500000⟩, ⟨264, 186, true, false, 500000⟩, ⟨299, 185, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row263 : CheckedRow := ⟨263, ⟨[⟨5, 10, false, true, 500001⟩, ⟨257, 175, true, true, -500000⟩, ⟨265, 189, true, true, -500000⟩, ⟨272, 206, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row264 : CheckedRow := ⟨264, ⟨[⟨259, 179, true, true, -500000⟩, ⟨262, 186, true, true, -500000⟩, ⟨267, 192, true, true, -500000⟩, ⟨274, 211, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row265 : CheckedRow := ⟨265, ⟨[⟨5, 327, false, true, 500001⟩, ⟨263, 189, true, false, 500000⟩, ⟨266, 190, true, false, 500000⟩, ⟨300, 188, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row266 : CheckedRow := ⟨266, ⟨[⟨2, 4, false, true, 500001⟩, ⟨265, 190, true, true, -500000⟩, ⟨267, 193, true, true, -500000⟩, ⟨270, 199, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row267 : CheckedRow := ⟨267, ⟨[⟨3, 325, false, true, 500001⟩, ⟨223, 191, true, false, 500000⟩, ⟨264, 192, true, false, 500000⟩, ⟨266, 193, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row268 : CheckedRow := ⟨268, ⟨[⟨7, 324, false, true, 500001⟩, ⟨261, 195, true, false, 500000⟩, ⟨269, 196, true, false, 500000⟩, ⟨302, 194, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row269 : CheckedRow := ⟨269, ⟨[⟨1, 2, false, true, 500001⟩, ⟨268, 196, true, true, -500000⟩, ⟨270, 200, true, true, -500000⟩, ⟨276, 218, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row270 : CheckedRow := ⟨270, ⟨[⟨226, 197, true, false, 500000⟩, ⟨266, 199, true, false, 500000⟩, ⟨269, 200, true, false, 500000⟩, ⟨305, 198, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row271 : CheckedRow := ⟨271, ⟨[⟨232, 201, true, false, 500000⟩, ⟨261, 203, true, false, 500000⟩, ⟨282, 204, true, false, 500000⟩, ⟨313, 202, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row272 : CheckedRow := ⟨272, ⟨[⟨263, 206, true, false, 500000⟩, ⟨273, 208, true, false, 500000⟩, ⟨283, 207, true, false, 500000⟩, ⟨314, 205, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row273 : CheckedRow := ⟨273, ⟨[⟨0, 0, false, true, 500001⟩, ⟨272, 208, true, true, -500000⟩, ⟨275, 216, true, true, -500000⟩, ⟨276, 220, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row274 : CheckedRow := ⟨274, ⟨[⟨234, 209, true, false, 500000⟩, ⟨264, 211, true, false, 500000⟩, ⟨284, 212, true, false, 500000⟩, ⟨315, 210, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row275 : CheckedRow := ⟨275, ⟨[⟨235, 213, true, false, 500000⟩, ⟨273, 216, true, false, 500000⟩, ⟨286, 215, true, false, 500000⟩, ⟨317, 214, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row276 : CheckedRow := ⟨276, ⟨[⟨237, 217, true, false, 500000⟩, ⟨269, 218, true, false, 500000⟩, ⟨273, 220, true, false, 500000⟩, ⟨288, 219, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row277 : CheckedRow := ⟨277, ⟨[⟨241, 221, true, false, 500000⟩, ⟨279, 224, true, false, 500000⟩, ⟨282, 223, true, false, 500000⟩, ⟨323, 222, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row278 : CheckedRow := ⟨278, ⟨[⟨243, 225, true, false, 500000⟩, ⟨279, 228, true, false, 500000⟩, ⟨283, 227, true, false, 500000⟩, ⟨324, 226, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row279 : CheckedRow := ⟨279, ⟨[⟨277, 224, true, true, -500000⟩, ⟨278, 228, true, true, -500000⟩, ⟨280, 232, true, true, -500000⟩, ⟨281, 236, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row280 : CheckedRow := ⟨280, ⟨[⟨244, 229, true, false, 500000⟩, ⟨279, 232, true, false, 500000⟩, ⟨284, 231, true, false, 500000⟩, ⟨325, 230, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row281 : CheckedRow := ⟨281, ⟨[⟨246, 233, true, false, 500000⟩, ⟨279, 236, true, false, 500000⟩, ⟨286, 235, true, false, 500000⟩, ⟨327, 234, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row282 : CheckedRow := ⟨282, ⟨[⟨170, 5, true, true, -500000⟩, ⟨271, 204, true, true, -500000⟩, ⟨277, 223, true, true, -500000⟩, ⟨287, 241, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row283 : CheckedRow := ⟨283, ⟨[⟨171, 8, true, true, -500000⟩, ⟨272, 207, true, true, -500000⟩, ⟨278, 227, true, true, -500000⟩, ⟨285, 238, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row284 : CheckedRow := ⟨284, ⟨[⟨173, 11, true, true, -500000⟩, ⟨274, 212, true, true, -500000⟩, ⟨280, 231, true, true, -500000⟩, ⟨289, 245, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row285 : CheckedRow := ⟨285, ⟨[⟨171, 326, true, true, -500000⟩, ⟨249, 237, true, false, 500000⟩, ⟨283, 238, true, false, 500000⟩, ⟨286, 239, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row286 : CheckedRow := ⟨286, ⟨[⟨174, 13, true, true, -500000⟩, ⟨275, 215, true, true, -500000⟩, ⟨281, 235, true, true, -500000⟩, ⟨285, 239, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row287 : CheckedRow := ⟨287, ⟨[⟨169, 323, true, true, -500000⟩, ⟨282, 241, true, false, 500000⟩, ⟨288, 242, true, false, 500000⟩, ⟨332, 240, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row288 : CheckedRow := ⟨288, ⟨[⟨175, 17, true, true, -500000⟩, ⟨276, 219, true, true, -500000⟩, ⟨287, 242, true, true, -500000⟩, ⟨289, 246, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row289 : CheckedRow := ⟨289, ⟨[⟨252, 243, true, false, 500000⟩, ⟨284, 245, true, false, 500000⟩, ⟨288, 246, true, false, 500000⟩, ⟨333, 244, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row290 : CheckedRow := ⟨290, ⟨[⟨290, 247, true, false, 500000⟩, ⟨290, 247, true, true, -500000⟩, ⟨293, 249, true, false, 500000⟩, ⟨298, 248, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row291 : CheckedRow := ⟨291, ⟨[⟨176, 21, true, true, -500000⟩, ⟨256, 170, true, true, -500000⟩, ⟨292, 252, true, true, -500000⟩, ⟨307, 268, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row292 : CheckedRow := ⟨292, ⟨[⟨291, 252, true, false, 500000⟩, ⟨292, 250, true, false, 500000⟩, ⟨292, 250, true, true, -500000⟩, ⟨299, 251, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row293 : CheckedRow := ⟨293, ⟨[⟨257, 174, true, true, -500000⟩, ⟨290, 249, true, true, -500000⟩, ⟨295, 255, true, true, -500000⟩, ⟨308, 272, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row294 : CheckedRow := ⟨294, ⟨[⟨179, 27, true, true, -500000⟩, ⟨259, 178, true, true, -500000⟩, ⟨297, 257, true, true, -500000⟩, ⟨310, 276, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row295 : CheckedRow := ⟨295, ⟨[⟨293, 255, true, false, 500000⟩, ⟨295, 253, true, false, 500000⟩, ⟨295, 253, true, true, -500000⟩, ⟨300, 254, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row296 : CheckedRow := ⟨296, ⟨[⟨180, 30, true, true, -500000⟩, ⟨260, 182, true, true, -500000⟩, ⟨297, 258, true, true, -500000⟩, ⟨311, 280, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row297 : CheckedRow := ⟨297, ⟨[⟨294, 257, true, false, 500000⟩, ⟨296, 258, true, false, 500000⟩, ⟨297, 256, true, false, 500000⟩, ⟨297, 256, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row298 : CheckedRow := ⟨298, ⟨[⟨181, 33, true, true, -500000⟩, ⟨290, 248, true, true, -500000⟩, ⟨301, 260, true, true, -500000⟩, ⟨312, 284, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row299 : CheckedRow := ⟨299, ⟨[⟨183, 37, true, true, -500000⟩, ⟨262, 185, true, true, -500000⟩, ⟨292, 251, true, true, -500000⟩, ⟨303, 263, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row300 : CheckedRow := ⟨300, ⟨[⟨186, 41, true, true, -500000⟩, ⟨265, 188, true, true, -500000⟩, ⟨295, 254, true, true, -500000⟩, ⟨316, 288, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row301 : CheckedRow := ⟨301, ⟨[⟨298, 260, true, false, 500000⟩, ⟨301, 259, true, false, 500000⟩, ⟨301, 259, true, true, -500000⟩, ⟨302, 261, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row302 : CheckedRow := ⟨302, ⟨[⟨188, 45, true, true, -500000⟩, ⟨268, 194, true, true, -500000⟩, ⟨301, 261, true, true, -500000⟩, ⟨318, 292, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row303 : CheckedRow := ⟨303, ⟨[⟨299, 263, true, false, 500000⟩, ⟨303, 262, true, false, 500000⟩, ⟨303, 262, true, true, -500000⟩, ⟨304, 264, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row304 : CheckedRow := ⟨304, ⟨[⟨191, 50, true, true, -500000⟩, ⟨303, 264, true, true, -500000⟩, ⟨306, 266, true, true, -500000⟩, ⟨320, 296, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row305 : CheckedRow := ⟨305, ⟨[⟨192, 53, true, true, -500000⟩, ⟨270, 198, true, true, -500000⟩, ⟨306, 267, true, true, -500000⟩, ⟨321, 300, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row306 : CheckedRow := ⟨306, ⟨[⟨304, 266, true, false, 500000⟩, ⟨305, 267, true, false, 500000⟩, ⟨306, 265, true, false, 500000⟩, ⟨306, 265, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row307 : CheckedRow := ⟨307, ⟨[⟨291, 268, true, false, 500000⟩, ⟨309, 271, true, false, 500000⟩, ⟨313, 270, true, false, 500000⟩, ⟨323, 269, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row308 : CheckedRow := ⟨308, ⟨[⟨293, 272, true, false, 500000⟩, ⟨309, 275, true, false, 500000⟩, ⟨314, 274, true, false, 500000⟩, ⟨324, 273, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row309 : CheckedRow := ⟨309, ⟨[⟨307, 271, true, true, -500000⟩, ⟨308, 275, true, true, -500000⟩, ⟨310, 279, true, true, -500000⟩, ⟨311, 283, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row310 : CheckedRow := ⟨310, ⟨[⟨294, 276, true, false, 500000⟩, ⟨309, 279, true, false, 500000⟩, ⟨315, 278, true, false, 500000⟩, ⟨325, 277, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row311 : CheckedRow := ⟨311, ⟨[⟨296, 280, true, false, 500000⟩, ⟨309, 283, true, false, 500000⟩, ⟨317, 282, true, false, 500000⟩, ⟨327, 281, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row312 : CheckedRow := ⟨312, ⟨[⟨298, 284, true, false, 500000⟩, ⟨313, 287, true, false, 500000⟩, ⟨314, 286, true, false, 500000⟩, ⟨329, 285, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row313 : CheckedRow := ⟨313, ⟨[⟨271, 202, true, true, -500000⟩, ⟨307, 270, true, true, -500000⟩, ⟨312, 287, true, true, -500000⟩, ⟨318, 294, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row314 : CheckedRow := ⟨314, ⟨[⟨272, 205, true, true, -500000⟩, ⟨308, 274, true, true, -500000⟩, ⟨312, 286, true, true, -500000⟩, ⟨316, 290, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row315 : CheckedRow := ⟨315, ⟨[⟨195, 60, true, true, -500000⟩, ⟨274, 210, true, true, -500000⟩, ⟨310, 278, true, true, -500000⟩, ⟨320, 298, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row316 : CheckedRow := ⟨316, ⟨[⟨300, 288, true, false, 500000⟩, ⟨314, 290, true, false, 500000⟩, ⟨317, 291, true, false, 500000⟩, ⟨330, 289, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row317 : CheckedRow := ⟨317, ⟨[⟨275, 214, true, true, -500000⟩, ⟨311, 282, true, true, -500000⟩, ⟨316, 291, true, true, -500000⟩, ⟨321, 302, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row318 : CheckedRow := ⟨318, ⟨[⟨302, 292, true, false, 500000⟩, ⟨313, 294, true, false, 500000⟩, ⟨319, 295, true, false, 500000⟩, ⟨332, 293, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row319 : CheckedRow := ⟨319, ⟨[⟨197, 69, true, true, -500000⟩, ⟨318, 295, true, true, -500000⟩, ⟨320, 299, true, true, -500000⟩, ⟨321, 303, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row320 : CheckedRow := ⟨320, ⟨[⟨304, 296, true, false, 500000⟩, ⟨315, 298, true, false, 500000⟩, ⟨319, 299, true, false, 500000⟩, ⟨333, 297, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row321 : CheckedRow := ⟨321, ⟨[⟨305, 300, true, false, 500000⟩, ⟨317, 302, true, false, 500000⟩, ⟨319, 303, true, false, 500000⟩, ⟨335, 301, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row322 : CheckedRow := ⟨322, ⟨[⟨322, 304, true, false, 500000⟩, ⟨322, 304, true, true, -500000⟩, ⟨323, 306, true, false, 500000⟩, ⟨329, 305, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row323 : CheckedRow := ⟨323, ⟨[⟨198, 73, true, true, -500000⟩, ⟨277, 222, true, true, -500000⟩, ⟨307, 269, true, true, -500000⟩, ⟨322, 306, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row324 : CheckedRow := ⟨324, ⟨[⟨199, 77, true, true, -500000⟩, ⟨278, 226, true, true, -500000⟩, ⟨308, 273, true, true, -500000⟩, ⟨326, 309, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row325 : CheckedRow := ⟨325, ⟨[⟨201, 79, true, true, -500000⟩, ⟨280, 230, true, true, -500000⟩, ⟨310, 277, true, true, -500000⟩, ⟨328, 311, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row326 : CheckedRow := ⟨326, ⟨[⟨324, 309, true, false, 500000⟩, ⟨326, 307, true, false, 500000⟩, ⟨326, 307, true, true, -500000⟩, ⟨330, 308, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row327 : CheckedRow := ⟨327, ⟨[⟨202, 82, true, true, -500000⟩, ⟨281, 234, true, true, -500000⟩, ⟨311, 281, true, true, -500000⟩, ⟨328, 312, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row328 : CheckedRow := ⟨328, ⟨[⟨325, 311, true, false, 500000⟩, ⟨327, 312, true, false, 500000⟩, ⟨328, 310, true, false, 500000⟩, ⟨328, 310, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row329 : CheckedRow := ⟨329, ⟨[⟨203, 85, true, true, -500000⟩, ⟨312, 285, true, true, -500000⟩, ⟨322, 305, true, true, -500000⟩, ⟨331, 314, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row330 : CheckedRow := ⟨330, ⟨[⟨207, 89, true, true, -500000⟩, ⟨316, 289, true, true, -500000⟩, ⟨326, 308, true, true, -500000⟩, ⟨334, 317, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row331 : CheckedRow := ⟨331, ⟨[⟨329, 314, true, false, 500000⟩, ⟨331, 313, true, false, 500000⟩, ⟨331, 313, true, true, -500000⟩, ⟨332, 315, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row332 : CheckedRow := ⟨332, ⟨[⟨209, 92, true, true, -500000⟩, ⟨287, 240, true, true, -500000⟩, ⟨318, 293, true, true, -500000⟩, ⟨331, 315, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row333 : CheckedRow := ⟨333, ⟨[⟨212, 98, true, true, -500000⟩, ⟨289, 244, true, true, -500000⟩, ⟨320, 297, true, true, -500000⟩, ⟨336, 320, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row334 : CheckedRow := ⟨334, ⟨[⟨330, 317, true, false, 500000⟩, ⟨334, 316, true, false, 500000⟩, ⟨334, 316, true, true, -500000⟩, ⟨335, 318, true, false, 500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row335 : CheckedRow := ⟨335, ⟨[⟨213, 101, true, true, -500000⟩, ⟨321, 301, true, true, -500000⟩, ⟨334, 318, true, true, -500000⟩, ⟨336, 321, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def row336 : CheckedRow := ⟨336, ⟨[⟨333, 320, true, false, 500000⟩, ⟨335, 321, true, false, 500000⟩, ⟨336, 319, true, false, 500000⟩, ⟨336, 319, true, true, -500000⟩]⟩, by decide +kernel, by decide +kernel⟩
private def batch000 : Array CheckedRow := ⟨[row000, row001, row002, row003, row004, row005, row006, row007, row008, row009, row010, row011, row012, row013, row014, row015, row016, row017, row018, row019]⟩
private def batch020 : Array CheckedRow := ⟨[row020, row021, row022, row023, row024, row025, row026, row027, row028, row029, row030, row031, row032, row033, row034, row035, row036, row037, row038, row039]⟩
private def batch040 : Array CheckedRow := ⟨[row040, row041, row042, row043, row044, row045, row046, row047, row048, row049, row050, row051, row052, row053, row054, row055, row056, row057, row058, row059]⟩
private def batch060 : Array CheckedRow := ⟨[row060, row061, row062, row063, row064, row065, row066, row067, row068, row069, row070, row071, row072, row073, row074, row075, row076, row077, row078, row079]⟩
private def batch080 : Array CheckedRow := ⟨[row080, row081, row082, row083, row084, row085, row086, row087, row088, row089, row090, row091, row092, row093, row094, row095, row096, row097, row098, row099]⟩
private def batch100 : Array CheckedRow := ⟨[row100, row101, row102, row103, row104, row105, row106, row107, row108, row109, row110, row111, row112, row113, row114, row115, row116, row117, row118, row119]⟩
private def batch120 : Array CheckedRow := ⟨[row120, row121, row122, row123, row124, row125, row126, row127, row128, row129, row130, row131, row132, row133, row134, row135, row136, row137, row138, row139]⟩
private def batch140 : Array CheckedRow := ⟨[row140, row141, row142, row143, row144, row145, row146, row147, row148, row149, row150, row151, row152, row153, row154, row155, row156, row157, row158, row159]⟩
private def batch160 : Array CheckedRow := ⟨[row160, row161, row162, row163, row164, row165, row166, row167, row168, row169, row170, row171, row172, row173, row174, row175, row176, row177, row178, row179]⟩
private def batch180 : Array CheckedRow := ⟨[row180, row181, row182, row183, row184, row185, row186, row187, row188, row189, row190, row191, row192, row193, row194, row195, row196, row197, row198, row199]⟩
private def batch200 : Array CheckedRow := ⟨[row200, row201, row202, row203, row204, row205, row206, row207, row208, row209, row210, row211, row212, row213, row214, row215, row216, row217, row218, row219]⟩
private def batch220 : Array CheckedRow := ⟨[row220, row221, row222, row223, row224, row225, row226, row227, row228, row229, row230, row231, row232, row233, row234, row235, row236, row237, row238, row239]⟩
private def batch240 : Array CheckedRow := ⟨[row240, row241, row242, row243, row244, row245, row246, row247, row248, row249, row250, row251, row252, row253, row254, row255, row256, row257, row258, row259]⟩
private def batch260 : Array CheckedRow := ⟨[row260, row261, row262, row263, row264, row265, row266, row267, row268, row269, row270, row271, row272, row273, row274, row275, row276, row277, row278, row279]⟩
private def batch280 : Array CheckedRow := ⟨[row280, row281, row282, row283, row284, row285, row286, row287, row288, row289, row290, row291, row292, row293, row294, row295, row296, row297, row298, row299]⟩
private def batch300 : Array CheckedRow := ⟨[row300, row301, row302, row303, row304, row305, row306, row307, row308, row309, row310, row311, row312, row313, row314, row315, row316, row317, row318, row319]⟩
private def batch320 : Array CheckedRow := ⟨[row320, row321, row322, row323, row324, row325, row326, row327, row328, row329, row330, row331, row332, row333, row334, row335, row336]⟩
private def blocks : Array (Array CheckedRow) := ⟨[batch000, batch020, batch040, batch060, batch080, batch100, batch120, batch140, batch160, batch180, batch200, batch220, batch240, batch260, batch280, batch300, batch320]⟩

private def checked (b : Row) : CheckedRow :=
  (blocks.getD (b.val / 20) #[]).getD (b.val % 20) row000

private theorem checked_index : ∀ b : Row, (checked b).index = b := by decide +kernel

def lookup (b : Row) (t : Fin 4) : Link := (checked b).entries.getD t.val default

theorem valid_lookup (b : Row) (t : Fin 4) : (lookup b t).Valid b := by
  simpa only [lookup, checked_index] using (checked b).valid t

theorem separated (b : Row) (t u : Fin 4) :
    t ≠ u → (lookup b t).label ≠ (lookup b u).label := (checked b).separate t u

end E97Core.EdgeCert
