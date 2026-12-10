import Lean

/-! Text transport for the hexagon refutation. Each literal contains an LZ4 raw
block encoded with base64; the uncompressed bytes are ASCII rows of integers.
This decoder is used only by the elaborator. Every proof term generated from
its output has to type-check, so decoder correctness is not a premise. -/

namespace Hexshort.Build

private def base64 (s : String) : Except String ByteArray := do
  let mut out : ByteArray := ByteArray.empty
  let mut acc := 0
  let mut bits := 0
  for a in s.toUTF8 do
    let t := a.toNat
    let v := if 65 ≤ t && t ≤ 90 then t - 65 else if 97 ≤ t && t ≤ 122 then t - 71
      else if 48 ≤ t && t ≤ 57 then t + 4 else if t == 43 then 62 else if t == 47 then 63 else 64
    if v == 64 then throw "unexpected base64 character"
    acc := acc * 64 + v
    bits := bits + 6
    if 8 ≤ bits then
      bits := bits - 8
      out := out.push ((acc / 2^bits).toUInt8)
      acc := acc % 2^bits
  return out

private partial def readLen (input : ByteArray) (i n : Nat) : Except String (Nat × Nat) := do
  if i ≥ input.size then throw "truncated length"
  let b := input[i]!.toNat
  if b == 255 then readLen input (i+1) (n+b) else return (i+1,n+b)

partial def unpack (s : String) : Except String String := do
  let input ← base64 s
  let mut out : ByteArray := ByteArray.empty
  let mut i := 0
  while i < input.size do
    let tok := input[i]!.toNat
    let (start,len) ← if tok / 16 == 15 then readLen input (i+1) 15 else pure (i+1,tok/16)
    if start + len > input.size then throw "truncated literals"
    for j in [start:start+len] do out := out.push input[j]!
    i := start + len
    if i < input.size then
      if i+2 > input.size then throw "truncated distance"
      let off := input[i]!.toNat + 256 * input[i+1]!.toNat
      if off == 0 || off > out.size then throw "bad distance"
      let (next,n) ← if tok % 16 == 15 then readLen input (i+2) 15 else pure (i+2,tok%16)
      i := next
      for _ in [:n+4] do out := out.push out[out.size - off]!
  match String.fromUTF8? out with
  | none => throw "invalid text"
  | some v => return v

end Hexshort.Build
