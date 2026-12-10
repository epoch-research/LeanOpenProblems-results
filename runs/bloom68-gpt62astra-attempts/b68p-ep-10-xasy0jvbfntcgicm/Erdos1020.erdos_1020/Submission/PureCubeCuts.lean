import Submission.PureCubeShapes

/-! A diagonal instruction specifies a tail and two cells. In each column the
omitted level and the two displayed levels must be distinct. The fourth level
is their XOR. All three cells must be non-gaps, allowing use of the protected
fiber under the hypothesis that the tail is present. -/
namespace Erdos1020.Blocks.Cube.Pure
open Mixed Finset

def plug (t z : ℕ) : ℕ :=
  let a := t%64
  if t < 64 then 64*z+a else if t < 128 then 64*(a/16)+16*z+a%16
  else if t < 192 then 16*(a/4)+4*z+a%4 else 4*a+z
private theorem plug_test : ∀ t : Fin 256, ∀ z : Fin 4,
    plug t z < 256 ∧ cell (plug t z) = (axis t).insertNth z (tail t) := by decide +kernel
lemma plug_ok {t : ℕ} (ht : t < 256) (z : Fin 4) :
    plug t z < 256 ∧ cell (plug t z) = (axis t).insertNth z (tail t) := plug_test ⟨t,ht⟩ z

def nz (w : ℕ) : Bool := (w ||| (w >>> 1)) &&& 85 == 85
private theorem nz_test : ∀ w : Fin 256, nz w → ∀ j, cell w j ≠ 0 := by decide +kernel
private lemma cell_xor (x y : ℕ) (j : Fin 4) :
    ((cell (x ^^^ y)) j).val = ((cell x) j).val ^^^ ((cell y) j).val := by
  unfold cell
  change ((x ^^^ y) / (2^2)^(3-j.val)) % 2^2 = _
  simp only [← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]; simp [Nat.shiftRight_eq_div_pow,Nat.pow_mul]
private lemma apart {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : nz (x ^^^ y)) (j : Fin 4) : cell x j ≠ cell y j := by
  intro he; apply nz_test ⟨_,Nat.xor_lt_two_pow (n := 8) hx hy⟩ h j
  apply Fin.ext; simp [cell_xor,he]
private theorem fourth : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    (a.val ^^^ b.val ^^^ c.val) ≠ a.val ∧ (a.val ^^^ b.val ^^^ c.val) ≠ b.val ∧
    (a.val ^^^ b.val ^^^ c.val) ≠ c.val := by decide +kernel

def canCut (d : Tables) (h t x y : ℕ) : Bool :=
  let e := plug t 0; let z := e ^^^ x ^^^ y; let H := h ||| d.dn (plug t 3)
  nz (e ^^^ x) && nz (e ^^^ y) && nz (x ^^^ y) && has H x && has H y && has H z

lemma cut_sound {d : Tables} (ok : TablesOK d) {G M} (v : Valid G M) {h t x y : ℕ}
    (ho : Outside G h) (ht : t < 256) (hx : x < 256) (hy : y < 256) (hh : canCut d h t x y) :
    tail t ∉ M (axis t) := by
  intro hm
  let e := plug t 0; let z := e ^^^ x ^^^ y
  let H := h ||| d.dn (plug t 3)
  change (_ && _ && _ && has H x && has H y && has H z) = true at hh
  simp only [Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,p⟩,q⟩,r⟩ := hh
  have he : e < 256 := (plug_ok ht 0).1
  have hz : z < 256 := Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) he hx) hy
  have ho' : Outside G H := outside_add ok v ho (plug_ok ht 3).1
    (by change cell (plug t (3 : Fin 4).val) ∉ G; rw [(plug_ok ht 3).2]; exact v.fiber _ _ hm _)
  have ex (j) : cell e j ≠ cell x j := apart he hx a j
  have ey (j) : cell e j ≠ cell y j := apart he hy b j
  have xy (j) : cell x j ≠ cell y j := apart hx hy c j
  have zs (j) : cell z j ≠ cell e j ∧ cell z j ≠ cell x j ∧ cell z j ≠ cell y j := by
    have hh := fourth _ _ _ (ex j) (ey j) (xy j)
    simpa only [ne_eq,Fin.ext_iff,z,cell_xor] using hh
  obtain ⟨u,hu⟩ := v.diag _ _ hm ![cell x,cell y,cell z]
    (inj_three (fun j => ⟨xy j,(zs j).2.1.symm,(zs j).2.2.symm⟩)) (by
      intro u j; rw [← (plug_ok ht 0).2]; fin_cases u
      · exact (ex j).symm
      · exact (ey j).symm
      · exact (zs j).1)
  fin_cases u
  · exact ho' x hx p hu
  · exact ho' y hy q hu
  · exact ho' z hz r hu

end Erdos1020.Blocks.Cube.Pure
