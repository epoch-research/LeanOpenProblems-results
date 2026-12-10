import Submission.Proof.Surplus127

/-! # The actual retained atoms, dyadic keys, and their numerical inverse

No new column family. The original fiber and its full veto banks are
accessed by `decode ∈ F.names`; in particular this test may depend on `q`.
The sentinel is kept at `t=1`. Repeated slot dyads are allowed, but slot
*values* must be exactly the canonical decreasing readout of this name. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127
noncomputable section

abbrev Box (r : ℕ) := ℕ × (Fin r → ℕ)
abbrev Key (r : ℕ) := Sigma fun _ : Box r => (ℕ × ℤ) × Sigma fun _t : ℕ => Sigma fun _f : ℕ => ℕ
namespace Key
variable {r : ℕ} (g : Key r)
abbrev Q := g.1.1
abbrev S := g.1.2
abbrev d := g.2.1.1
abbrev h := g.2.1.2
abbrev t := g.2.2.1
abbrev f := g.2.2.2.1
abbrev e := g.2.2.2.2
/-- The defect belongs in the *common* modulus. -/
def m := g.t * Nat.lcm g.d g.e
end Key

/-- `[s,2s)` contains `s` integers, not `2s` or the number of primes. -/
def ints (s : ℕ) := Ico s (2*s)
@[simp] theorem card_ints (s : ℕ) : (ints s).card = s := by simp [ints]; omega
namespace Box
variable {r : ℕ} (B : Box r)
def rows := Fintype.piFinset fun i => ints (B.2 i)
def points := ints B.1 ×ˢ B.rows
def vol := B.1 * ∏ i, B.2 i
@[simp] theorem card_rows : B.rows.card = ∏ i, B.2 i := by simp [rows]
@[simp] theorem card_points : B.points.card = B.vol := by simp [points,vol]
end Box

variable (F : Family)
/-- Total extension, used only on actual names in the forward map. -/
def row (a : Name) (i : Fin F.r) := ((slots F.S F.r a.2.2)[i.val]?).getD 0

theorem row_spec {a : Name} (ha : a ∈ F.names) : List.ofFn (row F a) = slots F.S F.r a.2.2 := by
  have el := eligible_name F.X_nonneg ha
  have hl := (slots_spec F.banks.slotPrime el.many el.sf).1
  apply List.ext_getElem (by simp [hl]); intro i h₁ h₂
  rw [List.getElem_ofFn]; simp [row,List.getElem?_eq_getElem h₂]

theorem row_mem {a : Name} (ha : a ∈ F.names) (i : Fin F.r) : row F a i ∈ F.S := by
  have el := eligible_name F.X_nonneg ha
  apply ((slots_spec F.banks.slotPrime el.many el.sf).2.2.1 _ ?_).1
  rw [← row_spec F ha]; exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem row_prod {a : Name} (ha : a ∈ F.names) : ∏ i, row F a i = F.slotProd a := by
  rw [← Fin.prod_ofFn,row_spec F ha]; rfl

theorem row_inverse {a : Name} (ha : a ∈ F.names) : F.rest a * ∏ i, row F a i = a.2.2 := by
  rw [row_prod F ha]; have el := eligible_name F.X_nonneg ha
  exact (slots_spec F.banks.slotPrime el.many el.sf).2.2.2.1

abbrev Atom := Sigma fun _ : ℕ × Name => ℕ × ℤ
namespace Atom
abbrev d (x : Atom) := x.1.1
abbrev a (x : Atom) := x.1.2
abbrev e (x : Atom) := x.2.1
abbrev h (x : Atom) := x.2.2
end Atom

def modes (H : ℕ) := (ClassSmooth126.band H).erase 0
def atoms (H : ℕ) : Finset Atom := (divs F.J ×ˢ F.names).sigma fun da =>
  ((F.rest da.2).divisors.filter fun _ => da.1.Coprime (F.block da.2)) ×ˢ modes H

theorem mem_atoms {H : ℕ} {x : Atom} : x ∈ atoms F H ↔ x.d ∈ divs F.J ∧ x.a ∈ F.names ∧
    x.e ∈ (F.rest x.a).divisors ∧ x.d.Coprime (F.block x.a) ∧ x.h ∈ modes H := by
  simp only [atoms,mem_sigma,mem_product,mem_filter]; tauto

def key (x : Atom) : Key F.r := ⟨(base x.a.1, fun i => base (row F x.a i)), (x.d,x.h),⟨x.a.2.1,⟨F.rest x.a,x.e⟩⟩⟩
def groups (H : ℕ) := (atoms F H).image (key F)

def readPoint (x : Atom) := (x.a.1,row F x.a)

theorem readPoint_mem {H : ℕ} {x : Atom} (hx : x ∈ atoms F H) : readPoint F x ∈ (key F x).1.points := by
  have ha := (mem_atoms F |>.mp hx).2.1
  have el := eligible_name F.X_nonneg ha
  exact mem_product.mpr ⟨mem_Ico.mpr (in_prime_dyad (F.banks.targetPrime _ (F.banks.targets el.target)).ne_zero),
    Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr (in_prime_dyad (F.banks.slotPrime _ (row_mem F ha i)).ne_zero)⟩

def decode {r : ℕ} (g : Key r) (q : ℕ) (u : Fin r → ℕ) : Name := (q,g.t,g.f*∏ i,u i)
def rebuild {r : ℕ} (g : Key r) (v : ℕ × (Fin r → ℕ)) : Atom := ⟨(g.d,decode g v.1 v.2),g.e,g.h⟩

theorem rebuild_read {H : ℕ} {x : Atom} (hx : x ∈ atoms F H) : rebuild (key F x) (readPoint F x) = x := by
  obtain ⟨⟨d,⟨q,t,v⟩⟩,e,h⟩ := x
  have ha := (mem_atoms F |>.mp hx).2.1
  simp only [rebuild,key,readPoint,decode,Key.d,Key.t,Key.e,Key.h,Key.f,Atom.d,Atom.a,Atom.e,Atom.h,row_inverse F ha]

/-- Public, trial-blind joint mask. Equivalent to testing the actual
retained atom and whether its forward readout returns exactly this point
and key. It includes no owner residue or symbol. -/
def mask (H : ℕ) (g : Key F.r) (q : ℕ) (u : Fin F.r → ℕ) : Prop :=
  let x := rebuild g (q,u)
  x ∈ atoms F H ∧ key F x = g ∧ readPoint F x = (q,u)

/-- A transparent membership specification for downstream numerical rules. -/
theorem mask_iff (H : ℕ) (g : Key F.r) (q : ℕ) (u : Fin F.r → ℕ) :
    mask F H g q u ↔ let a := decode g q u
      g.d ∈ divs F.J ∧ a ∈ F.names ∧ g.e ∈ g.f.divisors ∧ g.d.Coprime (F.block a) ∧ g.h ∈ modes H ∧
      F.rest a = g.f ∧ row F a = u ∧ base q = g.Q ∧ (fun i => base (u i)) = g.S := by
  let a := decode g q u
  constructor
  · rintro ⟨hx,hk,hv⟩
    obtain ⟨hd,ha,he,hc,hh⟩ := (mem_atoms F).mp hx
    have ef : F.rest a = g.f := congrArg Key.f hk
    have eu : row F a = u := congrArg Prod.snd hv
    have eS : (fun i => base (row F a i)) = g.S := congrArg Key.S hk
    exact ⟨hd,ha,ef ▸ he,hc,hh,ef,eu,congrArg Key.Q hk,eu ▸ eS⟩
  · rintro ⟨hd,ha,he,hc,hh,ef,eu,hq,hS⟩
    refine ⟨(mem_atoms F).mpr ⟨hd,ha,ef.symm ▸ he,hc,hh⟩,?_,Prod.ext rfl eu⟩
    change (⟨(base q, fun i => base (row F a i)),(g.d,g.h),⟨g.t,⟨F.rest a,g.e⟩⟩⟩ : Key F.r) = g
    rw [show F.rest a=g.f from ef,show row F a=u from eu,hq,hS]

end
end Erdos970.Research.Group127
