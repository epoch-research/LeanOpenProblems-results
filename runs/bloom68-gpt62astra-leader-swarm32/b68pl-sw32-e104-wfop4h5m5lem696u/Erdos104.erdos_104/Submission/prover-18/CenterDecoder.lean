import Submission.SeedWidths

/-! A bounded rational decoder for each marked center from its three unit sites. It is valid
in the pinned split frame; numerator lifting tracks existing seed denominators explicitly. -/
namespace Erdos104.CenterDecoder
open CoalescentFrame SeedSnapModel SeedWidths Filter MvPolynomial
noncomputable section

variable {α R F σ : Type*} [CommRing R] [Field F]

inductive Tree (α : Type*) : Type _
  | atom (i : α)
  | minus (a b : Tree α)
  | times (a b : Tree α)
namespace Tree

def value (v : α → F) : Tree α → F
  | atom i => v i
  | minus a b => a.value v - b.value v
  | times a b => a.value v * b.value v

def lift (v : α → Expr R) : Tree α → Expr R
  | atom i => v i
  | minus a b => (a.lift v).sub (b.lift v)
  | times a b => (a.lift v).mul (b.lift v)

def weight : Tree α → ℕ
  | atom _ => 1
  | minus a b => 2 * (a.weight+b.weight)
  | times a b => a.weight+b.weight

theorem interprets (φ : R →+* F) (t : Tree α) {v : α → Expr R} (hv : ∀ i, (v i).valid φ) :
    (t.lift v).valid φ ∧ (t.lift v).val φ = t.value (fun i => (v i).val φ) := by
  induction t with
  | atom i => exact ⟨hv i,rfl⟩
  | minus a b ha hb => exact ⟨Expr.sub_valid ha.1 hb.1, by rw [lift,value,Expr.val_sub ha.1 hb.1,ha.2,hb.2]⟩
  | times a b ha hb => exact ⟨Expr.mul_valid ha.1 hb.1, by rw [lift,value,Expr.val_mul,ha.2,hb.2]⟩

theorem cost_lift [Fintype σ] (t : Tree α) {v : α → Expr (MvPolynomial σ R)} (D : ℕ)
    (h : ∀ i, cost (v i) ≤ D) : cost (t.lift v) ≤ t.weight*D := by
  induction t with
  | atom i => simpa [weight,lift] using h i
  | minus a b ha hb =>
    rw [lift,weight,Nat.mul_assoc,Nat.add_mul]; exact (cost_sub ..).trans (Nat.mul_le_mul_left _ (Nat.add_le_add ha hb))
  | times a b ha hb => rw [lift,weight,Nat.add_mul]; exact (cost_mul ..).trans (Nat.add_le_add ha hb)
end Tree

abbrev Key := Fin 3 × Bool
abbrev Form := Tree Key
def z (i : Fin 3) : Form := .atom (i,false)
def w (i : Fin 3) : Form := .atom (i,true)
def a (i : Fin 3) := (w i).minus (w 0)
def b (i : Fin 3) := (z i).minus (z 0)
def u (i : Fin 3) := ((z i).times (w i)).minus ((z 0).times (w 0))
def det := ((a 1).times (b 2)).minus ((a 2).times (b 1))
def nz := ((u 1).times (b 2)).minus ((u 2).times (b 1))
def nw := ((a 1).times (u 2)).minus ((a 2).times (u 1))

def coords {T : Type*} (p : Fin 3 → Split T) : Key → T
  | (i,false) => (p i).z
  | (i,true) => (p i).w

/-- The triple-center denominator is nonzero for any three distinct split-unit sites, not
merely for Euclidean generic points. Distinct `z` suffices. -/
theorem cramer (p : Fin 3 → Split F) (c : Split F) (hc : ∀ i, chord (p i) c = 1)
    (hinj : Function.Injective (fun i => (p i).z)) :
    det.value (coords p) ≠ 0 ∧ nz.value (coords p) / det.value (coords p) = c.z ∧
      nw.value (coords p) / det.value (coords p) = c.w := by
  let t i := (p i).z-c.z
  have ht i : t i ≠ 0 := left_ne_zero_of_mul_eq_one (hc i)
  have hv i : (p i).w = c.w + (t i)⁻¹ := by
    have h : (p i).w-c.w = (t i)⁻¹ := eq_inv_of_mul_eq_one_right (hc i)
    linear_combination h
  have hid i : (p i).z = c.z+t i := by dsimp [t]; abel
  have hsep {i j} (h : i≠j) : t i - t j ≠ 0 := sub_ne_zero.mpr fun e => h (hinj (by change (p i).z = (p j).z; rw [hid i,hid j,e]))
  have eqdet : det.value (coords p) * (t 0*t 1*t 2) = (t 1 - t 0)*(t 2 - t 0)*(t 1 - t 2) := by
    simp only [det,a,b,w,z,Tree.value,coords,hv,hid]
    field_simp [ht 0,ht 1,ht 2]; ring
  have hD : det.value (coords p) ≠ 0 := by
    intro e; rw [e,zero_mul] at eqdet
    exact mul_ne_zero (mul_ne_zero (hsep (by decide : (1:Fin 3) ≠ 0)) (hsep (by decide : (2:Fin 3) ≠ 0)))
      (hsep (by decide : (1:Fin 3) ≠ 2)) eqdet.symm
  have hu i : (u i).value (coords p) = c.z*(a i).value (coords p) + c.w*(b i).value (coords p) := by
    have h0 := hc 0; have hi := hc i
    unfold chord at h0 hi
    simp only [u,a,b,w,z,Tree.value,coords]; linear_combination hi-h0
  exact ⟨hD,(div_eq_iff hD).mpr (by simp only [nz,det,Tree.value,hu]; ring),
    (div_eq_iff hD).mpr (by simp only [nw,det,Tree.value,hu]; ring)⟩

def divide (a b : Expr R) : Expr R := ⟨a.num*b.den,a.den*b.num⟩
lemma div_good {φ : R →+* F} {x y : Expr R} (hx : x.valid φ) (hy : y.valid φ) (hn : y.val φ ≠ 0) :
    (divide x y).valid φ ∧ (divide x y).val φ = x.val φ / y.val φ := by
  have hb : φ y.num ≠ 0 := fun e => hn ((Expr.val_zero_iff hy).mpr e)
  exact ⟨by simpa only [divide,Expr.valid,map_mul] using mul_ne_zero hx hb,
    by simp only [divide,Expr.val,map_mul,div_eq_mul_inv,mul_inv,inv_inv]; ring⟩
lemma div_cost [Fintype σ] (x y : Expr (MvPolynomial σ R)) : cost (divide x y) ≤ cost x + cost y := by
  have h₁ := mul_bound x.num y.den; have h₂ := mul_bound x.den y.num
  dsimp [cost,divide]; omega

/-- Literal denominator-tracking rational coordinates. -/
def decode (q : Fin 3 → Split (Expr R)) : Split (Expr R) :=
  ⟨divide (nz.lift (coords q)) (det.lift (coords q)),divide (nw.lift (coords q)) (det.lift (coords q))⟩

def splitVal (φ : R →+* F) (p : Split (Expr R)) : Split F := ⟨p.z.val φ,p.w.val φ⟩

theorem decode_valid (φ : R →+* F) (q : Fin 3 → Split (Expr R)) (hq : ∀ i, (q i).z.valid φ ∧ (q i).w.valid φ)
    (c : Split F) (hc : ∀ i, chord (splitVal φ (q i)) c = 1)
    (hinj : Function.Injective (fun i => (q i).z.val φ)) :
    (decode q).z.valid φ ∧ (decode q).w.valid φ ∧ splitVal φ (decode q) = c := by
  have hco (j : Key) : (coords q j).valid φ := by rcases j with ⟨i,_|_⟩; exacts [(hq i).1,(hq i).2]
  have he : (fun j => (coords q j).val φ) = coords (fun i => splitVal φ (q i)) := by funext ⟨i,b⟩; cases b <;> rfl
  have ht (f : Form) := f.interprets φ hco
  simp only [he] at ht
  obtain ⟨hd,hz,hw⟩ := cramer (fun i => splitVal φ (q i)) c hc hinj
  have hd' : (det.lift (coords q)).val φ ≠ 0 := (ht det).2 ▸ hd
  have h1 := div_good (ht nz).1 (ht det).1 hd'; have h2 := div_good (ht nw).1 (ht det).1 hd'
  refine ⟨h1.1,h2.1,?_⟩; cases c; dsimp only [decode,splitVal]
  rw [h1.2,h2.2,(ht nz).2,(ht nw).2,(ht det).2,hz,hw]

theorem decoder_cost [Fintype σ] (q : Fin 3 → Split (Expr (MvPolynomial σ R))) (D : ℕ)
    (hq : ∀ i, cost (q i).z ≤ D ∧ cost (q i).w ≤ D) :
    cost (decode q).z ≤ 80*D ∧ cost (decode q).w ≤ 80*D := by
  have hco (j : Key) : cost (coords q j) ≤ D := by rcases j with ⟨i,_|_⟩; exacts [(hq i).1,(hq i).2]
  have hd := det.cost_lift D hco; have hz := nz.cost_lift D hco; have hw := nw.cost_lift D hco
  change cost (det.lift _) ≤ 32*D at hd
  change cost (nz.lift _) ≤ 48*D at hz
  change cost (nw.lift _) ≤ 48*D at hw
  exact ⟨(div_cost (nz.lift _) (det.lift _)).trans (by omega),(div_cost (nw.lift _) (det.lift _)).trans (by omega)⟩

end
end Erdos104.CenterDecoder
