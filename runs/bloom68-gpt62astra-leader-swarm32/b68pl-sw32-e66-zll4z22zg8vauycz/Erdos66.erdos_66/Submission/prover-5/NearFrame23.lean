import FormalConjecturesUtil

/-! # Reassembling a representation through a common mixed-radix wall
Here `R` is the product of radices below the common window, `C` the product in
that window. A key of the earlier stage fixes the high quotient at `R*C`; a key
of the later stage fixes the low residue modulo `R`. For these fixed values the
remaining outer components of both summands are determined, up to the one
outgoing carry bit at the top of the common window. -/
namespace Erdos66.NearFrame
open Finset
open scoped Classical
noncomputable section

/-- Integral three-digit assembly, inner period C and lower radix R. -/
def assemble (R C lo x hi : ℕ) : ℕ := lo+R*(x+C*hi)
def mid (R C a : ℕ) := a / R % C
def top (R C a : ℕ) := a / R / C

theorem top_eq_quot (R C a : ℕ) : top R C a = a / (R*C) := Nat.div_div_eq_div_mul ..

theorem assemble_digits (R C a : ℕ) : assemble R C (a%R) (mid R C a) (top R C a) = a := by
  simp [assemble,mid,top,Nat.mod_add_div]

theorem digits_assemble {R C A X : ℕ} (hA : A<R) (hX : X<C) (H : ℕ) :
    assemble R C A X H % R = A ∧ mid R C (assemble R C A X H) = X ∧
    top R C (assemble R C A X H) = H := by
  have hR : 0<R := by omega
  have hC : 0<C := by omega
  simp [assemble,mid,top,Nat.add_mul_div_left _ _ hR,Nat.add_mul_div_left _ _ hC,
        Nat.mod_eq_of_lt hA,Nat.div_eq_of_lt hA,Nat.mod_eq_of_lt hX,Nat.div_eq_of_lt hX]

/-- Complement of a fixed low residue. -/
def lower (R b t : ℕ) := if t<b then t+R-b else t-b
/-- Carry into the common window. -/
def into (b t : ℕ) : ℕ := if t<b then 1 else 0

theorem into_le_one (b t : ℕ) : into b t ≤ 1 := by unfold into; split <;> omega

theorem lower_lt {R b t : ℕ} (hb : b<R) (ht : t<R) : lower R b t < R := by
  unfold lower; split <;> omega

theorem lower_add {R b t : ℕ} (hb : b<R) : lower R b t + b = t+R*into b t := by
  unfold lower into; split <;> simp_all; omega

private theorem add_split {R n a b : ℕ} (hR : 0<R) (h : a+b=n) :
    a%R = lower R (b%R) (n%R) ∧ n/R = a/R+b/R+into (b%R) (n%R) := by
  have h₁ := Nat.mod_lt a hR
  have h₂ := Nat.mod_lt b hR
  have h₃ := Nat.mod_lt n hR
  have he : (a%R+b%R)%R=n%R := by rw [← Nat.add_mod,h]
  have hd : n/R=a/R+b/R+(if R≤a%R+b%R then 1 else 0) := h ▸ Nat.add_div hR
  unfold lower into
  by_cases h₄ : a%R+b%R<R
  · rw [Nat.mod_eq_of_lt h₄] at he
    have h₅ : ¬n%R<b%R := by omega
    simp only [if_neg h₅]; rw [if_neg (by omega : ¬R≤a%R+b%R)] at hd; omega
  · rw [Nat.mod_eq_sub_mod (by omega : R≤a%R+b%R), Nat.mod_eq_of_lt (by omega)] at he
    have h₅ : n%R<b%R := by omega
    simp only [if_pos h₅]; rw [if_pos (by omega : R≤a%R+b%R)] at hd; omega

private theorem divmod_add_with_carry {C : ℕ} (hc : 0<C) (x y d : ℕ) :
    (x+y+d)%C = (x%C+y%C+d)%C ∧
    (x+y+d)/C = x/C+y/C+((x%C+y%C+d)/C) := by
  have h : x+y+d = (x%C+y%C+d) + C*(x/C+y/C) := by
    nlinarith [Nat.mod_add_div x C,Nat.mod_add_div y C]
  rw [h]
  constructor
  · simp
  · rw [Nat.add_mul_div_left _ _ hc]; omega

theorem split_sum {R C n a b : ℕ} (hR : 0<R) (hC : 0<C) (h : a+b=n) :
    ∃ c : Fin 2,
      a%R = lower R (b%R) (n%R) ∧
      mid R C a + mid R C b + into (b%R) (n%R) = mid R C n + C*c.val ∧
      top R C a + top R C b + c.val = top R C n := by
  obtain ⟨ha,hd⟩ := add_split hR h
  let d := into (b%R) (n%R)
  let q := mid R C a + mid R C b + d
  have hp : q/C<2 := by
    apply (Nat.div_lt_iff_lt_mul hC).mpr
    unfold q mid
    have := into_le_one (b%R) (n%R)
    have := Nat.mod_lt (a/R) hC
    have := Nat.mod_lt (b/R) hC
    dsimp [d]; omega
  obtain ⟨hm,ht⟩ := divmod_add_with_carry hC (a/R) (b/R) d
  change n/R=a/R+b/R+d at hd
  refine ⟨⟨q/C,hp⟩,ha,?_,?_⟩
  · change q = n/R%C+C*(q/C)
    rw [hd,hm]; exact (Nat.mod_add_div q _).symm
  · change (a / R / C + b / R / C) + q / C = n / R / C
    rw [hd,ht]; rfl

/-- Recombine three exact digit equations. -/
private theorem combine {R C lo lo' w a b x c e A B Q : ℕ}
    (h₀ : lo+lo' = w+R*c) (h₁ : a+b+c=x+C*e) (h₂ : A+B+e=Q) :
    assemble R C lo a A + assemble R C lo' b B = assemble R C w x Q := by
  calc
    _ = (lo+lo')+R*((a+b)+C*(A+B)) := by unfold assemble; ring
    _ = w+R*((a+b+c)+C*(A+B)) := by rw [h₀]; ring
    _ = w+R*(x+C*(A+B+e)) := by rw [h₁]; ring
    _ = _ := by rw [h₂]; rfl

/-- Common pairs of middle digits in a prescribed carry channel. -/
def middlePairs (C x cin cout : ℕ) (P : ℕ → ℕ → Prop) : Finset (Fin C × Fin C) :=
  univ.filter fun e ↦ e.1.val + e.2.val + cin = x+C*cout ∧ P e.1.val e.2.val

/-- An earlier high key and a later low key leave exactly the framed pairs. -/
def framePairs (R C n A B : ℕ) (P : ℕ → ℕ → Prop) : Finset (ℕ×ℕ) :=
  (antidiagonal n).filter fun a ↦ top R C a.1 = A ∧ a.2 % R = B ∧ P a.1 a.2

/-- Exact edge-cardinality transfer to a sum over the two middle carry channels.
The middle predicate here can test the *actual reconstructed* outer integers; applying to
`Model.edges` only requires a deterministic factorization of that predicate by digits. -/
theorem card_framePairs {R C : ℕ} (hR : 0<R) (hC : 0<C) (n A B : ℕ) (hB : B<R)
    (P : ℕ → ℕ → Prop) :
    (framePairs R C n A B P).card =
    ∑ c : Fin 2, if A+c.val ≤ top R C n then
      (middlePairs C (mid R C n) (into B (n%R)) c.val (fun x y ↦
        P (assemble R C (lower R B (n%R)) x A)
          (assemble R C B y (top R C n-A-c.val)))).card else 0 := by
  classical
  let lo := lower R B (n%R)
  let hi (c : Fin 2) := top R C n-A-c.val
  let a (x : Fin C) := assemble R C lo x.val A
  let b (c : Fin 2) (y : Fin C) := assemble R C B y.val (hi c)
  let T (c : Fin 2) := middlePairs C (mid R C n) (into B (n%R)) c.val
    (fun x y ↦ P (assemble R C lo x A) (assemble R C B y (hi c)))
  let I := univ.filter (fun c : Fin 2 ↦ A+c.val ≤ top R C n)
  have hdA (x : Fin C) := digits_assemble (lower_lt hB (Nat.mod_lt n hR)) x.isLt A
  have hdB (c : Fin 2) (y : Fin C) := digits_assemble hB y.isLt (hi c)
  change (framePairs R C n A B P).card = ∑ c : Fin 2, if A+c.val ≤ top R C n then (T c).card else 0
  rw [← sum_filter]
  change (framePairs R C n A B P).card = ∑ c ∈ I, (T c).card
  rw [←card_sigma]
  symm
  apply card_bij (fun (t : (c : Fin 2) × Fin C × Fin C) _ ↦ (a t.2.1,b t.1 t.2.2))
  · rintro ⟨c,x,y⟩ hh
    obtain ⟨hc,hxy⟩ := mem_sigma.mp hh
    have hct : A+c.val ≤ top R C n := (mem_filter.mp hc).2
    obtain ⟨he,hP⟩ := (mem_filter.mp hxy).2
    have hS := combine (lower_add (t:=n%R) hB) he
      (show A+hi c+c.val=top R C n by dsimp [hi]; omega)
    rw [assemble_digits] at hS
    exact mem_filter.mpr ⟨by simpa [a,b,lo] using hS, (hdA _).2.2,(hdB _ _).1,hP⟩
  · rintro ⟨c,x,y⟩ hc ⟨d,z,w⟩ hd hx
    have Hx : x.val = z.val := by
      calc _ = mid R C (a x) := (hdA _).2.1.symm
           _ = mid R C (a z) := congrArg _ (Prod.mk.inj hx).1
           _ = _ := (hdA _).2.1
    have Hh := congrArg (top R C) (Prod.mk.inj hx).2
    change top R C (b c y) = top R C (b d w) at Hh
    have Hz : hi c = hi d := (hdB c y).2.2.symm.trans (Hh.trans (hdB d w).2.2)
    have hct : A+c.val ≤ top R C n := (mem_filter.mp (mem_sigma.mp hc).1).2
    have hdt : A+d.val ≤ top R C n := (mem_filter.mp (mem_sigma.mp hd).1).2
    have Hc : c=d := Fin.ext (by dsimp [hi] at Hz; omega)
    obtain rfl := Hc
    have Hy : y.val = w.val := by
      calc _ = mid R C (b c y) := (hdB _ _).2.1.symm
           _ = mid R C (b c w) := congrArg _ (Prod.mk.inj hx).2
           _ = _ := (hdB _ _).2.1
    rw [Fin.ext Hx,Fin.ext Hy]
  · rintro ⟨u,v⟩ hv
    obtain ⟨hs,hA,hB',hP⟩ := mem_filter.mp hv
    obtain ⟨c,hl,hm,hh⟩ := split_sum hR hC (show u+v=n by simpa using hs)
    simp only [hA,hB'] at hl hm hh
    let x : Fin C := ⟨mid R C u,Nat.mod_lt _ hC⟩
    let y : Fin C := ⟨mid R C v,Nat.mod_lt _ hC⟩
    have hu : a x = u := by change assemble R C (lower R B (n%R)) (mid R C u) A = u; rw [←hl,←hA,assemble_digits]
    have hv' : b c y = v := by
      have hhi : hi c = top R C v := by dsimp [hi]; omega
      change assemble R C B (mid R C v) (hi c) = v
      rw [←hB',hhi,assemble_digits]
    refine ⟨⟨c,x,y⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,show A+c.val ≤ top R C n by omega⟩,?_⟩, Prod.ext hu hv'⟩
    exact mem_filter.mpr ⟨mem_univ _,hm,show P (a x) (b c y) from (hu.symm ▸ hv'.symm ▸ hP)⟩

end
end Erdos66.NearFrame
