import Submission.Proof.PacketBlockVisits

/-! # Blocking two finite planar lists against independent pivot tests

`blocking` chooses the two assignments *before* quantifying over the relation.
A projected sign presentation in `v` real coordinates is permitted; atom
coefficients and the Boolean function of the signs are unrestricted. The
bound uses the sum of the atom degrees, at most `B²` for `B` degree-`B` tests.
Only the two endpoint fibers (not any quantified witnesses) must be finite.

Write `t=r^m`; for fixed depth `m` there are `O_m(t²)` blocks in a role,
capacity `L` for `N ≤ L t²`, and `O_{v,m}((1+B)^C t^(2+(v+2)/m))`
visits. `visits_le` gives the integer-power version with explicit constants.
-/
namespace PacketBlock
noncomputable section
open Finset MvPolynomial
open scoped Classical

structure Presentation (v : Type*) (V : Plane → Plane → Prop) where
  left : Fin 2 → v
  right : Fin 2 → v
  atoms : Finset (Pol v)
  accepts : Pt v → Prop
  reads : stable atoms accepts
  projects : ∀ x y, V x y ↔ ∃ z, accepts z ∧ view left z=x ∧ view right z=y

def BothFinite (V : Plane → Plane → Prop) := (∀ x, {y | V x y}.Finite) ∧ (∀ y, {x | V x y}.Finite)

variable {v I : Type*} [Fintype v] {L r m : ℕ} {P Q : Finset Plane} {V : Plane → Plane → Prop}

theorem measured_visits (T : Tree r L m P) (U : Tree r L m Q) (h : Presentation v V)
    (hf : BothFinite V) (hr : 0 < r) (S : Finset I) (x y : I → Plane)
    (hs : ∀ i ∈ S, V (x i) (y i) ∧ x i ∈ P ∧ y i ∈ Q) :
    (S.image fun i => (T.addr (x i),U.addr (y i))).card ≤ visits (Fintype.card v) (TestCost h.atoms) r m := by
  let Z : Set (Pt v) := {z | h.accepts z ∧ view h.left z ∈ P ∧ view h.right z ∈ Q}
  let key (z : Pt v) := (T.addr (view h.left z),U.addr (view h.right z))
  have sur : Z.SurjOn key (S.image fun i => (T.addr (x i),U.addr (y i))) := by
    rintro _ hmem; obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    obtain ⟨hv,hx,hy⟩ := hs i hi; obtain ⟨z,hz,hl,hr⟩ := (h.projects ..).mp hv
    exact ⟨z,⟨hz,hl ▸ hx,hr ▸ hy⟩,by simp [key,hl,hr]⟩
  obtain ⟨F,hF,hi,eq⟩ := exists_subset_injOn_image_eq_of_surjOn Z _ sur
  rw [← eq,card_image_of_injOn hi]
  apply tree_visits h.atoms h.accepts h.reads h.left h.right _ _ hr m T U F (fun z hz => hF hz) hi
  · intro X; apply (hf.1 X).subset; rintro _ ⟨z,⟨hz,hl⟩,rfl⟩; exact (h.projects ..).mpr ⟨_,hz,hl,rfl⟩
  · intro Y; apply (hf.2 Y).subset; rintro _ ⟨z,⟨hz,hr⟩,rfl⟩; exact (h.projects ..).mpr ⟨_,hz,rfl,hr⟩

/-- The common, balanced partition is independent even of the format budget. -/
theorem blocking (P Q : Finset Plane) (hL : 0 < L) (hr : 0 < r) (m : ℕ)
    (hP : P.card ≤ L*(r^2)^m) (hQ : Q.card ≤ L*(r^2)^m) :
    ∃ l g : Plane → Addr r m, Fintype.card (Addr r m) ≤ (5*r^2)^m ∧
      (∀ i, (P.filter (fun x => l x=i)).card ≤ L) ∧ (∀ i, (Q.filter (fun y => g y=i)).card ≤ L) ∧
      ∀ (V : Plane → Plane → Prop) (h : Presentation v V), BothFinite V →
        (((P ×ˢ Q).filter (fun z => V z.1 z.2)).image (fun z => (l z.1,g z.2))).card ≤
          visits (Fintype.card v) (TestCost h.atoms) r m := by
  obtain ⟨T⟩ := tree_exists hr hL m P hP; obtain ⟨U⟩ := tree_exists hr hL m Q hQ
  refine ⟨T.addr,U.addr,addr_card hr m,T.cap,U.cap,fun V h hf => measured_visits T U h hf hr _ Prod.fst Prod.snd ?_⟩
  intro z hz; exact ⟨(mem_filter.mp hz).2,mem_product.mp (mem_filter.mp hz).1⟩

/-- The extra `r^(k+2)` is paid just once at any fixed depth. The remaining
factors are polynomial in the test budget, with exponent depending on `m,k`. -/
theorem visits_le (k B r m : ℕ) (hr : 0 < r) :
    visits k B r m ≤ price k B * 17^(k+2) * (8192*price k B)^m * r^(2*m+(k+2)) := by
  have h : B+16*r+1 ≤ (B+1)*(17*r) := by nlinarith only [Nat.mul_le_mul_left B hr,hr]
  have h' : price k (B+16*r) ≤ price k B * (17*r)^(k+2) := by
    unfold price; rw [← mul_pow,mul_assoc (100*(k+2)*(k+2))]; exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
  unfold visits; apply (Nat.mul_le_mul_right _ h').trans_eq
  rw [mul_pow,mul_pow,pow_add,← pow_mul]; ring

omit [Fintype v] in
/-- Convert the usual number-of-tests and individual-degree budget to total cost. -/
theorem format_cost_le (S : Finset (Pol v)) {b : ℕ} (hS : S.card ≤ b) (hd : ∀ p ∈ S, p.totalDegree ≤ b) :
    TestCost S ≤ b^2 := by
  calc
    _ ≤ ∑ _ ∈ S, b := sum_le_sum hd
    _ = S.card*b := by simp
    _ ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hS

/-- A concrete unquantified presentation, allowing an arbitrary Boolean
combination of three-way signs at no cost for the choice of truth function. -/
def qf (S : Finset (Pol (Fin 2 ⊕ Fin 2))) (F : (S → Bool × Bool) → Prop) (x y : Plane) : Prop :=
  F (fun p => (decide (eval (join x y) p.val = 0),decide (0 < eval (join x y) p.val)))

def qfPresentation (S : Finset (Pol (Fin 2 ⊕ Fin 2))) (F : (S → Bool × Bool) → Prop) :
    Presentation (Fin 2 ⊕ Fin 2) (qf S F) where
  left := Sum.inl
  right := Sum.inr
  atoms := S
  accepts z := F (fun p => (decide (eval z p.val=0),decide (0 < eval z p.val)))
  reads z y hz he := by
    apply Eq.mp _ hz; apply congrArg F; funext p
    exact Prod.ext (decide_eq_decide.mpr (he p p.property).1) (decide_eq_decide.mpr (he p p.property).2)
  projects x y := by
    constructor
    · intro h; exact ⟨join x y,h,rfl,rfl⟩
    · rintro ⟨z,h,hl,hr⟩; have he : join x y=z := by rw [← hl,← hr]; funext j; cases j <;> rfl
      simpa only [qf,he] using h

/-- Choose a dyadic root without any asymptotic rounding convention. -/
theorem dyadic_root {n H : ℕ} (hn : 0 < n) (hH : 0 < H) :
    ∃ r > 0, n ≤ r^H ∧ r^H ≤ 2^H*n := by
  let j := Nat.clog (2^H) n
  have hb : 1 < 2^H := Nat.one_lt_pow hH.ne' (by decide)
  refine ⟨2^j,by positivity,by rw [← pow_mul,mul_comm,pow_mul]; exact Nat.le_pow_clog hb n,?_⟩
  rw [← pow_mul,mul_comm,pow_mul]
  cases h : j with
  | zero => simp only [pow_zero]; exact Nat.mul_pos (by positivity) hn
  | succ t =>
    have h' : t < Nat.clog (2^H) n := by change t < j; omega
    exact (pow_succ ..).le.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_lt_of_lt_clog h').le)

/-- Integer form at any prescribed scale `t`, not only exact `m`th powers.
The right hand side after taking an `m`th root is `O_{v,m}(B^C t^(2+(v+2)/m))`.
Wall blocks are already included in both the occupancy and visit bounds. -/
theorem blocking_scale (P Q : Finset Plane) {t L m : ℕ} (ht : 0 < t) (hL : 0 < L) (hm : 0 < m)
    (hp : P.card ≤ L*t^2) (hq : Q.card ≤ L*t^2) :
    ∃ r > 0, ∃ l g : Plane → Addr r m, Fintype.card (Addr r m) ≤ 20^m*t^2 ∧
      (∀ i, (P.filter (fun x => l x=i)).card ≤ L) ∧ (∀ i, (Q.filter (fun y => g y=i)).card ≤ L) ∧
      ∀ (V : Plane → Plane → Prop) (h : Presentation v V), BothFinite V →
        let k := Fintype.card v
        let B := TestCost h.atoms
        (((P ×ˢ Q).filter (fun z => V z.1 z.2)).image (fun z => (l z.1,g z.2))).card^m ≤
          (price k B*17^(k+2)*(8192*price k B)^m)^m*(2^m*t)^(2*m+(k+2)) := by
  obtain ⟨r,hr,ht₁,ht₂⟩ := dyadic_root ht hm
  have he : (r^2)^m=(r^m)^2 := by rw [← pow_mul,← pow_mul,mul_comm]
  have cap := Nat.mul_le_mul_left L ((Nat.pow_le_pow_left ht₁ 2).trans_eq he.symm)
  obtain ⟨l,g,ha,hl,hg,h⟩ := blocking (v := v) P Q hL hr m (hp.trans cap) (hq.trans cap)
  refine ⟨r,hr,l,g,ha.trans ?_,hl,hg,fun V rep hf => ?_⟩
  · rw [mul_pow,he]; apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht₂ 2)).trans_eq
    rw [mul_pow,← mul_assoc,← pow_mul, mul_comm m 2,pow_mul,← mul_pow]; rfl
  · have hv := (h V rep hf).trans (visits_le _ _ _ _ hr)
    apply (Nat.pow_le_pow_left hv m).trans
    rw [mul_pow,← pow_mul (r) _ m,mul_comm _ m,pow_mul]; gcongr

end
end PacketBlock
