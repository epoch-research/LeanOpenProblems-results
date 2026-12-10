import FormalConjecturesUtil

/-! Polynomial recovery of a site from three pairs of unit-circle witnesses.
Both split coordinates of a uniquely visible site are given by ratios of fixed
integer polynomials in the twelve scalar coordinates of its six peers. -/

namespace Erdos104.ThreePairPoly

noncomputable section
open MvPolynomial Finset

section Trace
variable {I R S : Type*} [CommRing R] [CommRing S]

/-- Change the signs in selected coordinates. -/
def signed (s : I → Bool) (x : I → R) (i : I) : R := if s i then -(x i) else x i

def pos (I : Type*) : I → Bool := fun _ => false

@[simp] theorem signed_pos (x : I → R) : signed (pos I) x = x := by
  funext i; simp [signed,pos]

@[simp] theorem signed_signed (s : I → Bool) (x : I → R) : signed s (signed s x) = x := by
  funext i; simp [signed]; split_ifs <;> simp

/-- Sum of the two conjugate powers of a root of `t²=d`. -/
def pairPower (d : R) (n : ℕ) : R := if n % 2 = 0 then 2*d^(n/2) else 0

private theorem pairPower_eq (x d : R) (hx : x^2 = d) (n : ℕ) :
    pairPower d n = ∑ b : Bool, (if b then -x else x)^n := by
  rw [Fintype.sum_bool]
  by_cases hn : n % 2 = 0
  · have h : n = 2 * (n/2) := by omega
    simp only [pairPower,if_pos hn, Bool.false_eq_true, if_false, if_true]
    conv_rhs => rw [h, pow_mul, pow_mul, neg_sq, hx]
    ring
  · have h : n = 2 * (n/2) + 1 := by omega
    simp only [pairPower,if_neg hn, Bool.false_eq_true, if_false, if_true]
    conv_rhs => rw [h, pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
    ring

/-- The sum of all evaluations on the sign cube, formed without adjoining any
roots. The coordinates of `d` stand for squares of these roots. -/
def signTrace [Fintype I] (d : I → R) (p : MvPolynomial I R) : R :=
  ∑ e ∈ p.support, p.coeff e * ∏ i, pairPower (d i) (e i)

theorem map_signTrace [Fintype I] [DecidableEq I] (φ : R →+* S) (d : I → R) (x : I → S)
    (hx : ∀ i, x i ^ 2 = φ (d i)) (p : MvPolynomial I R) :
    φ (signTrace d p) = ∑ s : I → Bool, eval₂ φ (signed s x) p := by
  classical
  simp only [signTrace, map_sum, map_mul, map_prod, eval₂_eq']
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [signed]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun (i : I) (b : Bool) => (if b then -(x i) else x i) ^ e i)]
  congr 1
  apply prod_congr rfl
  intro i _
  have h : φ (pairPower (d i) (e i)) = pairPower (φ (d i)) (e i) := by
    simp [pairPower, apply_ite φ, map_ofNat]
  simpa [signed] using h.trans (pairPower_eq _ _ (hx i) (e i))

end Trace

section Geometry
variable {R S : Type*} [CommRing R] [CommRing S]

structure Pt (R : Type*) where
  z : R
  w : R

structure Peers (R : Type*) where
  j : Pt R
  k : Pt R

def Pt.map (φ : R →+* S) (p : Pt R) : Pt S := ⟨φ p.z, φ p.w⟩
def Peers.map (φ : R →+* S) (a : Peers R) : Peers S := ⟨a.j.map φ, a.k.map φ⟩

/-- Split-coordinate unit-circle incidence. -/
def hit (c p : Pt R) : Prop := (c.z-p.z)*(c.w-p.w) = 1

def Peers.dz (a : Peers R) := a.k.z - a.j.z
def Peers.dw (a : Peers R) := a.k.w - a.j.w
def Peers.D (a : Peers R) := a.dz * a.dw
def Peers.scale (a : Peers R) := 2*a.D
def Peers.disc (a : Peers R) := a.D*(a.D-4)

/-- The parameter for one of the conjugate centers. It is only used in
proofs of evaluation identities, not in the output polynomials. -/
def Peers.root (a : Peers R) (q : Pt R) := (2*q.z - a.k.z - a.j.z)*a.dw

def Peers.sz (a : Peers R) (r : R) := a.D * (a.k.z + a.j.z) + r*a.dz
def Peers.sw (a : Peers R) (r : R) := a.D * (a.k.w + a.j.w) - r*a.dw

theorem Peers.scaled_true (a : Peers R) (q : Pt R) (hj : hit q a.j) (hk : hit q a.k) :
    (a.root q)^2 = a.disc ∧ a.sz (a.root q) = a.scale*q.z ∧ a.sw (a.root q) = a.scale*q.w := by
  simp only [hit] at hj hk
  dsimp [root,disc,sz,sw,scale,D,dz,dw]
  refine ⟨?_, by ring, ?_⟩
  · linear_combination 4*(a.k.w-a.j.w)*(q.z-a.j.z)*(hj-hk) -
      4*(a.k.z-a.j.z)*(a.k.w-a.j.w)*hj
  · linear_combination -2*(a.k.w-a.j.w)*(hj-hk)

/-- The other root corresponds to reflection in the pair midpoint. -/
def Peers.reflect (a : Peers R) (q : Pt R) : Pt R :=
  ⟨a.k.z+a.j.z-q.z, a.k.w+a.j.w-q.w⟩

theorem Peers.scaled_other (a : Peers R) (q : Pt R) (hj : hit q a.j) (hk : hit q a.k) :
    a.sz (-(a.root q)) = a.scale*(a.reflect q).z ∧
      a.sw (-(a.root q)) = a.scale*(a.reflect q).w := by
  obtain ⟨_, hz, hw⟩ := a.scaled_true q hj hk
  dsimp [sz,sw,scale,reflect] at hz hw ⊢
  exact ⟨by linear_combination -hz, by linear_combination -hw⟩

/-- Homogeneous center coordinates, with a common scale `h`. -/
structure Frame (R : Type*) where
  h : R
  z : Fin 3 → R
  w : Fin 3 → R

namespace Frame
variable (F : Frame R)
def a (i : Fin 3) := F.z i - F.z 0
def b (i : Fin 3) := F.w i - F.w 0
def det := F.b 1*F.a 2 - F.b 2*F.a 1
def A := F.a 1 * F.a 2 * (F.b 1 - F.b 2)
def B := F.b 1 * F.b 2 * (F.a 2 - F.a 1)
def score := F.A*F.B - (F.h*F.det)^2
def zNum := F.A + F.z 0*F.det
def wNum := F.B + F.w 0*F.det

theorem numbers (Z W : R) (h : ∀ i, (Z-F.z i)*(W-F.w i) = F.h ^ 2) :
    F.zNum = Z*F.det ∧ F.wNum = W*F.det ∧ F.score = 0 := by
  have hl (i : Fin 3) : F.b i*(Z-F.z 0) + F.a i*(W-F.w 0) = F.a i*F.b i := by
    dsimp [a,b]
    linear_combination h 0 - h i
  have hz : F.A = (Z - F.z 0)*F.det := by
    dsimp [A,det]; linear_combination F.a 1 * hl 2 - F.a 2 * hl 1
  have hw : F.B = (W - F.w 0)*F.det := by
    dsimp [B,det]; linear_combination F.b 2 * hl 1 - F.b 1 * hl 2
  simp only [zNum, wNum, score, hz, hw]
  exact ⟨by ring, by ring, by linear_combination F.det ^ 2 * h 0⟩

variable {K : Type*} [Field K] (G : Frame K)

theorem det_ne (hz : G.z.Injective) (hw : G.w.Injective) (hs : G.score = 0) : G.det ≠ 0 := by
  intro he
  have hA : G.A ≠ 0 := by
    simp only [A,a,b, sub_sub_sub_cancel_right]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hz.ne (by decide)))
      (sub_ne_zero.mpr (hz.ne (by decide)))) (sub_ne_zero.mpr (hw.ne (by decide)))
  have hB : G.B ≠ 0 := by
    simp only [B,a,b, sub_sub_sub_cancel_right]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hw.ne (by decide)))
      (sub_ne_zero.mpr (hw.ne (by decide)))) (sub_ne_zero.mpr (hz.ne (by decide)))
  exact (mul_ne_zero hA hB) (by simpa [score,he] using hs)

/-- With pairwise separately distinct center coordinates, even a collinear
triple gives no extraneous zero of the circumradius test. -/
theorem exists_hit (hz : G.z.Injective) (hw : G.w.Injective) (hs : G.score = 0) :
    ∃ Z W : K, ∀ i, (Z-G.z i)*(W-G.w i) = G.h^2 := by
  have he := G.det_ne hz hw hs
  refine ⟨G.zNum/G.det, G.wNum/G.det, fun i => ?_⟩
  field_simp [he]
  dsimp [zNum,wNum,score] at *
  have E (j : Fin 3) : G.b j*G.A + G.a j*G.B = G.det*G.a j*G.b j := by
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj with rfl|rfl|rfl <;> dsimp [A,B,det,a,b] <;> ring
  dsimp only [a,b] at E
  linear_combination hs - G.det * E i

end Frame

def frame (P : Fin 3 → Peers R) (x : Fin 3 → R) : Frame R where
  h := ∏ i, (P i).scale
  z i := (∏ j ∈ univ.erase i, (P j).scale) * (P i).sz (x i)
  w i := (∏ j ∈ univ.erase i, (P j).scale) * (P i).sw (x i)

def corner (P : Fin 3 → Peers R) (q : Fin 3 → Pt R) (s : Fin 3 → Bool) (i : Fin 3) : Pt R :=
  if s i then (P i).reflect (q i) else q i

@[simp] theorem corner_pos (P : Fin 3 → Peers R) (q : Fin 3 → Pt R) : corner P q (pos _) = q := by
  funext i; simp [corner,pos]

/-- The signed radical parameters of a given solution enumerate the eight
actual/reflected triples at the same common homogeneous scale. -/
theorem signed_frame (P : Fin 3 → Peers R) (q : Fin 3 → Pt R)
    (hj : ∀ i, hit (q i) (P i).j) (hk : ∀ i, hit (q i) (P i).k) (s : Fin 3 → Bool) :
    let x := fun i => (P i).root (q i)
    let F := frame P (signed s x)
    (∀ i, F.z i = F.h * (corner P q s i).z) ∧ (∀ i, F.w i = F.h * (corner P q s i).w) := by
  dsimp only
  have aux (i : Fin 3) :
      (P i).sz (signed s (fun j => (P j).root (q j)) i) = (P i).scale * (corner P q s i).z ∧
      (P i).sw (signed s (fun j => (P j).root (q j)) i) = (P i).scale * (corner P q s i).w := by
    cases h : s i <;> simp only [signed,corner,h, Bool.false_eq_true, if_false, if_true]
    · exact ((P i).scaled_true (q i) (hj i) (hk i)).2
    · exact (P i).scaled_other (q i) (hj i) (hk i)
  constructor <;> intro i <;> dsimp only [frame]
  · rw [(aux i).1, ← mul_assoc, prod_erase_mul _ _ (mem_univ i)]
  · rw [(aux i).2, ← mul_assoc, prod_erase_mul _ _ (mem_univ i)]

inductive Part where
  | z | w | den
  deriving DecidableEq

def Frame.out (v : Part) (F : Frame R) :=
  match v with
  | .z => F.zNum
  | .w => F.wNum
  | .den => F.h*F.det

def Frame.map (φ : R →+* S) (F : Frame R) : Frame S := ⟨φ F.h, φ ∘ F.z, φ ∘ F.w⟩

@[simp] theorem Frame.map_out (φ : R →+* S) (v : Part) (F : Frame R) :
    φ (F.out v) = (F.map φ).out v := by
  cases v <;> simp only [out,zNum,wNum,A,B,det,a,b,map,Function.comp_apply,map_add,map_sub,map_mul]

@[simp] theorem Frame.map_score (φ : R →+* S) (F : Frame R) : φ F.score = (F.map φ).score := by
  simp only [score,A,B,det,a,b,map,Function.comp_apply,map_pow,map_mul,map_sub]

@[simp] theorem map_frame (φ : R →+* S) (P : Fin 3 → Peers R) (x : Fin 3 → R) :
    (frame P x).map φ = frame (fun i => (P i).map φ) (φ ∘ x) := by
  simp only [Frame.map, frame, Peers.map, Pt.map, Peers.scale,Peers.D,Peers.dz,Peers.dw,
    Peers.sz,Peers.sw,Function.comp_def, map_prod,map_sub,map_add,map_mul,map_ofNat]

@[simp] theorem map_disc (φ : R →+* S) (P : Peers R) : φ P.disc = (P.map φ).disc := by
  simp only [Peers.map,Pt.map,Peers.disc,Peers.D,Peers.dz,Peers.dw,map_mul,map_sub,map_ofNat]

@[simp] theorem map_signed (φ : R →+* S) (s : Fin 3 → Bool) (x : Fin 3 → R) :
    φ ∘ signed s x = signed s (φ ∘ x) := by
  funext i; simp [signed,apply_ite φ]

/-- Every signed candidate contributes its output weighted by all seven
*other* scores. This candidate is the one with positive sign in `x`. -/
def weight (P : Fin 3 → Peers R) (x : Fin 3 → R) :=
  ∏ t ∈ univ.erase (pos (Fin 3)), (frame P (signed t x)).score

def gate (P : Fin 3 → Peers R) (x : Fin 3 → R) (v : Part) :=
  (frame P x).out v * weight P x

theorem map_gate (φ : R →+* S) (P : Fin 3 → Peers R) (x : Fin 3 → R) (v : Part) :
    φ (gate P x v) = gate (fun i => (P i).map φ) (φ ∘ x) v := by
  simp only [gate,weight,map_mul,map_prod,Frame.map_out,Frame.map_score,map_frame,map_signed]

/-- Row, endpoint bit, split-coordinate bit. -/
abbrev Key := Fin 3 × Bool × Bool
abbrev Poly := MvPolynomial Key ℤ

def vars (i : Fin 3) : Peers Poly :=
  ⟨⟨X (i,false,false), X (i,false,true)⟩, ⟨X (i,true,false), X (i,true,true)⟩⟩

def coords (P : Fin 3 → Peers R) : Key → R
  | (i,false,false) => (P i).j.z
  | (i,false,true) => (P i).j.w
  | (i,true,false) => (P i).k.z
  | (i,true,true) => (P i).k.w

/-- Specialize universal coefficients at concrete peers. -/
def fill (P : Fin 3 → Peers R) : Poly →+* R := eval₂Hom (Int.castRingHom R) (coords P)

@[simp] theorem map_vars (P : Fin 3 → Peers R) (i : Fin 3) : (vars i).map (fill P) = P i := by
  simp [vars,fill,coords,Peers.map,Pt.map]

/-- Three universal integer polynomials. No root or division occurs in their
coefficients. In particular their degree, support, and arity are independent
of both the configuration and the specialization field. -/
def polys (v : Part) : Poly := signTrace (fun i => (vars i).disc)
  (gate (fun i => (vars i).map (C : Poly →+* MvPolynomial (Fin 3) Poly)) X v)

theorem polys_as_sum (P : Fin 3 → Peers R) (x : Fin 3 → R)
    (hx : ∀ i, x i ^ 2 = (P i).disc) (v : Part) :
    fill P (polys v) = ∑ s, gate P (signed s x) v := by
  unfold polys
  rw [map_signTrace (fill P) _ x (fun i => (hx i).trans (by simp))]
  apply sum_congr rfl
  intro s _
  let φ := eval₂Hom (fill P) (signed s x)
  change φ _ = _
  rw [map_gate]
  have hP (i : Fin 3) : ((vars i).map (C : Poly →+* MvPolynomial (Fin 3) Poly)).map φ = P i := by
    rw [← map_vars P i]
    simp only [Peers.map,Pt.map,φ,eval₂Hom_C]
  have hX : φ ∘ X = signed s x := by funext i; exact eval₂_X _ _ _
  simp only [hP,hX]

theorem polys_one_corner (P : Fin 3 → Peers R) (x : Fin 3 → R)
    (hx : ∀ i, x i ^ 2 = (P i).disc) (hzero : (frame P x).score = 0) (v : Part) :
    fill P (polys v) = gate P x v := by
  classical
  rw [polys_as_sum P x hx, sum_eq_single (pos (Fin 3)), signed_pos]
  · intro t _ ht
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_erase.mpr ⟨ht, mem_univ t⟩) (by rw [signed_signed, hzero])
  · simp

structure Incidences (P : Fin 3 → Peers R) (q : Fin 3 → Pt R) (p : Pt R) : Prop where
  hj : ∀ i, hit (q i) (P i).j
  hk : ∀ i, hit (q i) (P i).k
  hp : ∀ i, hit (q i) p

variable {P : Fin 3 → Peers R} {q : Fin 3 → Pt R} {p : Pt R}

def root (P : Fin 3 → Peers R) (q : Fin 3 → Pt R) (i : Fin 3) := (P i).root (q i)

theorem Incidences.true_frame (L : Incidences P q p) :
    let F := frame P (root P q)
    F.zNum = (F.h*p.z)*F.det ∧ F.wNum = (F.h*p.w)*F.det ∧ F.score = 0 := by
  apply Frame.numbers
  have ht := signed_frame P q L.hj L.hk (pos _)
  simp only [signed_pos,corner_pos] at ht
  obtain ⟨hz,hw⟩ := ht
  intro i
  unfold root
  rw [hz i,hw i]
  have hp := L.hp i
  dsimp only [hit] at hp
  linear_combination (frame P (fun j => (P j).root (q j))).h ^ 2 * hp

theorem Incidences.eval_polys (L : Incidences P q p) (v : Part) :
    fill P (polys v) = gate P (root P q) v :=
  polys_one_corner P _ (fun i => ((P i).scaled_true (q i) (L.hj i) (L.hk i)).1) L.true_frame.2.2 v

/-- Universal polynomial identities, even on the boundary where the decoder's
denominator may vanish. Thus an ordinary proper snapshot with a nonzero
denominator suffices; no continuation of a chosen square root is required. -/
theorem Incidences.identities (L : Incidences P q p) :
    fill P (polys .z) = p.z * fill P (polys .den) ∧ fill P (polys .w) = p.w * fill P (polys .den) := by
  simp only [L.eval_polys,gate,Frame.out,L.true_frame.1,L.true_frame.2.1]
  exact ⟨by ring, by ring⟩

variable {K : Type*} [Field K]

/-- The finite list of nondegeneracy/uniqueness conditions at a proper
snapshot. Pairwise distinct centers in an ordinary real nonsplit picture
have both split projections injective. -/
structure Good (P : Fin 3 → Peers K) (q : Fin 3 → Pt K) : Prop where
  scale : ∀ i, (P i).scale ≠ 0
  z : ∀ s, Function.Injective (fun i => (corner P q s i).z)
  w : ∀ s, Function.Injective (fun i => (corner P q s i).w)
  excludes : ∀ s ≠ pos _, ¬∃ c : Pt K, ∀ i, hit (corner P q s i) c

/-- The all-corners exclusion follows from ordinary unique-site recovery and
the fact that a reflected center fails to contain the actual site. -/
theorem exclude_of_unique (P : Fin 3 → Peers K) (q : Fin 3 → Pt K) (p : Pt K)
    (uniq : ∀ s c, (∀ i, hit (corner P q s i) c) → c = p)
    (miss : ∀ i, ¬hit ((P i).reflect (q i)) p) :
    ∀ s ≠ pos _, ¬∃ c : Pt K, ∀ i, hit (corner P q s i) c := by
  rintro s hs ⟨c,hc⟩
  obtain rfl := uniq s c hc
  obtain ⟨i,hi⟩ : ∃ i, s i = true := by
    by_contra! h
    exact hs (funext fun i => by simpa [pos] using h i)
  exact miss i (by simpa [corner,hi] using hc i)

/-- Under the finite proper-snapshot guards the common polynomial
denominator is nonzero. -/
theorem Good.den_ne {P : Fin 3 → Peers K} {q : Fin 3 → Pt K} {p : Pt K}
    (G : Good P q) (L : Incidences P q p) : fill P (polys .den) ≠ 0 := by
  classical
  let H := ∏ i, (P i).scale
  have hH : H ≠ 0 := prod_ne_zero_iff.mpr fun i _ => G.scale i
  let F (s : Fin 3 → Bool) := frame P (signed s (root P q))
  have hc (s : Fin 3 → Bool) :
      (∀ i, (F s).z i = H*(corner P q s i).z) ∧ (∀ i, (F s).w i = H*(corner P q s i).w) :=
    signed_frame P q L.hj L.hk s
  have hz (s) : (F s).z.Injective := fun i j hij =>
    G.z s (mul_left_cancel₀ hH (((hc s).1 i).symm.trans (hij.trans ((hc s).1 j))))
  have hw (s) : (F s).w.Injective := fun i j hij =>
    G.w s (mul_left_cancel₀ hH (((hc s).2 i).symm.trans (hij.trans ((hc s).2 j))))
  have hh (s) : (F s).h = H := rfl
  have bad (s) (hs : s ≠ pos _) : (F s).score ≠ 0 := by
    intro hs0
    obtain ⟨Z,W,hZW⟩ := (F s).exists_hit (hz s) (hw s) hs0
    apply G.excludes s hs
    refine ⟨⟨Z/H,W/H⟩,?_⟩
    intro i
    have h := hZW i
    rw [(hc s).1 i,(hc s).2 i, hh] at h
    dsimp only [hit]
    field_simp [hH]
    linear_combination h
  have f0 : F (pos _) = frame P (root P q) := by simp [F]
  rw [L.eval_polys, gate, Frame.out]
  refine mul_ne_zero (mul_ne_zero hH ?_) (prod_ne_zero_iff.mpr ?_)
  · have H0 := (F (pos _)).det_ne (hz _) (hw _) (f0.symm ▸ L.true_frame.2.2)
    simpa only [f0] using H0
  · exact fun s hs => bad s (mem_erase.mp hs).1

theorem Good.decode {P : Fin 3 → Peers K} {q : Fin 3 → Pt K} {p : Pt K}
    (G : Good P q) (L : Incidences P q p) :
    p.z = fill P (polys .z) / fill P (polys .den) ∧
    p.w = fill P (polys .w) / fill P (polys .den) :=
  ⟨(eq_div_iff (G.den_ne L)).2 L.identities.1.symm,
   (eq_div_iff (G.den_ne L)).2 L.identities.2.symm⟩

end Geometry
end
end Erdos104.ThreePairPoly
