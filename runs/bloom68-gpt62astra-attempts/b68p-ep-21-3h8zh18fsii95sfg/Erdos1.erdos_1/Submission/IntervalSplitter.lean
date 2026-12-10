import Mathlib

/-!
# Interval splitting and distinct subset sums

For every `n`, `Small.codes` constructs a positive modulus `q` and `d`
residues such that `(n + 2) * q ≤ 3 * 2^d` and equal-cardinality subsets
have distinct sums modulo `q`. The construction uses an interval of sites
with distance function `H` from a designated endpoint. In a step with digit
`y ∈ {-1, 0, 1}`, a site splits its integer mass `t`, sending `(t - y)/2`
to the site one unit farther away and `(t + y)/2` to the site one unit nearer.
The first moment of the mass therefore drops by `y`.

`pre` computes the coefficients of the final mass off the endpoint,
backwards through a step, clearing denominators. Consecutive splitting sites
are neighbors, which ensures that a modular-zero digit word decodes with
`t ≡ y` modulo two at every step. After orienting the source to be
nonnegative, both children are nonnegative. All the mass must finish at the
endpoint. Thus a balanced word (total digit sum zero) had zero initial mass
and every digit is zero.

In the normalized backward computation a step averages the two neighboring
values. A schedule near the infimum of the total potential is nearly harmonic,
forcing the value `q / 2^d` next to the endpoint to be small. Finally,
`Lift.liftRow` shifts the residues by a common large multiple of `q` and adds
binary multiples of `q`, obtaining `2*d` positive integer weights bounded by
`3 * 2^d * q` with *all* subset sums distinct.
-/

namespace IntervalSplitter
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def dot {A : Type*} [Fintype A] (f g : A → ℤ) : ℤ := ∑ i, f i * g i

def atom (s : V) (k : ℤ) : V → ℤ := fun v => if v = s then k else 0

private lemma dot_atom (h : V → ℤ) (s : V) (k : ℤ) : dot h (atom s k) = h s * k := by
  simp [dot, atom, mul_ite]

structure Site (V : Type*) where
  c : V
  l : V
  r : V

structure Row (V : Type*) where
  n : ℕ
  h : V → ℤ
  w : Fin n → ℤ

variable (S : Site V) (R : Row V)

def ell := R.h S.l - R.h S.r

def pre : Row V where
  n := R.n+1
  h v := 2 * R.h v + atom S.c (R.h S.l + R.h S.r - 2*R.h S.c) v
  w := Fin.cons (ell S R) (fun j => 2*R.w j)

private lemma dot_pre (m : V → ℤ) :
    dot (pre S R).h m = 2*dot R.h m + (R.h S.l + R.h S.r - 2*R.h S.c)*m S.c := by
  simp [dot, pre, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum, atom, ite_mul]

omit [Fintype V] in
private lemma dot_w (y : Fin (R.n+1) → ℤ) :
    dot (pre S R).w y = ell S R*y 0 + 2*dot R.w (fun i => y i.succ) := by
  change (∑ i : Fin (R.n+1), (pre S R).w i * y i) = _
  rw [Fin.sum_univ_succ]
  simp [pre,dot, mul_assoc, Finset.mul_sum]

private def moved (m : V → ℤ) (a b : ℤ) : V → ℤ := fun v =>
  m v - atom S.c (m S.c) v + atom S.l a v + atom S.r b v

private lemma dot_moved (f m : V → ℤ) (a b : ℤ) :
    dot f (moved S m a b) = dot f m - f S.c*m S.c + f S.l*a + f S.r*b := by
  simp [dot, moved, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    atom, mul_ite]

/-- With nonnegative sources, the total signed digit is exactly the initial
height moment; moreover the all-zero source admits no nonzero ternary digits. -/
def Sound (H : V → ℤ) (C : Row V) : Prop := ∀ (m : V → ℤ) (y : Fin C.n → ℤ),
  (∀ v, 0 ≤ m v) → (∀ i, -1 ≤ y i ∧ y i ≤ 1) → dot C.h m = dot C.w y →
  (∑ i, y i) = dot H m ∧ ((∀ v, m v=0) → ∀ i, y i=0)

def base (top : V) : Row V where
  n := 0
  h v := if v=top then 0 else 1
  w := Fin.elim0

private lemma sound_base {top : V} {H : V → ℤ} (ht : H top=0) : Sound H (base top) := by
  intro m y hm hy he
  change Fin 0 → ℤ at y
  have rhe : dot (base top).w y=0 := by change (∑ i : Fin 0, _) = 0; exact Finset.sum_empty
  have hz : (∑ v, (base top).h v*m v)=0 := he.trans rhe
  have non : ∀ v, 0 ≤ (base top).h v*m v := by
    intro v
    by_cases h : v=top <;> simp [base,h,hm]
  have h0 : ∀ v, (base top).h v*m v=0 := fun v => le_antisymm
    ((Finset.single_le_sum (fun j _ => non j) (Finset.mem_univ v)).trans hz.le) (non v)
  have z : dot H m=0 := by
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : v=top
    · simp [h,ht]
    · have hh := h0 v
      simp [base,h] at hh
      simp [hh]
  constructor
  · change (∑ i : Fin 0, y i) = _
    simpa using z.symm
  · exact fun _ i => Fin.elim0 i

private lemma sound_pre {H : V → ℤ} (hc : Sound H R) (hl : H S.l=H S.c+1)
    (hr : H S.r=H S.c-1) (ho : ell S R % 2=1) : Sound H (pre S R) := by
  intro m y hm hy he
  change Fin (R.n+1) → ℤ at y
  have he' := he
  rw [dot_pre S R m, dot_w S R y] at he'
  let t := m S.c
  let u := y 0
  let A := dot R.h m + (R.h S.r-R.h S.c)*t - dot R.w (fun i => y i.succ)
  have par0 : ell S R*(t-u) = -2*A := by
    dsimp [t,u,A,ell] at *
    linarith only [he']
  have par : (t-u)%2=0 := by
    have pe := congrArg (fun n : ℤ => n % 2) par0
    simpa [Int.mul_emod,ho] using pe
  let a := (t-u)/2
  let b := (t+u)/2
  have hu : -1 ≤ u ∧ u ≤ 1 := hy (0 : Fin (R.n+1))
  have ht : 0 ≤ t := hm _
  have ha : 2*a=t-u := by dsimp [a]; omega
  have hb : 2*b=t+u := by dsimp [b]; omega
  have an : 0 ≤ a := by omega
  have bn : 0 ≤ b := by omega
  let m' := moved S m a b
  have hn : ∀ v, 0 ≤ m' v := by
    intro v
    have hn0 : 0 ≤ m v - atom S.c (m S.c) v := by by_cases h : v=S.c <;> simp [atom,h,hm]
    have h1 : 0 ≤ atom S.l a v := by simp [atom]; split <;> omega
    have h2 : 0 ≤ atom S.r b v := by simp [atom]; split <;> omega
    dsimp [m', moved]
    omega
  have he2 : dot R.h m' = dot R.w (fun i => y i.succ) := by
    rw [show m'=moved S m a b from rfl,dot_moved]
    dsimp [t,u] at ha hb
    dsimp [ell] at he'
    nlinarith only [he', congrArg (R.h S.l * ·) ha, congrArg (R.h S.r * ·) hb]
  obtain ⟨hs,hzero⟩ := hc m' (fun i => y i.succ) hn (fun i=>hy i.succ) he2
  constructor
  · change (∑ i : Fin (R.n+1), y i) = _
    rw [Fin.sum_univ_succ,hs,show m'=moved S m a b from rfl,dot_moved,hl,hr]
    dsimp [t,u] at ha hb
    nlinarith only [congrArg ((H S.c+1) * ·) ha, congrArg ((H S.c-1) * ·) hb]
  · intro hz i
    have ht0 : t=0 := hz _
    have hu0 : u=0 := by omega
    have a0 : a=0 := by omega
    have b0 : b=0 := by omega
    have m0 : ∀ v, m' v=0 := by simp [m',moved,atom,hz,a0,b0]
    exact Fin.cases hu0 (hzero m0) i

/-- A schedule is constructed backwards. The last splitter has top on the right;
for a prepend, exactly one destination must equal the previous first splitter. -/
inductive Built (top : V) (H : V → ℤ) : Row V → V → Prop
  | last (s : Site V) (hl : H s.l=H s.c+1) (hr : H s.r=H s.c-1)
      (rt : s.r=top) (lt : s.l≠top) : Built top H (pre s (base top)) s.c
  | step {C : Row V} {u : V} (old : Built top H C u) (s : Site V)
      (hl : H s.l=H s.c+1) (hr : H s.r=H s.c-1)
      (adj : s.l=u ∧ s.r≠u ∨ s.r=u ∧ s.l≠u) : Built top H (pre s C) s.c

omit [Fintype V] in
private lemma parity_pre (ho : ell S R%2=1) (v : V) :
    (pre S R).h v%2 = if v=S.c then 1 else 0 := by
  dsimp [ell] at ho
  by_cases hv : v=S.c
  · simp [pre,atom,hv]; omega
  · simp [pre,atom,hv]

lemma built_invariant {top : V} {H : V → ℤ} {C : Row V} {u : V} (ht : H top=0)
    (b : Built top H C u) : Sound H C ∧ ∀ v, C.h v%2=if v=u then 1 else 0 := by
  induction b with
  | last s hl hr rt lt =>
    have ho : ell s (base top)%2=1 := by simp [ell,base,lt,rt]
    exact ⟨sound_pre s _ (sound_base ht) hl hr ho, parity_pre s _ ho⟩
  | @step Cx ux old s hl hr adj ih =>
    obtain ⟨hs,hp⟩ := ih
    have ho : ell s Cx % 2=1 := by
      rcases adj with ⟨e,n⟩|⟨e,n⟩ <;> simp [ell,Int.sub_emod,hp,e,n]
    exact ⟨sound_pre s _ hs hl hr ho,parity_pre s _ ho⟩

/-- The signed modular-zero gap, without any bound on the integer source K. -/
theorem built_closed {top : V} {H : V → ℤ} {C : Row V} {u : V} (ht : H top=0)
    (b : Built top H C u) (K : ℤ) (y : Fin C.n → ℤ)
    (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1) (he : dot C.w y=C.h u*K) :
    (∑ i, y i) = H u*K ∧ (K=0 → ∀ i, y i=0) := by
  have hs := (built_invariant ht b).1
  have aux (k : ℤ) (z : Fin C.n → ℤ) (hk : 0 ≤ k) (hz : ∀ i, -1≤z i ∧ z i≤1)
      (ez : dot C.w z=C.h u*k) : (∑ i, z i)=H u*k ∧ (k=0 → ∀ i,z i=0) := by
    have hm : ∀ v, 0 ≤ atom u k v := by intro v; dsimp [atom]; split <;> omega
    obtain ⟨hh,zz⟩ := hs (atom u k) z hm hz (by rw [dot_atom,ez])
    exact ⟨by simpa [dot_atom] using hh,fun e => zz (by simp [atom,e])⟩
  by_cases hk : 0≤K
  · exact aux K y hk hy he
  · have Hneg := aux (-K) (fun i=> -y i) (by omega) (by intro i; specialize hy i; omega)
      (by simpa [dot] using congrArg Neg.neg he)
    simpa using Hneg

end IntervalSplitter


/-! ## Small moduli from approximately harmonic interval potentials -/
namespace IntervalSplitter
namespace Small
open Finset
abbrev V (n : ℕ) := Fin (n+3)
abbrev I (n : ℕ) := Fin (n+1)
variable {n : ℕ}
private def top (n : ℕ) : V n := 0
private def far (n : ℕ) : V n := ⟨n+2,by omega⟩
private def H (v : V n) : ℤ := v.val
private def st (i : I n) : Site (V n) where
  c := ⟨i.val+1,by omega⟩
  l := ⟨i.val+2,by omega⟩
  r := ⟨i.val,by omega⟩
private noncomputable def U (C : Row (V n)) (v : V n) : ℝ := C.h v/(2:ℝ)^C.n
private noncomputable def avg (C : Row (V n)) (i : I n) : ℝ := (U C (st i).l + U C (st i).r)/2

private lemma U_pre (C : Row (V n)) (i : I n) (v : V n) :
    U (pre (st i) C) v = if v=(st i).c then avg C i else U C v := by
  by_cases hv : v=(st i).c
  · simp [hv,U,pre,atom,avg,pow_succ]; ring
  · simp [hv,U,pre,atom,pow_succ]; ring

private structure Bounds (C : Row (V n)) : Prop where
  nn : ∀ v, 0 ≤ U C v
  at_top : U C (top n)=0
  at_far : U C (far n)=1
  conc : ∀ i, avg C i ≤ U C (st i).c

private structure OK (C : Row (V n)) (i : I n) : Prop extends Bounds C where
  built : Built (top n) H C (st i).c
  harm : avg C i=U C (st i).c

private lemma avg_mono {C E : Row (V n)} (h : ∀ v,U E v ≤ U C v) (i : I n) : avg E i ≤ avg C i := by
  dsimp [avg]; linarith [h (st i).l,h (st i).r]

private lemma pre_le {C : Row (V n)} (h : Bounds C) (i : I n) (v : V n) : U (pre (st i) C) v ≤ U C v := by
  rw [U_pre]; split
  · rename_i e; simpa [e] using h.conc i
  · exact le_rfl

private lemma neigh (i : I n) : (st i).l ≠ (st i).c ∧ (st i).r ≠ (st i).c := by
  constructor <;> intro e <;> have h := congrArg Fin.val e <;> dsimp [st] at h <;> omega

private lemma avg_pre (C : Row (V n)) (i : I n) : avg (pre (st i) C) i=avg C i := by
  simp [avg,U_pre,neigh i]

private lemma pre_ok {C : Row (V n)} (h : Bounds C) (i : I n)
    (hb : Built (top n) H (pre (st i) C) (st i).c) : OK (pre (st i) C) i := by
  have nt : top n ≠ (st i).c := by intro e; have eq:=congrArg Fin.val e; dsimp [top,st] at eq; omega
  have nf : far n ≠ (st i).c := by intro e; have eq:=congrArg Fin.val e; dsimp [far,st] at eq; omega
  constructor
  · constructor
    · intro v; rw [U_pre]; split
      · dsimp [avg]; linarith [h.nn (st i).l,h.nn (st i).r]
      · exact h.nn _
    · simp [U_pre,nt,h.at_top]
    · simp [U_pre,nf,h.at_far]
    · intro j
      by_cases eq : (st j).c=(st i).c
      · have ji : j=i := Fin.ext (by have hh:=congrArg Fin.val eq; dsimp [st] at hh; omega)
        simp [ji,avg_pre,U_pre]
      · exact (avg_mono (pre_le h i) j).trans (by simpa [U_pre,eq] using h.conc j)
  · exact hb
  · simp [avg_pre,U_pre]

private lemma hl (i : I n) : H (st i).l=H (st i).c+1 := by simp [H,st]; omega
private lemma hr (i : I n) : H (st i).r=H (st i).c-1 := by simp [H,st]

private lemma initial (n : ℕ) : ∃ C : Row (V n), OK C 0 := by
  let C := base (top n)
  let i : I n := 0
  have ub (v : V n) : U C v = if v=top n then 0 else 1 := by simp [C,U,base]
  have bo : Bounds C := by
    constructor
    · intro v; rw [ub]; split <;> norm_num
    · simp [ub]
    · have ne : far n ≠ top n := by intro e; have eq:=congrArg Fin.val e; dsimp [far,top] at eq; omega
      simp [ub,ne]
    · intro j; have ne : (st j).c ≠ top n := by intro e; have eq:=congrArg Fin.val e; dsimp [st,top] at eq; omega
      have mx (v : V n) : U C v ≤ 1 := by simp [ub]; split <;> norm_num
      dsimp [avg]; rw [ub (st j).c,if_neg ne]; linarith [mx (st j).l,mx (st j).r]
  refine ⟨pre (st i) C,pre_ok bo i (.last _ (hl i) (hr i) rfl ?_)⟩
  intro e; have eq:=congrArg Fin.val e; simp [st,top,i] at eq

private lemma next {C : Row (V n)} {i : I n} (h : OK C i) (j : I n)
    (adj : i.val+1=j.val ∨ j.val+1=i.val) : OK (pre (st j) C) j := by
  apply pre_ok h.toBounds
  apply Built.step h.built (st j) (hl j) (hr j)
  rcases adj with ha|ha
  · right; constructor
    · exact Fin.ext (by dsimp [st]; omega)
    · intro e; have hh:=congrArg Fin.val e; dsimp [st] at hh; omega
  · left; constructor
    · exact Fin.ext (by dsimp [st]; omega)
    · intro e; have hh:=congrArg Fin.val e; dsimp [st] at hh; omega

private lemma travel (C : Row (V n)) (i j : I n) (h : OK C i) :
    ∃ E : Row (V n), OK E j ∧ ∀ v,U E v ≤ U C v := by
  by_cases eq : i.val=j.val
  · exact ⟨C,(Fin.ext eq : i=j) ▸ h,fun _=>le_rfl⟩
  · by_cases lt : i.val<j.val
    · let k : I n := ⟨i.val+1,by omega⟩
      let F := pre (st k) C
      obtain ⟨E,e,le⟩ := travel F k j (next h k (.inl rfl))
      exact ⟨E,e,fun v=>(le v).trans (pre_le h.toBounds k v)⟩
    · let k : I n := ⟨i.val-1,by omega⟩
      let F := pre (st k) C
      obtain ⟨E,e,le⟩ := travel F k j (next h k (.inr (by dsimp [k]; omega)))
      exact ⟨E,e,fun v=>(le v).trans (pre_le h.toBounds k v)⟩
termination_by i.val-j.val+(j.val-i.val)
decreasing_by all_goals omega

private noncomputable def total (C : Row (V n)) := ∑ v,U C v

private lemma almost (n : ℕ) {eps : ℝ} (eps0 : 0<eps) :
    ∃ (C : Row (V n)) (i : I n), OK C i ∧ ∀ j : I n,U C (st j).c ≤ avg C j+eps := by
  let X : Set ℝ := {a | ∃ (C : Row (V n)) (i : I n), OK C i ∧ total C=a}
  obtain ⟨A,ha⟩:=initial n
  have hx : X.Nonempty := ⟨_,A,0,ha,rfl⟩
  have lb : BddBelow X := ⟨0,by rintro z ⟨C,i,h,rfl⟩; exact Finset.sum_nonneg (fun v _=>h.nn v)⟩
  obtain ⟨_,⟨C,i,h,rfl⟩,near⟩ := exists_lt_of_csInf_lt hx (lt_add_of_pos_right (sInf X) eps0)
  refine ⟨C,i,h,fun j=>?_⟩
  obtain ⟨E,e,le⟩:=travel C i j h
  have bound := csInf_le lb (show total E∈X from ⟨E,j,e,rfl⟩)
  have single : U C (st j).c - U E (st j).c ≤ total C-total E := by
    simpa [total,Finset.sum_sub_distrib] using (Finset.single_le_sum
      (f:=fun v=>U C v-U E v) (fun v (_ : v∈Finset.univ)=>sub_nonneg.mpr (le v)) (Finset.mem_univ (st j).c))
  linarith [e.harm,avg_mono le j]

/-- A near-harmonic function on an interval with endpoints 0 and 1 has small
value next to 0. This elementary estimate needs no convergence theorem. -/
private lemma near_linear {N : ℕ} (f : ℕ → ℝ) (eps : ℝ) (ep : 0≤eps)
    (h0 : f 0=0) (he : f N=1) (h : ∀ i,i+2≤N → 2*f (i+1)≤f i+f (i+2)+2*eps) :
    (N:ℝ)*f 1 ≤ 1+2*N^2*eps := by
  have slope (k : ℕ) (hk : k+1≤N) : f 1-2*(k:ℝ)*eps ≤ f (k+1)-f k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have a := ih (by omega)
      have b := h k (by omega)
      push_cast; linarith
  have accum (k : ℕ) (hk : k≤N) : (k:ℝ)*(f 1-2*N*eps) ≤ f k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have a := ih (by omega)
      have b := slope k hk
      have c : (k:ℝ) ≤ N := by exact_mod_cast (show k≤N by omega)
      have e := mul_le_mul_of_nonneg_right c ep
      push_cast; nlinarith only [a,b,e]
  have F:=accum N le_rfl; rw [he] at F; nlinarith only [F]

/-- A valid, finite, positive odd modulus checksum of height gap one and
normalized modulus at most 3/(n+2), for each n. -/
theorem codes (n : ℕ) : ∃ (d q : ℕ) (w : Fin d → ℤ),
    0<q ∧ (n+2:ℝ)*q ≤ 3*(2:ℝ)^d ∧
    ∀ y : Fin d→ℤ, (∀ j,-1≤y j ∧ y j≤1) → (q:ℤ) ∣ dot w y →
      (∑ j,y j)=0 → ∀ j,y j=0 := by
  let N := n+2
  let eps : ℝ := 1/(N:ℝ)^2
  have Npos : 0<(N:ℝ) := by dsimp [N]; positivity
  have eps0 : 0<eps := by dsimp [eps]; positivity
  obtain ⟨C,i,hc,ha⟩:=almost n eps0
  let atIdx (j : ℕ) : V n := ⟨min j N, by dsimp [N]; omega⟩
  let f (j : ℕ) := U C (atIdx j)
  have a0 : f 0=0 := by simpa [f,atIdx,top] using hc.at_top
  have ae : f N=1 := by simpa [f,atIdx,far,N] using hc.at_far
  have hh (j : ℕ) (hj : j+2≤N) : 2*f (j+1)≤f j+f (j+2)+2*eps := by
    let z : I n := ⟨j,by dsimp [N] at hj; omega⟩
    have c : atIdx (j+1) = (st z).c := Fin.ext (by dsimp [atIdx,st,z]; omega)
    have l : atIdx (j+2) = (st z).l := Fin.ext (by dsimp [atIdx,st,z]; omega)
    have r : atIdx j = (st z).r := Fin.ext (by dsimp [atIdx,st,z]; omega)
    have a:=ha z; dsimp [avg] at a
    dsimp [f]; rw [c,l,r]; linarith
  have bound := near_linear (N:=N) f eps eps0.le a0 ae hh
  have ee : (N:ℝ)^2*eps=1 := by dsimp [eps]; field_simp
  obtain ⟨E,hE,le⟩:=travel C i 0 hc
  let s := (st (0 : I n)).c
  have fs : atIdx 1=s := Fin.ext (by change min 1 N = 1; exact min_eq_left (by dsimp [N]; omega))
  have le1 : U E s ≤ f 1 := by simpa [f,fs] using le s
  have num0 : 0≤E.h s := by
    have z := hE.nn s
    rw [U,le_div_iff₀ (by positivity),zero_mul] at z
    exact_mod_cast z
  have top0 : H (top n)=0 := rfl
  have hp := (built_invariant top0 hE.built).2 s
  have hp1 : E.h s%2=1 := hp.trans (if_pos rfl)
  have num : 0<E.h s := by omega
  let q := (E.h s).toNat
  have eq : (q:ℤ)=E.h s := Int.toNat_of_nonneg num0
  refine ⟨E.n,q,E.w,by dsimp [q]; omega,?_,?_⟩
  · have g : (N:ℝ)*U E s ≤ 3 := by nlinarith only [bound,ee,mul_le_mul_of_nonneg_left le1 Npos.le]
    have ep : (q:ℝ)=(E.h s:ℝ) := by exact_mod_cast eq
    have en : (N:ℝ) = n+2 := by simp [N]
    rw [←en,ep]; dsimp [U] at g; rwa [← mul_div_assoc,div_le_iff₀ (by positivity)] at g
  · intro y hy hd hy0
    obtain ⟨K,he⟩ := hd
    rw [eq] at he
    have z:=built_closed top0 hE.built K y hy he
    have hs : H (st (0 : I n)).c=1 := rfl
    rw [hs,one_mul,hy0] at z
    exact z.2 z.1.symm

end Small
end IntervalSplitter


/-! ## From residues to positive integers with distinct subset sums -/
namespace IntervalSplitter
/-- Positive natural weights with all subset sums distinct (the same predicate
as in the specification, presented here so this proof is standalone). -/
abbrev SumDistinct (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (⟨S,_⟩ : A.powerset) => S.sum id).Injective

namespace Lift
open Finset

private def binary {t : ℕ} (z : Fin t→ℤ) : ℤ := ∑ j, (2:ℤ)^j.val * z j

private lemma binary_succ {t : ℕ} (z : Fin (t+1)→ℤ) :
    binary z = z 0 + 2*binary (fun j=>z j.succ) := by
  unfold binary; rw [Fin.sum_univ_succ]; simp [pow_succ,Finset.mul_sum]; congr 1
  funext j; ring

private lemma binary_ok {t : ℕ} (z : Fin t→ℤ) (h : ∀ j,-1≤z j ∧ z j≤1) :
    -(2:ℤ)^t<binary z ∧ binary z<2^t ∧ (binary z=0 → ∀ j,z j=0) := by
  induction t with
  | zero => exact ⟨by simp [binary],by simp [binary],fun _ j=>Fin.elim0 j⟩
  | succ t ih =>
    have hh := ih (fun j=>z j.succ) (fun j=>h j.succ)
    have h0 := h 0
    rw [binary_succ,pow_succ]
    constructor
    · omega
    constructor
    · omega
    · intro e j
      have z0 : z 0=0 := by omega
      have zz : binary (fun k : Fin t=>z k.succ)=0 := by omega
      exact Fin.cases z0 (hh.2.2 zz) j

/-- Passing from a labelled natural row with no nonzero ternary relation to the
actual Finset predicate, including pairwise distinctness of the row. -/
private lemma realize {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℕ) (N : ℕ)
    (hb : ∀ j, 1≤a j ∧ a j≤N)
    (hd : ∀ y : J→ℤ, (∀ i,-1≤y i ∧ y i≤1) → dot (fun i=>(a i:ℤ)) y=0 → ∀ i,y i=0) :
    ∃ A : Finset ℕ, SumDistinct A N ∧ A.card=Fintype.card J := by
  have si : Function.Injective (fun s : Finset J => ∑ j ∈ s,a j) := by
    intro S T he
    let y (j : J) : ℤ := (if j∈S then 1 else 0)-(if j∈T then 1 else 0)
    have hy (j : J) : -1≤y j ∧ y j≤1 := by dsimp [y]; split <;> split <;> norm_num
    have zz := hd y hy (by
      dsimp [dot,y]
      simp only [mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_mem_eq]
      exact sub_eq_zero.mpr (by exact_mod_cast he))
    ext j
    have h0:=zz j
    by_cases hS : j∈S <;> by_cases hT : j∈T <;> simp [y,hS,hT] at h0 ⊢
  have inj : Function.Injective a := by
    intro i j e; have h : ({i} : Finset J)={j} := si (by simp [e]); simpa using h
  let A:= Finset.univ.image a
  let pull (s : Finset ℕ) := Finset.univ.filter (fun j=>a j∈s)
  have cover (s : Finset ℕ) (hs : s⊆A) : (pull s).image a=s := by
    ext x; constructor
    · rintro hx; obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hj).2
    · intro hx; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (hs hx)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  have sm (s : Finset ℕ) (hs : s⊆A) : (pull s).sum a=s.sum id := by
    have e:=congrArg (fun Z : Finset ℕ=>Z.sum id) (cover s hs)
    simpa [Finset.sum_image inj.injOn] using e
  refine ⟨A,⟨?_,?_⟩,by simp [A,Finset.card_image_of_injective _ inj]⟩
  · intro x hx; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx; exact Finset.mem_Icc.mpr (hb j)
  · rintro ⟨S,hs⟩ ⟨T,ht⟩ e
    have hS := Finset.mem_powerset.mp hs
    have hT := Finset.mem_powerset.mp ht
    change S.sum id=T.sum id at e
    apply Subtype.ext
    exact (cover S hS).symm.trans ((congrArg (Finset.image a) (si ((sm S hS).trans (e.trans (sm T hT).symm)))).trans (cover T hT))

private lemma liftRow (d q : ℕ) (w : Fin d→ℤ) (hq : 0<q)
    (hc : ∀ y : Fin d→ℤ,(∀ j,-1≤y j ∧ y j≤1) → (q:ℤ)∣dot w y → (∑ j,y j)=0 → ∀ j,y j=0) :
    ∃ A : Finset ℕ, SumDistinct A (3*(2^d)*q) ∧ A.card=d+d := by
  let P : ℕ := 2^d
  let b (j : Fin d) : ℤ := w j % (q:ℤ)
  have qp : (0:ℤ)<q := by exact_mod_cast hq
  have bn (j) : 0≤b j := Int.emod_nonneg _ (ne_of_gt qp)
  have bl (j) : b j<(q:ℤ) := Int.emod_lt_of_pos _ qp
  have bid (j) : ((b j).toNat:ℤ)=b j := Int.toNat_of_nonneg (bn j)
  let a : Fin d ⊕ Fin d → ℕ := Sum.elim (fun j=>2*P*q+(b j).toNat) (fun j=>2^j.val*q)
  have pp : 0<P := by dsimp [P]; positivity
  have hb (j) : 1≤a j ∧ a j≤3*P*q := by
    cases j with
    | inl i =>
      have bv : (b i).toNat≤q := by have:=bid i; have:=bl i; omega
      dsimp [a]; constructor
      · apply Nat.succ_le_of_lt; positivity
      · nlinarith only [bv,Nat.mul_le_mul_right q (show 1≤P by omega)]
    | inr i =>
      have bv : 2^i.val ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [a]; constructor
      · apply Nat.succ_le_of_lt; positivity
      · nlinarith only [Nat.mul_le_mul_right q bv]
  have ds (v : Fin d ⊕ Fin d → ℤ) (hv : ∀ i,-1≤v i ∧ v i≤1) (hz : dot (fun i=>(a i:ℤ)) v=0) : ∀ i,v i=0 := by
    let y (i : Fin d) := v (.inl i)
    let z (i : Fin d) := v (.inr i)
    let S := ∑ i,y i
    let E := dot b y
    have hy (i) : -1≤y i ∧ y i≤1 := hv _
    have bz := binary_ok z (fun i=>hv (.inr i))
    have rel : 2*(P:ℤ)*q*S + E + q*binary z=0 := by
      unfold dot at hz; rw [Fintype.sum_sum_type] at hz
      dsimp [a] at hz; simp only [bid] at hz
      dsimp [S,E,dot,binary,y,z]
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      convert hz using 2 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    have eb : -(d:ℤ)*q ≤ E ∧ E ≤ (d:ℤ)*q := by
      have bb (j) : -(q:ℤ)≤b j*y j ∧ b j*y j≤q := by
        have a1:=mul_le_mul_of_nonneg_left (hy j).1 (bn j)
        have a2:=mul_le_mul_of_nonneg_left (hy j).2 (bn j)
        constructor <;> nlinarith only [a1,a2,bl j]
      have L := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(bb j).1)
      have U := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(bb j).2)
      simpa [E,dot,neg_mul] using And.intro L U
    have dp : (d:ℤ)<P := by exact_mod_cast (Nat.lt_two_pow_self (n:=d))
    have ppz : (0:ℤ)<P := by exact_mod_cast pp
    have sz : S=0 := by
      have b1 : -(P:ℤ)<binary z := by exact_mod_cast bz.1
      have b2 : binary z<(P:ℤ) := by exact_mod_cast bz.2.1
      have el := mul_lt_mul_of_pos_right dp qp
      have z1 := mul_lt_mul_of_pos_left b1 qp
      have z2 := mul_lt_mul_of_pos_left b2 qp
      have u : 0≤2*(P:ℤ)*q := by positivity
      rcases lt_trichotomy S 0 with h|h|h
      · have := mul_le_mul_of_nonneg_left (show S≤-1 by omega) u
        nlinarith only [this,eb.2,el,z2,rel]
      · exact h
      · have := mul_le_mul_of_nonneg_left (show 1≤S by omega) u
        nlinarith only [this,eb.1,el,z1,rel]
    have de : (q:ℤ)∣E := ⟨-binary z,by rw [sz,mul_zero,zero_add] at rel; linarith⟩
    have eqb : E ≡ dot w y [ZMOD (q:ℤ)] := Int.ModEq.sum (fun i _=>(Int.mod_modEq (w i) (q:ℤ)).mul_right (y i))
    have dw : (q:ℤ)∣dot w y := by
      have h := dvd_add (Int.modEq_iff_dvd.mp eqb) de
      simpa using h
    have yn := hc y hy dw sz
    have ez : E=0 := by simp [E,dot,yn]
    rw [sz,ez,mul_zero,zero_add,zero_add] at rel
    have zn:=bz.2.2 ((mul_eq_zero.mp rel).resolve_left qp.ne')
    intro i; cases i with
    | inl j => exact yn j
    | inr j => exact zn j
  simpa [P] using realize a (3*P*q) hb ds

/-- The normalized ambient bound of sum-distinct sets has no positive lower bound. -/
theorem erdos_1_false : ¬ ∃ c > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
    SumDistinct A N → N ≠ 0 → c * 2 ^ A.card < N := by
  rintro ⟨c,hc,claim⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (9/c)
  obtain ⟨d,q,w,hq,b,good⟩:=Small.codes n
  obtain ⟨A,hA,card⟩:=liftRow d q w hq good
  have Npos : 0<3*(2^d)*q := by positivity
  have h:=claim _ A hA (ne_of_gt Npos)
  rw [card,pow_add] at h
  push_cast at h
  have p : 0<(2:ℝ)^d := by positivity
  have cn := (div_lt_iff₀ hc).mp hn
  nlinarith only [mul_lt_mul_of_pos_right h (show 0<(n:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_left b (show 0≤3*(2:ℝ)^d by positivity),
    mul_lt_mul_of_pos_right cn (mul_pos p p),mul_pos (mul_pos hc p) p]

end Lift
end IntervalSplitter
