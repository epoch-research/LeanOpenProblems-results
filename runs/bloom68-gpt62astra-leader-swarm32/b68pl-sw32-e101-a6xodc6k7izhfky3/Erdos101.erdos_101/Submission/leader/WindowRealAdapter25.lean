import Submission.ComplexBundle25

/-! Abstract sparse-window and genuine-label interfaces for repeated quartets. -/

open Finset OrderedLayer20
open scoped Classical
namespace Erdos101.Multicopy25
open Blocks25

private theorem perm_inj {u v w : Fin 3} (h1 : u≠v) (h2 : u≠w) (h3 : v≠w) :
    Function.Injective ![u,v,w] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h1,Ne.symm h2,Ne.symm h3]

/-- A purely combinatorial output interface for a real or complex kinetic window.
There is no geometric realization or choice of ordering in its input data. -/
def Windows {θ α η : Type*} (C D m : ℕ) (P : Finset θ) (V : Finset α)
    (E : Finset η) (t : η → θ) (f : η → Fin 3 → α) : Prop :=
  ∀ h : ℕ, 2 ≤ h → 2*h ≤ P.card →
    ∃ (Z : Finset θ) (S : Finset η) (R : α → α → Prop) (u v w : Fin 3),
    Z ⊆ P ∧ Z.card=h ∧ S ⊆ E ∧ h*m ≤ C*S.card ∧ P.card*(comps V R).card ≤ D*h*V.card^2 ∧
    u≠v ∧ v≠w ∧ u≠w ∧ (∀e∈S, t e∈Z ∧ R (f e u) (f e v) ∧ R (f e v) (f e w)) ∧
    ∀ x y z, R x y → R y z → R x z

/-- Any certified sparse comparison windows give many disjoint realizations
of the SAME dense marked diagram on the SAME static labels. -/
theorem windows_bundle {d : ℕ} (hd : 0<d) (C D : ℕ) : ∃ a l b : ℕ, ∀ k s : ℕ, 0<k → 0<s →
    ∃ N : ℕ, ∀ {θ α η : Type*} (P : Finset θ) (V : Finset α) (E : Finset η)
      (t : η → θ) (f : η → Fin 3 → α) {n m : ℕ}, N ≤ n →
      V.card ≤ n → n ≤ d*P.card → n ≤ d*m → Windows C D m P V E t f →
      (∀ e∈E, ∀ i, f e i∈V) → (∀ i, Set.InjOn (fun e => (t e, f e i)) (↑E)) →
      (∀ i j : Fin 3,i≠j → Set.InjOn (fun e => (f e i,f e j)) (↑E)) →
      ∃ (Z : Finset θ) (σ : Equiv.Perm (Fin 3)) (T : Finset (θ × (Fin 3 → Fin (l*k)))),
        Z ⊆ P ∧ Z.card=a*k ∧ (∀w∈T,w.1∈Z) ∧ k^2 ≤ b*T.card ∧ Nonempty (Copies s T E t (fun e i => f e (σ i))) := by
  classical
  let a := 4*(C+1)*d
  let b := d*D*a+1
  let l := 12*a*b
  refine ⟨a,l,b,?_⟩
  intro k s hk hs
  let q := 2^(a*k*((l*k)^3))*s
  let loss := 3*(l*k)*(a*k)
  use 1+2*d*(a*k)+q*loss
  intro θ α η P V E t f n m hN hV hP hm hwin hline ht0 hpairs
  have hn : 0<n := by omega
  have hal : 4 ≤ a := by
    dsimp [a]
    have he := Nat.mul_le_mul (show 1≤C+1 by omega) (show 1≤d from hd)
    nlinarith
  have hK : 2 ≤ a*k := by nlinarith
  have hK' : 2*(a*k) ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc d*(2*(a*k)) = 2*d*(a*k) := by ring
         _ ≤ n := by omega
         _ ≤ d*P.card := hP
  obtain ⟨Z,S,r,u,v,w,hZ,hZc,hSE,hS,hcr,huv,hvw,huw,hact,htrans⟩ := hwin (a*k) hK hK'
  have hb : 0<b := by dsimp only [b];omega
  have hmass : 4*n*k ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<C+1 by omega)
    calc (C+1)*(4*n*k) ≤ (C+1)*(4*(d*m)*k) := by gcongr
         _ = a*k*m := by dsimp [a]; ring
         _ ≤ C*S.card := hS
         _ ≤ (C+1)*S.card := Nat.mul_le_mul_right _ (by omega)
  have compcap : (comps V r).card ≤ b*n*k := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc n*(comps V r).card ≤ (d*P.card)*(comps V r).card := by gcongr
         _ ≤ d*(D*(a*k)*V.card^2) := by rw [mul_assoc]; gcongr
         _ ≤ d*(D*(a*k)*n^2) := by gcongr
         _ ≤ n*(b*n*k) := by dsimp [b]; nlinarith
  have hN' : q*loss ≤ n*k := by nlinarith
  have degree (i : Fin 3) (p : α) : deg S (fun e => f e i) p ≤ a*k := by
    rw [← hZc]
    apply card_le_card_of_injOn t
    · intro e he
      exact (hact e (mem_filter.mp he).1).1
    · intro e he e' he' hh
      obtain ⟨heS,heP⟩ := mem_filter.mp he
      obtain ⟨heS',heP'⟩ := mem_filter.mp he'
      exact ht0 i (hSE heS) (hSE heS') (Prod.ext hh (heP.trans heP'.symm))
  let x (e) := f e u
  let y (e) := f e v
  let z (e) := f e w
  have hneed : 3*n*k + q*(3*(12*a*b*k)*(a*k)) ≤ S.card := by
    change q*(3*(12*a*b*k)*(a*k)) ≤ n*k at hN'
    linarith
  obtain ⟨B,hdis,hB⟩ := hot_blocks n k a b hn hk hb x y z r (fun {_ _ _} => htrans _ _ _) q V S
    (fun e he => (hact e he).2) (fun e he => ⟨hline e (hSE he) u,hline e (hSE he) v,hline e (hSE he) w⟩)
    (Set.InjOn.mono hSE (hpairs u v huv)) (Set.InjOn.mono hSE (hpairs v w hvw))
    hV hneed (fun i _ => ⟨degree u i,degree v i,degree w i⟩) compcap
  let perm : Fin 3 → Fin 3 := ![u,v,w]
  have permInj : Function.Injective perm := perm_inj huv huw hvw
  let σ := Equiv.ofBijective perm ((Finite.injective_iff_bijective).mp permInj)
  let Si (i) := insideBlock S x y z (B i)
  have ssub (i) : Si i ⊆ S := filter_subset _ _
  obtain ⟨T,hTc,hTZ,hcop⟩ := synchronize Z E t (fun e i => f e (σ i)) B Si hdis
    (fun i => show (B i).card ≤ l*k from (hB i).2.1) (fun i => (hB i).2.2)
    (fun i => (ssub i).trans hSE) (fun i e he => (hact e (ssub i he)).1) (by
      intro i e he j
      obtain ⟨hx,hy,hz⟩ := (mem_filter.mp he).2
      fin_cases j
      · exact hx
      · exact hy
      · exact hz) (ht0 (σ 0)) hs (by simpa only [hZc] using le_rfl (a:=q))
  exact ⟨Z,σ,T,hZ,hZc,hTZ,hTc,hcop⟩

/-- The positive minimum-degree hypothesis at the static centres costs only a
factor of two in reciprocal density when passing from a dense pair-injective web. -/
theorem rich_static {θ α η : Type*} (P : Finset θ) (V : Finset α) (E : Finset η)
    (t : η → θ) (f : η → α) (ht : ∀e∈E, t e∈P) (hf : ∀e∈E, f e∈V)
    (hi : Set.InjOn (fun e => (t e,f e)) (↑E)) {n b : ℕ} (hn : 0<n)
    (hP : P.card ≤ n) (hV : V.card ≤ n) (hE : n^2 ≤ b*E.card) :
    ∃ Z : Finset θ, Z ⊆ P ∧ ∃ m : ℕ, n ≤ 2*b*Z.card ∧ n ≤ 2*b*m ∧ ∀ p∈Z, m ≤ deg E t p := by
  classical
  let Z := P.filter (fun p => n ≤ 2*b*deg E t p)
  have zsub : Z ⊆ P := filter_subset _ _
  have dmax (p) : deg E t p ≤ n := by
    refine (card_le_card_of_injOn f (t:=V) ?_ ?_).trans hV
    · intro e he; exact hf e (mem_filter.mp he).1
    · intro e he e' h' heq
      obtain ⟨he,hp⟩ := mem_filter.mp he
      obtain ⟨he',hp'⟩ := mem_filter.mp h'
      exact hi he he' (Prod.ext (hp.trans hp'.symm) heq)
  have esum : E.card = ∑p∈P, deg E t p := card_eq_sum_card_fiberwise ht
  have scaled : 2*b*E.card = ∑p∈P, 2*b*deg E t p := by rw [esum,Finset.mul_sum]
  have outside : ∑p∈P \ Z,2*b*deg E t p ≤ n*n := by
    calc _ ≤ ∑ _p∈P \ Z,n := sum_le_sum fun p hp => le_of_lt (lt_of_not_ge (fun hl => (mem_sdiff.mp hp).2 <| mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hl⟩))
         _ ≤ n*n := by simpa using Nat.mul_le_mul_right n ((card_le_card (sdiff_subset (s:=P) (t:=Z))).trans hP)
  have inside : ∑p∈Z,2*b*deg E t p ≤ 2*b*Z.card*n := by
    calc _ ≤ ∑_p∈Z,2*b*n := sum_le_sum (fun p _ => Nat.mul_le_mul_left _ (dmax p))
         _ = _ := by simp;ring
  have split := sum_sdiff (f:=fun p => 2*b*deg E t p) zsub
  have zlarge : n ≤ 2*b*Z.card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    change (∑p∈P \ Z,2*b*deg E t p) + (∑p∈Z,2*b*deg E t p) = (∑p∈P,2*b*deg E t p) at split
    linarith
  have nz : Z.Nonempty := card_pos.mp (by
    by_contra! h
    have eq₀ := Nat.eq_zero_of_le_zero h
    simp [eq₀] at zlarge
    omega)
  obtain ⟨p,hp,hbest⟩ := exists_min_image Z (deg E t) nz
  exact ⟨Z,zsub,deg E t p,zlarge,(mem_filter.mp hp).2,hbest⟩

end Erdos101.Multicopy25

namespace Erdos101.Blocks25

variable {θ α β η : Type*} {s c : ℕ} {T : Finset (θ × (Fin 3 → Fin c))}
    {E : Finset η} {t : η → θ} {f : η → Fin 3 → α}

/-- Recode a jointly disjoint template through a secondary→primary equivalence
of red label identities on its original mark catalogue. No global inverse among
unrestricted non-active lines is necessary. -/
theorem Copies.recode (C : Copies s T E t f) (g : η → Fin 3 → β)
    (hcode : ∀ e∈E,∀e'∈E,∀i j, f e i=f e' j ↔ g e i=g e' j) : Nonempty (Copies s T E t g) := by
  classical
  have occ (p : Fin s × {u : Fin c // Used T u}) : ∃ e∈E, ∃ j, f e j=C.label p := by
    obtain ⟨i,u⟩ := p
    obtain ⟨w,hw,j,hj⟩ := u.prop
    obtain ⟨e,he,_,hf⟩ := C.realizes i w hw
    have eq : feature T hw j=u := Subtype.ext hj
    exact ⟨e,he,j,by simpa only [eq] using hf j⟩
  choose get hget j hj using occ
  let L (p) := g (get p) (j p)
  have inj : Function.Injective L := by
    intro p q hh
    have he := (hcode (get p) (hget p) (get q) (hget q) (j p) (j q)).mpr hh
    exact C.label.injective ((hj p).symm.trans (he.trans (hj q)))
  refine ⟨⟨⟨L,inj⟩,?_⟩⟩
  intro i w hw
  obtain ⟨e,he,ht,hf⟩ := C.realizes i w hw
  refine ⟨e,he,ht,?_⟩
  intro j'
  let p := (i,feature T hw j')
  exact (hcode e he (get p) (hget p) j' (j p)).mp ((hf j').trans (hj p).symm)

/-- Static/one-red pair-index uniqueness passes back to the exact copied pattern. -/
theorem Copies.static_pair (C : Copies s T E t f) (i : Fin s) (j : Fin 3)
    (h : Set.InjOn (fun e => (t e,f e j)) (↑E)) :
    Set.InjOn (fun w : θ × (Fin 3 → Fin c) => (w.1,w.2 j)) (↑T) := by
  obtain ⟨φ,hφ⟩ := C.lift_edges i
  intro a ha b hb he
  let a' : ↑T := ⟨a,ha⟩
  let b' : ↑T := ⟨b,hb⟩
  have htag : a.1=b.1 := congrArg (fun p : θ × Fin c => p.1) he
  have hu : feature T ha j=feature T hb j := Subtype.ext (congrArg Prod.snd he)
  have eq1 := (hφ a').1.trans (htag.trans (hφ b').1.symm)
  have eq2 : f (φ a').val j=f (φ b').val j := by
    rw [(hφ a').2,(hφ b').2]
    exact congrArg (fun v => C.label (i,v)) hu
  exact congrArg Subtype.val (φ.injective (Subtype.ext (h (φ a').prop (φ b').prop (Prod.ext eq1 eq2))))

/-- Two-red pair-index uniqueness passes back to the exact copied pattern. -/
theorem Copies.dynamic_pair (C : Copies s T E t f) (i : Fin s) (j l : Fin 3)
    (h : Set.InjOn (fun e => (f e j,f e l)) (↑E)) :
    Set.InjOn (fun w : θ × (Fin 3 → Fin c) => (w.2 j,w.2 l)) (↑T) := by
  obtain ⟨φ,hφ⟩ := C.lift_edges i
  intro a ha b hb he
  let a' : ↑T := ⟨a,ha⟩
  let b' : ↑T := ⟨b,hb⟩
  have eq (v : Fin 3) (hv : a.2 v=b.2 v) : f (φ a').val v=f (φ b').val v := by
    rw [(hφ a').2,(hφ b').2]
    exact congrArg (fun u => C.label (i,u)) (Subtype.ext hv)
  exact congrArg Subtype.val (φ.injective (Subtype.ext (h (φ a').prop (φ b').prop
    (Prod.ext (eq _ (congrArg Prod.fst he)) (eq _ (congrArg Prod.snd he))))))

end Erdos101.Blocks25

#print axioms Erdos101.Multicopy25.windows_bundle
#print axioms Erdos101.Multicopy25.rich_static
#print axioms Erdos101.Blocks25.Copies.recode
#print axioms Erdos101.Blocks25.Copies.static_pair
#print axioms Erdos101.Blocks25.Copies.dynamic_pair
