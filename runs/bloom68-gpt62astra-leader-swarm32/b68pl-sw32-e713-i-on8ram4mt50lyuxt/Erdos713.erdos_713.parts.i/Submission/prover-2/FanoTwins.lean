import Mathlib

namespace Erdos713.FanoTwins

abbrev Co (K : Type*) := K × K
variable {K : Type*} [Field K]

def Inc (p l : Co K) : Prop := p.2 = l.1*p.1+l.2

private lemma x_ne {p q l : Co K} (h : p ≠ q) (a : Inc p l) (b : Inc q l) : p.1 ≠ q.1 := by
  intro e
  exact h (Prod.ext e (by rw [show p.2 = _ from a, e, ← b]))

private lemma slope_ne {l m p : Co K} (h : l ≠ m) (a : Inc p l) (b : Inc p m) : l.1 ≠ m.1 := by
  intro e; apply h; apply Prod.ext e
  unfold Inc at a b; rw [e] at a; exact add_left_cancel (a.symm.trans b)

private lemma uniqJoin {p q l m : Co K} (hp : p ≠ q) (a : Inc p l) (b : Inc q l)
    (c : Inc p m) (d : Inc q m) : l=m := by
  have h := x_ne hp a b
  unfold Inc at a b c d
  have hh : (p.1-q.1)*(l.1-m.1)=0 := by linear_combination c - a - d + b
  obtain g | g := mul_eq_zero.mp hh
  · exact False.elim (h (sub_eq_zero.mp g))
  · have fg := sub_eq_zero.mp g
    apply Prod.ext fg; rw [fg] at a; exact add_left_cancel (a.symm.trans c)

private lemma uniqMeet {p q l m : Co K} (hl : l ≠ m) (a : Inc p l) (b : Inc p m)
    (c : Inc q l) (d : Inc q m) : p=q := by
  by_contra h; exact hl (uniqJoin h a c b d)

/-- Four distinct labels in a complete quadrangle cannot have the first two corner projections
coincident if each projected point and line has at most two representatives. -/
private lemma splitCorner {A B C D Y Z AC AD BC BD : Co K}
    (ac1 : Inc A AC) (ac2 : Inc C AC) (ac3 : Inc Y AC)
    (ad1 : Inc A AD) (ad2 : Inc D AD) (ad3 : Inc Z AD)
    (bc1 : Inc B BC) (bc2 : Inc C BC) (bc3 : Inc Z BC)
    (bd1 : Inc B BD) (bd2 : Inc D BD) (bd3 : Inc Y BD)
    (noABC : A=B → A≠C) (noABD : A=B → A≠D) (noAYZ : A=Y → A≠Z)
    (noACBDB : AC=BC → AC≠BD) : A ≠ B := by
  intro h; have hc := noABC h; have hd := noABD h
  subst B
  have h1 := uniqJoin hc ac1 ac2 bc1 bc2
  have h2 := uniqJoin hd ad1 ad2 bd1 bd2
  have h3 := noACBDB h1
  have hy : A=Y := uniqMeet h3 ac1 bd1 ac3 bd3
  have hz : A=Z := uniqMeet h3 ac1 bd1 (h1 ▸ bc3) (h2 ▸ ad3)
  exact noAYZ hy hz

/-- In a projective chart, two point-pair lines sharing a corner have different projections
or the triple of pair lines coincide. -/
private lemma splitLines {p q l m u : Co K} (hp : p≠q)
    (a : Inc p l) (b : Inc q m) (c : Inc p u) (d : Inc q u)
    (hh : l=m → l≠u) : l≠m := by
  intro h; subst m; exact (hh rfl) (uniqJoin hp a b c d)

private def detA (p q r : Co K) := (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2)

private lemma det_ne_zero {p q r l m : Co K} (hpq : p≠q) (hpr : p≠r) (hl : l≠m)
    (a : Inc p l) (b : Inc q l) (c : Inc p m) (d : Inc r m) : detA p q r ≠ 0 := by
  have hp := x_ne hpq a b
  have hq := x_ne hpr c d
  have hm := slope_ne hl a c
  have : detA p q r=(q.1-p.1)*(r.1-p.1)*(m.1-l.1) := by
    unfold detA Inc at *
    linear_combination (q.1 - p.1) * (d - c) - (r.1 - p.1) * (b - a)
  rw [this]; exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp.symm) (sub_ne_zero.mpr hq.symm)) (sub_ne_zero.mpr hm.symm)

-- Homogeneous weighted coordinates on two disjoint opposite sides.
private lemma weightedMeet {p q r s m : Co K} {l l' : Co K} (h : l≠l')
    {a b c d : K} (w : a+b+c+d = 0) (x : a*p.1+b*q.1+c*r.1+d*s.1=0)
    (y : a*p.2+b*q.2+c*r.2+d*s.2=0)
    (hp : Inc p l) (hq : Inc q l) (hr : Inc r l') (hs : Inc s l') (hm : Inc m l) (hn : Inc m l') :
    (a+b)*m.1 = a*p.1+b*q.1 ∧ (a+b)*m.2 = a*p.2+b*q.2 := by
  have hl := slope_ne h hm hn
  unfold Inc at *
  have eqx : (l.1-l'.1)*((a+b)*m.1-(a*p.1+b*q.1)) = 0 := by
    linear_combination (a+b)*(hn-hm) + a*hp + b*hq + c*hr + d*hs - y + l'.1*x + l'.2*w
  have gx := sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hl) eqx)
  exact ⟨gx, by linear_combination (a+b)*hm - a*hp - b*hq + l.1*gx⟩

/-- Fano's complete-quadrangle identity: a third diagonal join is redundant in characteristic two. -/
private lemma fano_identity [CharP K 2] {A B C D X Y Z AB AC AD BC BD CD XY : Co K}
    (hlX : AB≠CD) (hlY : AC≠BD) (hlZ : AD≠BC) (hBC : BC≠BD)
    (hpBC : B≠C) (hpBD : B≠D) (hpAD : A≠D)
    (ab1 : Inc A AB) (ab2 : Inc B AB) (ab3 : Inc X AB)
    (ac1 : Inc A AC) (ac2 : Inc C AC) (ac3 : Inc Y AC)
    (ad1 : Inc A AD) (ad2 : Inc D AD) (ad3 : Inc Z AD)
    (bc1 : Inc B BC) (bc2 : Inc C BC) (bc3 : Inc Z BC)
    (bd1 : Inc B BD) (bd2 : Inc D BD) (bd3 : Inc Y BD)
    (cd1 : Inc C CD) (cd2 : Inc D CD) (cd3 : Inc X CD)
    (xy1 : Inc X XY) (xy2 : Inc Y XY) : Inc Z XY := by
  let a := detA B C D
  let b := -(detA A C D)
  let c := detA A B D
  let d := -(detA A B C)
  have w : a+b+c+d=0 := by dsimp [a,b,c,d,detA]; ring
  have x : a*A.1+b*B.1+c*C.1+d*D.1 = 0 := by dsimp [a,b,c,d,detA]; ring
  have y : a*A.2+b*B.2+c*C.2+d*D.2 = 0 := by dsimp [a,b,c,d,detA]; ring
  have ⟨hxX,hyX⟩ := weightedMeet hlX w x y ab1 ab2 cd1 cd2 ab3 cd3
  have ⟨hxY,hyY⟩ := weightedMeet (a:=a) (b:=c) (c:=b) (d:=d) hlY
    (by linear_combination w) (by convert x using 1; ring)
    (by convert y using 1; ring) ac1 ac2 bd1 bd2 ac3 bd3
  have ⟨hxZ,hyZ⟩ := weightedMeet (a:=a) (b:=d) (c:=b) (d:=c) hlZ
    (by linear_combination w) (by convert x using 1; ring)
    (by convert y using 1; ring) ad1 ad2 bc1 bc2 ad3 bc3
  have ha : a ≠ 0 := det_ne_zero hpBC hpBD hBC bc1 bc2 bd1 bd2
  have hw : a+d ≠ 0 := by
    intro e
    have bad : a*(D.1-A.1)=0 := by linear_combination hxZ + (D.1-Z.1)*e
    exact x_ne hpAD ad1 ad2 (sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero ha bad)).symm
  have htwo : (2:K)=0 := by exact CharP.cast_eq_zero K 2
  unfold Inc at xy1 xy2 ⊢
  apply (mul_left_cancel₀ hw)
  linear_combination hyX + hyY + hyZ - XY.1*(hxX + hxY + hxZ) - (a+b)*xy1 - (a+c)*xy2 + y - XY.1*x - XY.2*w + a*(A.2-XY.1*A.1-XY.2)*htwo

/-- The incidence list of the non-Fano gadget: corners A,B,C,D, opposite side intersections
X,Y,Z, then three independent diagonal joins. -/
def rows : Fin 9 → Finset (Fin 7) :=
  ![{0, 1, 4}, {0, 2, 5}, {0, 3, 6}, {1, 2, 6}, {1, 3, 5}, {2, 3, 4}, {4, 5}, {4, 6}, {5, 6}]

/-- No value has three different preimages. -/
def Fib₂ {V W : Type*} (f : V → W) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i = f j → f i ≠ f k

set_option maxHeartbeats 2000000 in
/-- Even when each affine point and line is allowed two representatives, a copy of non-Fano
cannot be projected into a field plane of characteristic two. -/
theorem no_proj [CharP K 2] (p : Fin 7 → Co K) (l : Fin 9 → Co K) (hp : Fib₂ p) (hl : Fib₂ l)
    (h : ∀ i j, i ∈ rows j → Inc (p i) (l j)) : False := by
  have iABA := h 0 0 (by decide)
  have iABB := h 1 0 (by decide)
  have iABX := h 4 0 (by decide)
  have iACA := h 0 1 (by decide)
  have iACC := h 2 1 (by decide)
  have iACY := h 5 1 (by decide)
  have iADA := h 0 2 (by decide)
  have iADD := h 3 2 (by decide)
  have iADZ := h 6 2 (by decide)
  have iBCB := h 1 3 (by decide)
  have iBCC := h 2 3 (by decide)
  have iBCZ := h 6 3 (by decide)
  have iBDB := h 1 4 (by decide)
  have iBDD := h 3 4 (by decide)
  have iBDY := h 5 4 (by decide)
  have iCDC := h 2 5 (by decide)
  have iCDD := h 3 5 (by decide)
  have iCDX := h 4 5 (by decide)
  have iXYX := h 4 6 (by decide)
  have iXYY := h 5 6 (by decide)
  have iXZX := h 4 7 (by decide)
  have iXZZ := h 6 7 (by decide)
  have iYZY := h 5 8 (by decide)
  have iYZZ := h 6 8 (by decide)
  have pAB : (p 0) ≠ (p 1) := splitCorner
    iACA iACC iACY iADA iADD iADZ iBCB iBCC iBCZ iBDB iBDD iBDY
    (hp 0 1 2 (by decide) (by decide) (by decide)) (hp 0 1 3 (by decide) (by decide) (by decide)) (hp 0 5 6 (by decide) (by decide) (by decide)) (hl 1 3 4 (by decide) (by decide) (by decide))
  have pAC : (p 0) ≠ (p 2) := splitCorner
    iABA iABB iABX iADA iADD iADZ iBCC iBCB iBCZ iCDC iCDD iCDX
    (hp 0 2 1 (by decide) (by decide) (by decide)) (hp 0 2 3 (by decide) (by decide) (by decide)) (hp 0 4 6 (by decide) (by decide) (by decide)) (hl 0 3 5 (by decide) (by decide) (by decide))
  have pAD : (p 0) ≠ (p 3) := splitCorner
    iABA iABB iABX iACA iACC iACY iBDD iBDB iBDY iCDD iCDC iCDX
    (hp 0 3 1 (by decide) (by decide) (by decide)) (hp 0 3 2 (by decide) (by decide) (by decide)) (hp 0 4 5 (by decide) (by decide) (by decide)) (hl 0 4 5 (by decide) (by decide) (by decide))
  have pBC : (p 1) ≠ (p 2) := splitCorner
    iABB iABA iABX iBDB iBDD iBDY iACC iACA iACY iCDC iCDD iCDX
    (hp 1 2 0 (by decide) (by decide) (by decide)) (hp 1 2 3 (by decide) (by decide) (by decide)) (hp 1 4 5 (by decide) (by decide) (by decide)) (hl 0 1 5 (by decide) (by decide) (by decide))
  have pBD : (p 1) ≠ (p 3) := splitCorner
    iABB iABA iABX iBCB iBCC iBCZ iADD iADA iADZ iCDD iCDC iCDX
    (hp 1 3 0 (by decide) (by decide) (by decide)) (hp 1 3 2 (by decide) (by decide) (by decide)) (hp 1 4 6 (by decide) (by decide) (by decide)) (hl 0 2 5 (by decide) (by decide) (by decide))
  have pCD : (p 2) ≠ (p 3) := splitCorner
    iACC iACA iACY iBCC iBCB iBCZ iADD iADA iADZ iBDD iBDB iBDY
    (hp 2 3 0 (by decide) (by decide) (by decide)) (hp 2 3 1 (by decide) (by decide) (by decide)) (hp 2 5 6 (by decide) (by decide) (by decide)) (hl 1 2 4 (by decide) (by decide) (by decide))
  have sABAC : (l 0) ≠ (l 1) := splitLines
    pBC iABB iACC iBCB iBCC (hl 0 1 3 (by decide) (by decide) (by decide))
  have sABAD : (l 0) ≠ (l 2) := splitLines
    pBD iABB iADD iBDB iBDD (hl 0 2 4 (by decide) (by decide) (by decide))
  have sABBC : (l 0) ≠ (l 3) := splitLines
    pAC iABA iBCC iACA iACC (hl 0 3 1 (by decide) (by decide) (by decide))
  have sABBD : (l 0) ≠ (l 4) := splitLines
    pAD iABA iBDD iADA iADD (hl 0 4 2 (by decide) (by decide) (by decide))
  have sACAD : (l 1) ≠ (l 2) := splitLines
    pCD iACC iADD iCDC iCDD (hl 1 2 5 (by decide) (by decide) (by decide))
  have sACBC : (l 1) ≠ (l 3) := splitLines
    pAB iACA iBCB iABA iABB (hl 1 3 0 (by decide) (by decide) (by decide))
  have sACCD : (l 1) ≠ (l 5) := splitLines
    pAD iACA iCDD iADA iADD (hl 1 5 2 (by decide) (by decide) (by decide))
  have sADBD : (l 2) ≠ (l 4) := splitLines
    pAB iADA iBDB iABA iABB (hl 2 4 0 (by decide) (by decide) (by decide))
  have sADCD : (l 2) ≠ (l 5) := splitLines
    pAC iADA iCDC iACA iACC (hl 2 5 1 (by decide) (by decide) (by decide))
  have sBCBD : (l 3) ≠ (l 4) := splitLines
    pCD iBCC iBDD iCDC iCDD (hl 3 4 5 (by decide) (by decide) (by decide))
  have sBCCD : (l 3) ≠ (l 5) := splitLines
    pBD iBCB iCDD iBDB iBDD (hl 3 5 4 (by decide) (by decide) (by decide))
  have sBDCD : (l 4) ≠ (l 5) := splitLines
    pBC iBDB iCDC iBCB iBCC (hl 4 5 3 (by decide) (by decide) (by decide))
  have sABCD : (l 0) ≠ (l 5) := by
    intro hh
    exact sABAC (uniqJoin pAC iABA (hh.symm ▸ iCDC) iACA iACC)
  have sACBD : (l 1) ≠ (l 4) := by
    intro hh
    exact sABAC.symm (uniqJoin pAB iACA (hh.symm ▸ iBDB) iABA iABB)
  have sADBC : (l 2) ≠ (l 3) := by
    intro hh
    exact sABAD.symm (uniqJoin pAB iADA (hh.symm ▸ iBCB) iABA iABB)
  have pXY : (p 4) ≠ (p 5) := by
    intro hh
    have ha := uniqMeet sABAC iABA iACA iABX (hh.symm ▸ iACY)
    have hb := uniqMeet sBDCD.symm iCDD iBDD iCDX (hh.symm ▸ iBDY)
    exact pAD (ha.trans hb.symm)
  have pXZ : (p 4) ≠ (p 6) := by
    intro hh
    have ha := uniqMeet sABAD iABA iADA iABX (hh.symm ▸ iADZ)
    have hb := uniqMeet sBCCD.symm iCDC iBCC iCDX (hh.symm ▸ iBCZ)
    exact pAC (ha.trans hb.symm)
  have pYZ : (p 5) ≠ (p 6) := by
    intro hh
    have ha := uniqMeet sACAD iACA iADA iACY (hh.symm ▸ iADZ)
    have hb := uniqMeet sBCBD.symm iBDB iBCB iBDY (hh.symm ▸ iBCZ)
    exact pAB (ha.trans hb.symm)
  have hZ := fano_identity sABCD sACBD sADBC sBCBD pBC pBD pAD
    iABA iABB iABX iACA iACC iACY iADA iADD iADZ iBCB iBCC iBCZ iBDB iBDD iBDY iCDC iCDD iCDX iXYX iXYY
  have la := uniqJoin pXZ iXYX hZ iXZX iXZZ
  have lb := uniqJoin pYZ iXYY hZ iYZY iYZZ
  exact (hl 6 7 8 (by decide) (by decide) (by decide)) la lb

/-- Simple graph encoding the non-Fano incidence pattern. -/
def N : SimpleGraph (Fin 7 ⊕ Fin 9) where
  Adj x y := match x,y with
    | .inl p, .inr l | .inr l, .inl p => p ∈ rows l
    | _,_ => False
  symm.symm := by intro a b; cases a <;> cases b <;> simp_all
  loopless.irrefl := by intro a; cases a <;> simp

/-- Polarity graph with every affine point doubled. -/
def B (K : Type*) [Field K] : SimpleGraph (Co K × Fin 2) where
  Adj x y := x ≠ y ∧ x.1.2 + y.1.2 = x.1.1 * y.1.1
  symm.symm x y h := ⟨h.1.symm, by simpa [add_comm,mul_comm] using h.2⟩
  loopless.irrefl x h := h.1 rfl

private lemma fib₂_of_inj {V W : Type*} (f : V → W × Fin 2) (h : Function.Injective f) :
    Fib₂ (fun i => (f i).1) := by
  intro i j k hij hik hjk h₁ h₂
  have a : (f i).2 ≠ (f j).2 := fun g => hij (h (Prod.ext h₁ g))
  have b : (f i).2 ≠ (f k).2 := fun g => hik (h (Prod.ext h₂ g))
  have c : (f j).2 ≠ (f k).2 := fun g => hjk (h (Prod.ext (h₁.symm.trans h₂) g))
  omega

/-- Non-Fano-freeness of the characteristic-two, doubled-polarity construction. -/
theorem B_free (K : Type*) [Field K] [CharP K 2] : N.Free (B K) := by
  rintro ⟨e⟩
  let p : Fin 7 → Co K := fun i => (e (.inl i)).1
  let l : Fin 9 → Co K := fun j => (e (.inr j)).1
  apply no_proj p l (fib₂_of_inj _ (e.injective.comp Sum.inl_injective))
                    (fib₂_of_inj _ (e.injective.comp Sum.inr_injective))
  intro i j h
  have hr : N.Adj (.inl i) (.inr j) := h
  have g : (e (.inl i)).1.2 + (e (.inr j)).1.2 = _ := (e.toHom.map_adj hr).2
  unfold Inc p l
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination g - (e (.inr j)).1.2*two


open Finset Fintype SimpleGraph
open scoped Classical

private lemma degree_lb [Fintype K] (u : Co K × Fin 2) : 2*card K-1 ≤ (B K).degree u := by
  classical
  let f : (K × Fin 2) ↪ (Co K × Fin 2) := ⟨fun v => ((v.1,u.1.1*v.1 - u.1.2),v.2),
    by intro a b h; exact Prod.ext (congrArg (·.1.1) h) (congrArg (·.2) h)⟩
  have sub : univ.map f ⊆ insert u ((B K).neighborFinset u) := by
    intro w hw
    obtain ⟨⟨x,c⟩,hx,rfl⟩ := mem_map.mp hw
    rw [mem_insert]; by_cases he : f (x,c) = u
    · exact Or.inl he
    · right; rw [mem_neighborFinset]; exact ⟨(Ne.symm he), by change u.1.2 + (u.1.1*x - u.1.2) = u.1.1*x; ring⟩
  have h := Finset.card_le_card sub
  rw [card_map, card_univ, card_prod, Fintype.card_fin, card_insert_of_notMem (by simp), card_neighborFinset_eq_degree] at h
  omega

/-- Pointwise lower on the non-Fano extremal number at `2 q²` for `q` any finite field size
of characteristic 2. -/
theorem lower [Fintype K] [CharP K 2] :
    (2*(card K)^2) * (2*card K-1) ≤ 2*extremalNumber (2*(card K)^2) N := by
  classical
  have hV : card (Co K × Fin 2) = 2*(card K)^2 := by simp [Co, pow_two, mul_comm]
  have h := Finset.sum_le_sum (s:=univ) (fun i _ => degree_lb (K:=K) i)
  rw [sum_const,card_univ, Nat.nsmul_eq_mul, hV, sum_degrees_eq_twice_card_edges] at h
  have hf := card_edgeFinset_le_extremalNumber (B_free K)
  rw [hV] at hf
  exact h.trans (by omega)


theorem lower_binary (m : ℕ) (hm : m ≠ 0) :
    (2*(2^m)^2) * (2*(2^m)-1) ≤ 2*extremalNumber (2*(2^m)^2) N := by
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  have h : Fintype.card F=2^m := (Nat.card_eq_fintype_card.symm).trans (GaloisField.card 2 m hm)
  simpa only [h] using lower (K:=F)

end Erdos713.FanoTwins
