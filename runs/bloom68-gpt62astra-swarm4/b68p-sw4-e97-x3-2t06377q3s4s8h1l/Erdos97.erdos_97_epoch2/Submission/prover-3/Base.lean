import Submission.Digits

/-! The directed regular middle-layer incidence graph on fifteen labels. -/
namespace Erdos97.Base
open Finset
noncomputable section
abbrev D := Fin 15
abbrev Lower := {s : Finset D // s.card = 7}
abbrev Upper := {s : Finset D // s.card = 8}
abbrev I := Lower ⊕ Upper
abbrev E := {e : Lower × D // e.2 ∉ e.1.val}

instance : Nonempty I := ⟨Sum.inl ⟨Finset.Iio 7, by simp⟩⟩

def side : I → Bool := Sum.elim (fun _ => false) (fun _ => true)
def x : I → ℝ := Sum.elim (fun s => Digits.x s.val) (fun s => Digits.x s.val)
def w : I → ℝ := Sum.elim (fun s => -Digits.w s.val) (fun s => Digits.w s.val)

def low (e : E) : I := Sum.inl e.val.1
def topSet (e : E) : Upper := ⟨insert e.val.2 e.val.1.val, by simp [e.prop, e.val.1.prop]⟩
def high (e : E) : I := Sum.inr (topSet e)
private def tot (s : Finset D) : ℕ := ∑ j ∈ s, j.val
private def rk (s : Finset D) (j : D) : ℕ := (s.filter (· < j)).card
private def parity (e : E) : ℕ := (tot (topSet e).val + rk (topSet e).val e.val.2) % 2
def a (e : E) : I := if parity e = 0 then low e else high e
def b (e : E) : I := if parity e = 0 then high e else low e

lemma ne (e : E) : a e ≠ b e := by
  by_cases h : parity e = 0 <;> simp [a,b,low,high,h]

private lemma fromEnds (e d : E) (hl : low e = low d) (hh : high e = high d) : e=d := by
  have hL : e.val.1 = d.val.1 := Sum.inl.inj hl
  have hU : topSet e = topSet d := Sum.inr.inj hh
  have hsets := congrArg Subtype.val hU
  change insert e.val.2 e.val.1.val = insert d.val.2 d.val.1.val at hsets
  have hmem : e.val.2 ∈ insert d.val.2 d.val.1.val := hsets ▸ mem_insert_self ..
  apply Subtype.ext; apply Prod.ext hL
  exact (mem_insert.mp hmem).resolve_right (hL ▸ e.prop)

lemma simple (e d : E) : ((a e=a d ∧ b e=b d) ∨ (a e=b d ∧ b e=a d)) → e=d := by
  intro H
  apply fromEnds e d <;>
    by_cases h : parity e = 0 <;> by_cases h' : parity d = 0 <;>
    simp_all [a,b,low,high]

lemma edge (e : E) : side (a e) ≠ side (b e) ∧ 0 < |x (b e)-x (a e)| ∧
    w (a e)+w (b e) = (x (b e)-x (a e))^2 := by
  have ⟨hp,hr⟩ := Digits.step _ _ e.prop
  by_cases h : parity e = 0 <;> simp [a,b,h,side,x,w,low,high,topSet] <;>
    constructor
  · exact hp.ne'
  · linarith
  · exact sub_ne_zero.mpr (sub_pos.mp hp).ne
  · nlinarith

lemma separation (i j : I) (hne : i≠j) (hs : side i=side j) :
    |w i - w j| < (3/2:ℝ)*(x i-x j)^2 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have H := Digits.gap i.val j.val (fun e => hne (congrArg Sum.inl (Subtype.ext e)))
      change |-Digits.w i.val - -Digits.w j.val| < _
      rw [neg_sub_neg,abs_sub_comm]
      exact H
    | inr j => simp [side] at hs
  | inr i =>
    cases j with
    | inl j => simp [side] at hs
    | inr j => exact Digits.gap _ _ (fun e => hne (congrArg Sum.inr (Subtype.ext e)))

private lemma rk_compl (s : Finset D) (j : D) : rk s j + rk sᶜ j = j.val := by
  have h1 : s.filter (· < j) = (Finset.Iio j).filter (· ∈ s) := by ext; simp [and_comm]
  have h2 : sᶜ.filter (· < j) = (Finset.Iio j).filter (fun x => ¬x ∈ s) := by ext; simp [and_comm]
  rw [rk,rk,h1,h2,card_filter_add_card_filter_not, Fin.card_Iio]

private lemma rk_emb (s : Finset D) (hs : s.card = 8) (t : Fin 8) :
    rk s (s.orderEmbOfFin hs t) = t.val := by
  let f := s.orderEmbOfFin hs
  have hh : s.filter (· < f t) = (Finset.Iio t).map f.toEmbedding := by
    ext p; simp only [mem_filter, mem_map, mem_Iio]
    constructor
    · rintro ⟨hp,hs'⟩
      obtain ⟨j,rfl⟩ := (s.range_orderEmbOfFin hs).symm ▸ (show p ∈ (s:Set D) from hp)
      exact ⟨j,f.lt_iff_lt.mp hs',rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨s.orderEmbOfFin_mem hs j, f.strictMono hj⟩
  exact (congrArg Finset.card hh).trans (by simp)

private def pick (u : Fin 2) (i : Fin 4) : Fin 8 := ⟨2*i.val+u.val,by omega⟩
private lemma pick_inj (u : Fin 2) : Function.Injective (pick u) := by
  intro i j h; apply Fin.ext
  have t := congrArg Fin.val h
  change 2*i.val+_ = 2*j.val+_ at t
  omega

private lemma count (p : E → Prop) [DecidablePred p] (f : Fin 4 → E)
    (hf : Function.Injective f) (hp : ∀ i, p (f i)) : 4 ≤ (univ.filter p).card := by
  simpa using (card_le_card_of_injOn (s := (univ : Finset (Fin 4))) (t := (univ.filter p)) f
    (by simpa [Set.MapsTo] using hp) hf.injOn)

private def upEdge (s : Lower) (j : {j : D // j ∈ s.valᶜ}) : E :=
  ⟨(s,j.val),mem_compl.mp j.prop⟩
private def downEdge (t : Upper) (j : {j : D // j ∈ t.val}) : E :=
  ⟨(⟨t.val.erase j.val,by rw [card_erase_of_mem j.prop,t.prop]⟩,j.val),by simp⟩
private lemma low_up (s : Lower) (j : {j : D // j ∈ s.valᶜ}) : low (upEdge s j)=Sum.inl s := rfl
private lemma top_down (t : Upper) (j : {j : D // j ∈ t.val}) : topSet (downEdge t j)=t := by
  apply Subtype.ext; exact insert_erase j.prop
private lemma up_par (s : Lower) (j : {j : D // j ∈ s.valᶜ}) :
    parity (upEdge s j) = (tot s.val + rk s.valᶜ j.val) % 2 := by
  have hj : j.val ∉ s.val := mem_compl.mp j.prop
  have htot : tot (topSet (upEdge s j)).val = j.val.val + tot s.val := sum_insert hj
  have hk : rk (topSet (upEdge s j)).val j.val = rk s.val j.val := by
    apply congrArg Finset.card
    change (insert j.val s.val).filter (·<j.val) = s.val.filter (·<j.val)
    ext k; simp; aesop
  unfold parity; rw [htot]; change (_+rk (topSet (upEdge s j)).val j.val)%2 = _
  rw [hk]; have := rk_compl s.val j.val; omega

lemma deg (v : I) : 4 ≤ (Finset.univ.filter fun e => a e=v).card := by
  cases v with
  | inl s =>
    have h8 : s.valᶜ.card=8 := by rw [card_compl,s.prop]; decide
    let u : Fin 2 := ⟨tot s.val%2, Nat.mod_lt _ (by decide)⟩
    let g := s.valᶜ.orderIsoOfFin h8
    let f (i : Fin 4) := upEdge s (g (pick u i))
    apply count _ f
    · intro i j h
      apply pick_inj u; apply g.injective; apply Subtype.ext
      exact congrArg (fun e : E => e.val.2) h
    · intro i
      have hk : rk s.valᶜ (g (pick u i)).val = 2*i.val+u.val := rk_emb _ h8 _
      have h0 : parity (f i)=0 := by
        change parity (upEdge s (g (pick u i))) = 0
        rw [up_par,hk]; dsimp [u]; omega
      rw [a,if_pos h0]; rfl
  | inr t =>
    let u : Fin 2 := ⟨1-tot t.val%2, by omega⟩
    let g := t.val.orderIsoOfFin t.prop
    let f (i : Fin 4) := downEdge t (g (pick u i))
    apply count _ f
    · intro i j h
      apply pick_inj u; apply g.injective; apply Subtype.ext
      exact congrArg (fun e : E => e.val.2) h
    · intro i
      have hk : rk t.val (g (pick u i)).val = 2*i.val+u.val := rk_emb _ t.prop _
      have h0 : parity (f i) ≠ 0 := by
        change (tot (topSet (downEdge t _)).val + rk (topSet (downEdge t _)).val (g (pick u i)).val)%2 ≠ 0
        rw [top_down,hk]; dsimp [u]; omega
      rw [a,if_neg h0]; exact congrArg Sum.inr (top_down ..)

end
end Erdos97.Base
