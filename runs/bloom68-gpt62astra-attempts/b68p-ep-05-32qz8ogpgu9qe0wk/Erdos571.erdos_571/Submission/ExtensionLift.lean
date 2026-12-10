import Submission.ExtensionModel
import Submission.ExtensionShadow

/-! Lift an oriented copy in the shadow to private paths in the host. -/
namespace Ex571.Extension
noncomputable section

variable {T : Tpl} {n t k : ℕ} {V : Type} {G : SimpleGraph V}

private def forgetCopy : T.PV t → T.R ⊕ T.I := Sum.map id Prod.snd
@[simp] private theorem forget_inc (v : T.R ⊕ T.I) (i : Fin t) : forgetCopy (T.inc i v) = v := by cases v <;> rfl

private theorem copy_eq {v : T.R ⊕ T.I} {i j : Fin t} (hv : v.isRight = true)
    (h : T.inc i v = T.inc j v) : i = j := by
  rcases v with r|x
  · contradiction
  · exact congrArg Prod.fst (Sum.inr.inj h)

/-- No powered edge is repeated: after recovering the old edge, its touched
free endpoint recovers the copy. -/
private theorem copies_unique {p q : Fin t × T.E}
    (h₀ : T.inc p.1 (T.lo p.2) = T.inc q.1 (T.lo q.2))
    (h₁ : T.inc p.1 (T.hi p.2) = T.inc q.1 (T.hi q.2)) : p = q := by
  rcases p with ⟨i,e⟩; rcases q with ⟨j,f⟩
  change T.inc i (T.lo e) = T.inc j (T.lo f) at h₀
  change T.inc i (T.hi e) = T.inc j (T.hi f) at h₁
  have he : e = f := T.uniq (Prod.ext (by simpa using congrArg forgetCopy h₀) (by simpa using congrArg forgetCopy h₁))
  subst f
  have hij : i = j := (T.touched e).elim (fun h => copy_eq h h₀) (fun h => copy_eq h h₁)
  rw [hij]

private def orient (b : Bool) (x y : V) := if b then (y,x) else (x,y)
private theorem orient_inj {b : Bool} {x y x' y' : V} (h : orient b x y = orient b x' y') : x=x' ∧ y=y' := by
  cases b <;> simpa [orient, and_comm] using h

/-- The data unpacked from `Seen`, retaining its one global side swap. -/
structure ShadowCopy (T : Tpl) (t : ℕ) {V : Type} {G : SimpleGraph V} {k : ℕ} (H : Caps G k) where
  f : T.PV t ↪ Shadow.S H
  swap : Bool
  sides : ∀ v, (f v).isRight = xor (T.pc v) swap
  edges : ∀ i e, (Shadow.graph H).Adj (f (T.inc i (T.lo e))) (f (T.inc i (T.hi e)))

namespace ShadowCopy
variable {H : Caps G k} (w : ShadowCopy T t H)

def oldV : T.PV t ↪ V := w.f.trans ⟨Shadow.val H, Shadow.val_inj H⟩
def capV : Bool ↪ V where
  toFun b := Shadow.pole H (xor b w.swap)
  inj' := by
    intro a b he
    have hs := Shadow.pole_inj H he
    cases hh : w.swap <;> simpa [hh] using hs

open Classical in
private theorem old_mem (v : T.PV t) : w.oldV v ∈ H.L ∪ H.R := Shadow.val_mem H (w.f v)
open Classical in
private theorem cap_out (b : Bool) : w.capV b ∉ H.L ∪ H.R := Shadow.pole_out H _
private theorem cap_adj (v : T.PV t) : G.Adj (w.capV (T.pc v)) (w.oldV v) := by
  change G.Adj (Shadow.pole H (xor (T.pc v) w.swap)) (Shadow.val H (w.f v))
  rw [← w.sides]; exact Shadow.pole_adj H _

/-- The ordered member of `H.E` used by this powered edge (always L to R). -/
def index (p : Fin t × T.E) : V × V :=
  orient w.swap (w.oldV (T.inc p.1 (T.lo p.2))) (w.oldV (T.inc p.1 (T.hi p.2)))

private theorem shadow_pair {a b : Shadow.S H} (ha : (Shadow.graph H).Adj a b) :
    orient a.isRight (Shadow.val H a) (Shadow.val H b) ∈ H.E := by
  rcases a with x|y <;> rcases b with x'|y' <;> first | exact ha | exact ha.elim

theorem index_mem (p : Fin t × T.E) : w.index p ∈ H.E := by
  have hs : (w.f (T.inc p.1 (T.lo p.2))).isRight = w.swap := by simpa [T.clo] using w.sides (T.inc p.1 (T.lo p.2))
  unfold index; rw [← hs]; exact shadow_pair (w.edges p.1 p.2)

theorem index_inj : Function.Injective w.index := by
  intro p q h
  have h' := orient_inj h
  exact copies_unique (w.oldV.injective h'.1) (w.oldV.injective h'.2)

def middle (p : Fin t × T.E) := if w.swap then (H.mid (w.index p)).reverse else H.mid (w.index p)
private theorem middle_mem (p : Fin t × T.E) (x : V) : x ∈ w.middle p ↔ x ∈ H.mid (w.index p) := by
  cases hs : w.swap <;> simp [middle, hs]

private theorem chain (i : Fin t) (e : T.E) :
    (w.oldV (T.inc i (T.lo e)) :: w.middle (i,e) ++ [w.oldV (T.inc i (T.hi e))]).IsChain G.Adj := by
  let p := (i,e)
  have h := H.chain (w.index p) (w.index_mem p)
  cases hs : w.swap with
  | false => simpa [p, middle, index, hs, orient] using h
  | true =>
    have hr := List.isChain_reverse.mpr (h.imp (S := fun a b => G.Adj b a) (fun _ _ ha => ha.symm))
    simpa [p, middle, index, hs, orient, List.reverse_cons, List.reverse_append, List.append_assoc] using hr

/-- Reversal changes neither the private vertex set nor the absence of repeated vertices. -/
def model {H : Caps G (n+1)} (w : ShadowCopy T t H) : Model T n t G where
  oldV := w.oldV
  capV := w.capV
  mid := w.middle
  len p := by cases hs : w.swap <;> simp [middle, hs, H.len _ (w.index_mem p)]
  nodup p := by cases hs : w.swap <;> simp [middle, hs, H.nodup _ (w.index_mem p)]
  disj p q hp := by
    intro x hx hy
    exact H.privateE _ (w.index_mem p) _ (w.index_mem q) (fun he => hp (w.index_inj he))
      ((w.middle_mem p x).mp hx) ((w.middle_mem q x).mp hy)
  old_cap v b he := w.cap_out b (he ▸ w.old_mem v)
  old_mid p x hx v he := (H.privateV _ (w.index_mem p) x ((w.middle_mem p x).mp hx)).2.2 (he ▸ w.old_mem v)
  cap_mid p x hx b := by
    have hw := H.privateV _ (w.index_mem p) x ((w.middle_mem p x).mp hx)
    suffices x ≠ Shadow.pole H (xor b w.swap) from Ne.symm this
    cases (xor b w.swap) <;> first | exact hw.1 | exact hw.2.1
  chain := w.chain
  capAdj := w.cap_adj

end ShadowCopy

theorem lift_seen {H : Caps G (n+1)} {c : V → Bool} (hp : Proper G c) (ht : 0 < t) (hb : 0 < T.b)
    (hs : T.Seen t (Shadow.graph H) Sum.isRight) : (template T n).Seen t G c := by
  obtain ⟨f,b,hc,he⟩ := hs
  let w : ShadowCopy T t H := ⟨f,b,hc,he⟩
  exact w.model.seen hp ht hb

end
end Ex571.Extension
