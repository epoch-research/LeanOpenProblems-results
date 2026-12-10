import FormalConjecturesUtil

/-!
# Descriptor comb by coding large ordered digits into binary blocks

A ticket encodes the choices of all earlier branches as well as their target
colors. A new digit bounds one representative for each ticket, so every
realized test can be matched by a branch with strictly smaller new digit.
-/

namespace Erdos595.Base
universe u

private theorem wide_order (T : Type u) :
    ∃ (A : Type u) (_ : LinearOrder A), Nonempty A ∧
      ∀ f : T → A, ∃ a, ∀ t, f t < a := by
  classical
  let κ := max (Cardinal.mk T) Cardinal.aleph0
  let ell := Order.succ κ
  let o := ell.ord
  have reg : ell.IsRegular := Cardinal.isRegular_succ (le_max_right _ _)
  have size : Cardinal.mk T < o.cof := by
    rw [show o.cof = ell from reg.cof_ord]
    exact (le_max_left _ _).trans_lt (Order.lt_succ κ)
  refine ⟨o.ToType, inferInstance, ⟨Ordinal.ToType.mk ⟨0, reg.ord_pos⟩⟩, ?_⟩
  intro f
  let g (t : T) := (Ordinal.ToType.mk.symm (f t)).1
  have h : ∀ t, g t < o := fun t => (Ordinal.ToType.mk.symm (f t)).2
  let a : Set.Iio o := ⟨⨆ t, g t + 1, Ordinal.iSup_add_one_lt_of_lt_cof size h⟩
  refine ⟨Ordinal.ToType.mk a, fun t => ?_⟩
  apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
  rw [OrderIso.symm_apply_apply]
  exact Ordinal.lt_iSup_add_one g t

section Tickets
variable {J C A : Type u} [LinearOrder J] [LinearOrder A]

private abbrev Ticket (J C : Type u) := List J → J → C
private def child (u : Ticket J C) (i : J) : Ticket J C := fun path => u (i :: path)
private abbrev Stage := A × (Ticket J C → J → A)
private def Tests (c : (J → A) → (J → A) → C) (j : J)
    (old : (i : J) → i < j → Stage (J := J) (A := A) (C := C))
    (u : Ticket J C) (p : J → A) : Prop :=
  (∀ i (h : i < j), p i = (old i h).1) ∧
  ∀ i (h : i < j), c ((old i h).2 (child u i)) p = u [] i

private theorem prep [Nonempty A] (bound : ∀ f : Ticket J C → A, ∃ a, ∀ t, f t < a)
    (c : (J → A) → (J → A) → C) (j : J) (old : (i : J) → i < j → Stage) :
    ∃ v : Stage (A := A) (J := J) (C := C), (∀ u, v.2 u j < v.1) ∧
      ∀ u b, Tests c j old u b → Tests c j old u (v.2 u) := by
  classical
  let p (u : Ticket J C) : J → A := if h : ∃ b, Tests c j old u b then h.choose
    else fun _ => Classical.arbitrary A
  obtain ⟨a, ha⟩ := bound (fun u => p u j)
  refine ⟨(a,p), ha, ?_⟩
  intro u b hb
  have h : ∃ b, Tests c j old u b := ⟨b,hb⟩
  change Tests c j old u (p u)
  rw [show p u = h.choose from dif_pos h]
  exact h.choose_spec

private theorem comb [WellFoundedLT J] [Nonempty A] [Nonempty C]
    (bound : ∀ f : Ticket J C → A, ∃ a, ∀ t, f t < a)
    (c : (J → A) → (J → A) → C) : ∃ (z : J → A) (x : J → J → A),
      (∀ j, (∀ i < j, x j i = z i) ∧ x j j < z j) ∧
      ∀ i j, i < j → c (x i) (x j) = c (x i) z := by
  classical
  let F j old := (prep bound c j old).choose
  let v := wellFounded_lt.fix (C := fun _ : J => Stage (A := A) (J := J) (C := C)) F
  have hv j : (∀ u : Ticket J C, (v j).2 u j < (v j).1) ∧
      ∀ u b, Tests c j (fun i _ => v i) u b → Tests c j (fun i _ => v i) u ((v j).2 u) := by
    have e : v j = F j (fun i _ => v i) := WellFounded.fix_eq _ F j
    rw [e]
    exact (prep bound c j _).choose_spec
  let z : J → A := fun j => (v j).1
  let make (j : J) (earlier : (i : J) → i < j → Ticket J C) : Ticket J C :=
    fun path k => match path with
    | [] => if h : k < j then c ((v k).2 (earlier k h)) z else Classical.arbitrary C
    | i :: tail => if h : i < j then earlier i h tail k else Classical.arbitrary C
  let code := wellFounded_lt.fix (C := fun _ : J => Ticket J C) make
  have e (j) : code j = make j (fun i _ => code i) := WellFounded.fix_eq _ make j
  have e₀ (i j) (hij : i < j) : code j [] i = c ((v i).2 (code i)) z := by
    rw [e j]; exact dif_pos hij
  have e₁ (i j) (hij : i < j) : child (code j) i = code i := by
    funext t k
    rw [e j]; exact dif_pos hij
  let x (j : J) := (v j).2 (code j)
  have seen j : Tests c j (fun i _ => v i) (code j) z :=
    ⟨fun _ _ => rfl, fun i hij => by rw [e₀ i j hij, e₁ i j hij]⟩
  have hit j := (hv j).2 _ z (seen j)
  refine ⟨z, x, fun j => ⟨(hit j).1, (hv j).1 _⟩, fun i j hij => ?_⟩
  have h := (hit j).2 i hij
  rw [e₀ i j hij, e₁ i j hij] at h
  exact h

end Tickets

theorem exists_base (J C : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [Nonempty C] :
    ∃ (L : Type u) (_ : LinearOrder L) (lab : L → J),
      ∀ c : (L → Bool) → (L → Bool) → C, ∃ (z : L → Bool) (x : J → L → Bool) (l : J → L),
        StrictMono l ∧ (∀ j, lab (l j) = j ∧ (∀ a < l j, x j a = z a) ∧ x j (l j) = false ∧
        z (l j) = true) ∧ (∀ i j, i < j → c (x i) (x j) = c (x i) z) := by
  classical
  obtain ⟨A, lo, ne, bound⟩ := wide_order (Ticket J C)
  let L := J ×ₗ A
  let lab (l : L) := (ofLex l).1
  let enc (b : J → A) (l : L) := decide ((ofLex l).2 < b (lab l))
  refine ⟨L, inferInstance, lab, ?_⟩
  intro c
  obtain ⟨z,x,hbits,hcol⟩ := comb bound (fun a b => c (enc a) (enc b))
  let l (j : J) : L := toLex (j,x j j)
  refine ⟨enc z, fun j => enc (x j), l, fun i j hij => Prod.Lex.left _ _ hij,
    fun j => ⟨rfl, ?_, ?_, ?_⟩, hcol⟩
  · intro a ha
    rcases Prod.Lex.lt_iff.1 ha with h | ⟨he,h'⟩
    · dsimp [enc,lab]
      rw [(hbits j).1 (ofLex a).1 h]
    · change (ofLex a).1 = j at he
      change (ofLex a).2 < x j j at h'
      simp only [enc,lab,he,decide_eq_decide]
      exact ⟨fun _ => h'.trans (hbits j).2, fun _ => h'⟩
  · change decide (x j j < x j j) = false
    simp
  · change decide (x j j < z j) = true
    simp [hbits]

end Erdos595.Base
