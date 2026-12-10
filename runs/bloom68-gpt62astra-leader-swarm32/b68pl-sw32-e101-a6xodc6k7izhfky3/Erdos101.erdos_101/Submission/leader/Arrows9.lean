import Submission.FFEnd9
import Submission.Minimum9

/-! Arrows9. -/

namespace Erdos101.Arrows9
noncomputable section
open TauCeti Finset HeightContact9 FFEnd9
open scoped Classical
abbrev Perm := Equiv.Perm (Fin 4)
abbrev Edge (J : Type*) := J × Perm × Bool

structure Quads (F A J V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  q : A → V
  ne_zero : ∀ a, q a ≠ 0
  sep : ∀ a b, a ≠ b → ∀ c : F, q a ≠ c • q b
  x : J → Fin 4 → A
  inj : ∀ e, Function.Injective (x e)
  linear : ∀ {e f : J} {i j : A}, i ≠ j → i ∈ Set.range (x e) → j ∈ Set.range (x e) →
    i ∈ Set.range (x f) → j ∈ Set.range (x f) → e=f
  a : J → Perm → F
  b : J → Perm → F
  rule : ∀ j (s : Perm), q (x j (s 0)) = a j s • q (x j (s 1)) + b j s • q (x j (s 2))

namespace Quads
variable {F A J V : Type*} [Field F] [AddCommGroup V] [Module F V] (W : Quads F A J V)
variable {d : ℕ}

def src (e : Edge J) := W.x e.1 (e.2.1 0)
def tgt (e : Edge J) := W.x e.1 (e.2.1 (if e.2.2 then 2 else 1))
def tag (e : Edge J) := W.x e.1 (e.2.1 (if e.2.2 then 1 else 2))
def gain (e : Edge J) : F := if e.2.2 then W.b e.1 e.2.1 else W.a e.1 e.2.1
def other (e : Edge J) : F := if e.2.2 then W.a e.1 e.2.1 else W.b e.1 e.2.1

lemma distinct (e : Edge J) : W.src e ≠ W.tgt e ∧ W.src e ≠ W.tag e ∧ W.tgt e ≠ W.tag e := by
  have hinj := (W.inj e.1).comp e.2.1.injective
  dsimp only [src,tgt,tag]
  cases e.2.2 <;> exact ⟨hinj.ne (by decide),hinj.ne (by decide),hinj.ne (by decide)⟩

lemma gain_rule (e : Edge J) : W.q (W.src e) = W.gain e • W.q (W.tgt e) + W.other e • W.q (W.tag e) := by
  obtain ⟨j,s,c⟩ := e
  cases c <;> simpa [src,tgt,tag,gain,other,add_comm] using W.rule j s

lemma gains_nonzero (e : Edge J) : W.gain e ≠ 0 ∧ W.other e ≠ 0 := by
  have h := W.gain_rule e
  constructor <;> intro hz
  · rw [hz,zero_smul,zero_add] at h; exact W.sep _ _ (W.distinct e).2.1 _ h
  · rw [hz,zero_smul,add_zero] at h; exact W.sep _ _ (W.distinct e).1 _ h

def arrows (U : V ≃ₗ[F] (Fin d → F)) : Arrows F A (Edge J) J d where
  x i := U (W.q i)
  nonzero i := (map_ne_zero_iff U U.injective).mpr (W.ne_zero i)
  pairs i j hij := by
    apply (Projection9.independent_pair_iff_wedge ![U (W.q i), U (W.q j)]).mp
    apply (LinearIndependent.pair_iff' ((map_ne_zero_iff U U.injective).mpr (W.ne_zero i))).mpr
    intro c hc; apply W.sep j i hij.symm c
    apply U.injective; rw [map_smul]; exact hc.symm
  src := W.src
  tgt := W.tgt
  tag := W.tag
  host := Prod.fst
  g e := Units.mk0 (W.gain e) (W.gains_nonzero e).1
  c e := (Units.mk0 (W.other e) (W.gains_nonzero e).2)⁻¹
  rel e := by
    change U (W.q (W.tag e)) = (W.other e)⁻¹ • (U (W.q (W.src e)) - W.gain e • U (W.q (W.tgt e)))
    rw [W.gain_rule e,map_add,map_smul,map_smul,add_sub_cancel_left,inv_smul_smul₀ (W.gains_nonzero e).2]
  st e := (W.distinct e).1
  sb e := (W.distinct e).2.1
  tb e := (W.distinct e).2.2

private theorem bounded [Fintype J] [DecidableEq A] (f g : Edge J → A) (hne : ∀ e, f e ≠ g e)
    (hf : ∀ e, f e ∈ Set.range (W.x e.1)) (hg : ∀ e, g e ∈ Set.range (W.x e.1)) (z : A×A) :
    (univ.filter fun e => (f e, g e) = z).card ≤ 48 := by
  have h := card_le_card_of_injOn (t:=univ) (fun e : Edge J => e.2) (fun _ _ => mem_univ _) (s:=univ.filter fun e => (f e, g e) = z) (by
    intro e he e' he' heq
    rw [mem_coe,mem_filter] at he he'
    have hh := he.2.trans he'.2.symm
    apply Prod.ext _ heq
    apply W.linear (hne e) (hf e) (hg e)
    · rw [show f e = f e' from congrArg Prod.fst hh]; exact hf e'
    · rw [show g e = g e' from congrArg Prod.snd hh]; exact hg e')
  simpa [Fintype.card_perm, Nat.factorial] using h

lemma loads [Fintype J] [Fintype A] [DecidableEq A] (U : V ≃ₗ[F] (Fin d → F)) : Loads (W.arrows U) 48 :=
  ⟨W.bounded W.src W.tag (fun e => (W.distinct e).2.1) (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩),
   W.bounded W.tgt W.tag (fun e => (W.distinct e).2.2) (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)⟩

section Loop
variable {k : Type*} [Field k] [Algebra k F] [Fintype A] [Fintype J] [DecidableEq J]

def loops (U : V ≃ₗ[F] (Fin d → F)) {Z : Type*} [Fintype Z] {I : Z → Type*} [∀ w, Fintype (I w)]
    (edge : ∀ w, I w → Edge J) (rot : ∀ w, Equiv.Perm (I w)) {B T : ℕ}
    (hc : ∀ w i, W.tgt (edge w i) = W.src (edge w (rot w i)))
    (ht : ∀ w, Transcendental k (∏ i, W.gain (edge w i)))
    (huse : ∀ j : J, (univ.filter fun p : Σ w, I w => (edge p.1 p.2).1 = j).card ≤ T)
    (hm : cap A ≤ B * Fintype.card Z) : Loops (k:=k) (W.arrows U) Z I B T where
  edge := edge
  rot := rot
  closed := hc
  trans w := by rw [Units.coe_prod]; exact ht w
  used e := (card_le_card (t:=univ.filter fun p : Σ w, I w => (edge p.1 p.2).1 = e.1) (by
    intro p hp; exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst (mem_filter.mp hp).2⟩)).trans (huse e.1)
  many := hm

end Loop

section Redraw
variable {k : Type*} [Field k] [Algebra k F] (hF : IsFunctionField k F) [Fintype A] [Fintype J] [DecidableEq J]

omit [Fintype A] [Fintype J] [DecidableEq J] in
lemma switched_gain (U : V ≃ₗ[F] (Fin d → F)) (u : A → Fˣ) (e : Edge J) :
    switched hF (W.arrows U) u e = RRBlocks16.height hF (((u (W.src e) : F) * W.gain e / (u (W.tgt e) : F))) := by
  let z := u (W.src e) * (W.arrows U).g e / u (W.tgt e)
  have hz : (z : F) = (u (W.src e) : F) * W.gain e / (u (W.tgt e) : F) := by
    simp only [z, Units.val_div_eq_div_val,Units.val_mul]; rfl
  rw [←hz]
  change (Divisor.degree (Divisor.poles hF z)).toNat = RRBlocks16.height hF (z : F)
  simp only [RRBlocks16.height,RRBlocks16.poleDiv_unit]

def Good (u : A → Fˣ) (s : ℕ) (P : Finset J) : Prop :=
  ∀ j ∉ P, ∀ σ : Perm, let t i := u (W.x j (σ i))
    RRBlocks16.height hF ((t 0 : F) * W.a j σ / (t 1 : F)) ≤ s ∧
      RRBlocks16.height hF ((t 0 : F) * W.b j σ / (t 2 : F)) ≤ s

omit [Fintype A] in
lemma good_badHosts (U : V ≃ₗ[F] (Fin d → F)) (u : A → Fˣ) (s : ℕ) :
    W.Good hF u s ((univ.filter (fun e => s < switched hF (W.arrows U) u e)).image (W.arrows U).host) := by
  intro j hj σ
  have h (b : Bool) : switched hF (W.arrows U) u (j,σ,b) ≤ s := by
    apply Nat.le_of_not_gt; intro he
    exact hj (mem_image.mpr ⟨(j,σ,b),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
  exact ⟨(W.switched_gain hF U u (j,σ,false)) ▸ h false,(W.switched_gain hF U u (j,σ,true)) ▸ h true⟩

theorem redraw [Nonempty (Fin d)] (U₀ U : V ≃ₗ[F] (Fin d → F)) (R K L : ℕ)
    (h : ∀ (u : A → Fˣ) (s : ℕ) (P : Finset J), L*P.card ≤ cap A → W.Good hF u s P →
      ∃ U' : V ≃ₗ[F] (Fin d → F), ∀ a, ∃ v : Fˣ, ∀ i,
        RRBlocks16.height hF ((v:F) * U' (W.q a) i) ≤ R*(s+K)) :
    Redraw hF (W.arrows U) (Minimum9.minHeight hF W.q U₀) (d*R) K L := by
  intro u s hs
  obtain ⟨U',hU'⟩ := h u s _ hs (W.good_badHosts hF U u s)
  exact (Minimum9.minHeight_le_scaled hF W.q W.ne_zero U₀ U' _ hU').trans_eq (mul_assoc ..).symm

end Redraw
end Quads
end
end Erdos101.Arrows9
