import Submission.RealPatch24
/-! # External bad lists on the row summand of a faithful true drawing

The two incidence arguments can use different labels: the drawing sees all
vertices in `A_i ⊕ R_i`, while plane trajectories depend only on moving row
IDs in the ultraproduct of `R_i`. The output can be transported further along
ANY function of that limiting row ID and ANY injective static chart.
-/
noncomputable section
namespace Erdos101.RealPatch24
open Filter Finset MotionCommon24 ExternalPatch24 HereditaryCut
variable {I S X Y α : Type*} {U : Ultrafilter I} {A R E : I → Type*}

/-- Untagging a row vertex after passage to the spatial index ultraproduct.
The arbitrary value for a vertex in the other summand is never inspected on a
genuine row. -/
def takeRow [∀ i, Nonempty (R i)] : (U : Filter I).Product (fun i => A i ⊕ R i) → (U : Filter I).Product R :=
  Quotient.map (fun f i => (f i).elim (fun _ => Classical.choice inferInstance) id)
    (fun f g (h : ∀ᶠ i in U, f i=g i) => h.mono fun i he => congrArg
       (fun z : A i ⊕ R i => z.elim (fun _ => Classical.choice inferInstance) id) he)

@[simp] theorem takeRow_inr [∀ i, Nonempty (R i)] (f : ∀ i, R i) :
    takeRow (A:=A) (U:=U) (ID U (fun i => Sum.inr (f i))) = ID U f := rfl

/-- Sharpened consumer: all slot coordinates can be read in an arbitrary
injective static chart (e.g. a fixed invertible shear of the constant-field
coordinates). No finite-template meaning of the new chart is necessary. -/
theorem escapable_sum [Fintype S] [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    [∀ i, Nonempty (R i)] [∀ i, Nonempty (E i)] (H : Pts U A X)
    (a : ∀ i, E i → A i) (r : S → ∀ i, E i → R i) (F : ∀ i, Finset (E i))
    (p : ∀ i, A i ⊕ R i → P) (pkt : ∀ i, E i → Finset (A i ⊕ R i))
    {K : ℕ} (hK : 0<K) (hn : ∀ m, ∀ᶠ i in U, m ≤ Fintype.card (A i ⊕ R i))
    (hd : ∀ᶠ i in U, (Fintype.card (A i ⊕ R i))^2 ≤ K*(F i).card)
    (hreal : ∀ᶠ i in U, Function.Injective (p i) ∧ ((F i):Set _).InjOn (pkt i) ∧
      ∀ e ∈ F i, (pkt i e).card=4 ∧ (∀ s, Sum.inr (r s i e) ∈ pkt i e) ∧
        ∀ v ∈ pkt i e, ∀ w ∈ pkt i e, v≠w → ∀ z, z∈pkt i e ↔ bracket (p i v) (p i w) (p i z)=0)
    (hpair : ∀ᶠ i in U, ∀ s, ((F i):Set _).InjOn (fun e => (a i e, (Sum.inr (r s i e):A i ⊕ R i))))
    (shear : X → Y) (hi : Function.Injective shear) (label : (U : Filter I).Product R → α) :
    ∀ D : ℕ, ∀ bad : α → Finset Y, (∀ l, (bad l).card ≤ D) →
      ∃ e : ∀ i, E i, (∀ᶠ i in U, e i∈F i) ∧
        ∀ s, shear (H.p (fun i => a i (e i))) ∉ bad (label (ID U (fun i => r s i (e i)))) := by
  intro D bad hb
  let H' : Pts U A Y := ⟨shear ∘ H.p, fun a b h => H.sep a b (hi h)⟩
  exact real_escape H' a (fun s i e => Sum.inr (r s i e)) F p pkt hK hn hd hreal hpair
    (fun _ w => bad (label (takeRow w))) D (fun _ w => hb _)

/-- In the visiting branch the fixed pair of distinguished slots can be placed
first without changing the template, the finite density, or a single chart. -/
theorem pair_permutation (u v : Fin 3) (h : u ≠ v) : ∃ ρ : Equiv.Perm (Fin 3), ρ 0 = u ∧ ρ 1 = v := by
  revert u v
  decide
end Erdos101.RealPatch24

/- Restricted-density version for a full panel realization. -/
noncomputable section
namespace Erdos101.RealPatch24
open Filter Finset MotionCommon24 ExternalPatch24 HereditaryCut
variable {I S X Y α : Type*} {U : Ultrafilter I} {A R E : I → Type*}

/-- All exact trace tests may be certified on a full host (by `Panel.real_packet`),
then ANY dense retained subpattern in that host inherits the external-list escape.
The size parameter n need not be the actual number of all vertex labels. -/
theorem from_panel [Fintype S] [∀ i, Fintype (A i)] [∀ i,Fintype (R i)] [∀ i, Nonempty (R i)] [∀ i, Nonempty (E i)]
    (H : Pts U A X) (a : ∀ i, E i → A i) (r : S → ∀ i, E i → R i) (full keep : ∀ i, Finset (E i))
    (p : ∀ i, A i ⊕ R i → P) (pkt : ∀ i, E i → Finset (A i ⊕ R i))
    {K C : ℕ} (hK : 0<K) (hC : 0<C) (n : I → ℕ)
    (hn : ∀ m, ∀ᶠ i in U, m ≤ Fintype.card (A i ⊕ R i))
    (size : ∀ᶠ i in U, Fintype.card (A i ⊕ R i) ≤ C*n i)
    (hd : ∀ᶠ i in U, keep i ⊆ full i ∧ (n i)^2 ≤ K*(keep i).card)
    (hreal : ∀ᶠ i in U, Function.Injective (p i) ∧ ((full i):Set _).InjOn (pkt i) ∧
      ∀ e ∈ full i, (pkt i e).card=4 ∧ (∀ s, Sum.inr (r s i e) ∈ pkt i e) ∧
        ∀ v ∈ pkt i e, ∀ w ∈ pkt i e, v≠w → ∀ z, z∈pkt i e ↔ bracket (p i v) (p i w) (p i z)=0)
    (hpair : ∀ᶠ i in U, ∀ s, ((full i):Set _).InjOn (fun e => (a i e,(Sum.inr (r s i e) : A i ⊕ R i))))
    (shear : X → Y) (hi : Function.Injective shear) (label : (U:Filter I).Product R → α) :
    ∀ D : ℕ, ∀ bad : α → Finset Y, (∀ l, (bad l).card ≤ D) →
      ∃ e : ∀ i, E i, (∀ᶠ i in U, e i∈keep i) ∧
        ∀ s, shear (H.p (fun i => a i (e i))) ∉ bad (label (ID U (fun i => r s i (e i)))) := by
  apply escapable_sum H a r keep p pkt (K := C^2*K) (by positivity) hn _ _ _ shear hi label
  · filter_upwards [size,hd] with i hs h
    calc _ ≤ (C*n i)^2 := Nat.pow_le_pow_left hs _
         _ = C^2 * n i^2 := mul_pow ..
         _ ≤ _ := (Nat.mul_le_mul_left _ h.2).trans_eq (mul_assoc ..).symm
  · exact (hd.and hreal).mono fun i ⟨ht,hr⟩ => ⟨hr.1,hr.2.1.mono ht.1,fun e he => hr.2.2 e (ht.1 he)⟩
  · exact (hd.and hpair).mono fun i ⟨ht,hp⟩ s => (hp s).mono ht.1

/-- A static shear needs no algebraic or reality assumption on its parameter. -/
theorem shear_constant_inj {K : Type*} [Ring K] (c : K) : Function.Injective (fun z : K × K => (z.1 - c*z.2,z.2)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  change y=v at h2
  change x-c*y=u-c*v at h1
  subst v
  exact Prod.ext (sub_left_inj.mp h1) rfl
end Erdos101.RealPatch24
