import Submission.SAT.Encoding

/-! Transfer between geometric label predicates and the privately addressed SAT atoms. -/
namespace SAT.Encoding
open Sat

/-- Encode membership in a palette, not an exact-one assignment. -/
def valuation (I : Nat → Color → Prop) : Valuation := fun k => I (k/5) (Fin.ofNat 5 k)

theorem valuation_var (I : Nat → Color → Prop) (p : Nat) (c : Color) :
    valuation I (var p c) ↔ I p c := by
  unfold valuation var
  have hd : (5*p+c.val)/5 = p := by omega
  have hm : Fin.ofNat 5 (5*p+c.val) = c := Fin.ext (by change (5*p+c.val)%5 = c.val; omega)
  rw [hd, hm]

def Anchored (L : Labels) : Prop := ∀ j b : Fin 2, L (ring 1 (Fin.ofNat 6 j.val)) (anchorColor j b)

theorem single_start {L : Labels} (hc : Covers L) (hr : Rich L) (he : Separated L)
    (ha : Anchored L) : Start 0 (valuation fun n => L (point n)) := by
  let w := valuation fun n => L (point n)
  have key (t : Fin 2) (n : Nat) (c : Color) : At w 0 t n c ↔ L (point n) c :=
    valuation_var _ _ _
  constructor
  · intro t n hn; obtain ⟨c,hc'⟩ := hc _ (point_mem _ hn); exact ⟨c,(key ..).mpr hc'⟩
  · intro _ n hn
    have hp : point n ∈ U := by simpa [point,hn,ray] using ring_mem_U (sOf n) (jOf n)
    obtain ⟨a,b,hab,h₁,h₂⟩ := hr _ hp
    exact ⟨a,b,hab,(key ..).mpr h₁,(key ..).mpr h₂⟩
  · intro t p q hp hq e c a b
    exact he _ (point_mem _ hp) _ (point_mem _ hq) e c ((key ..).mp a) ((key ..).mp b)
  · intro _ j b; apply (key ..).mpr; have H := ha j b; fin_cases j <;> exact H
  · simp

/-- The four anchor labels can always be obtained by renaming the five colors:
the sites `ring 1 0` and `ring 1 1` are joined by a nonradial unit edge. -/
theorem normalized {L : Labels} (hc : Covers L) (hr : Rich L) (he : Separated L) :
    ∃ L' : Labels, Covers L' ∧ Rich L' ∧ Separated L' ∧ Anchored L' := by
  let x := ring 1 0; let y := ring 1 1
  obtain ⟨a,b,hab,ha,hb⟩ := hr x (ring_mem_U ..)
  obtain ⟨c,d,hcd,hc',hd⟩ := hr y (ring_mem_U ..)
  have vx : x ∈ V := mem_V_iff.mpr ⟨by decide, Or.inl (ring_mem_U ..)⟩
  have vy : y ∈ V := mem_V_iff.mpr ⟨by decide, Or.inl (ring_mem_U ..)⟩
  have sep := he x vx y vy (by decide)
  have ac : a ≠ c := fun e => sep a ha (e ▸ hc')
  have ad : a ≠ d := fun e => sep a ha (e ▸ hd)
  have bc : b ≠ c := fun e => sep b hb (e ▸ hc')
  have bd : b ≠ d := fun e => sep b hb (e ▸ hd)
  let g : Fin 4 → Color := ![a,b,c,d]
  have gi : Function.Injective g := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [g]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castSucc : Fin 4 → Color) g
    (Fin.castSucc_injective _) gi
  refine ⟨fun p i => L p (σ i), ?_, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨b,hb⟩ := hc p hp; exact ⟨σ.symm b,by simpa using hb⟩
  · intro p hp; obtain ⟨u,v,huv,hu,hv⟩ := hr p hp
    exact ⟨σ.symm u,σ.symm v,fun e => huv (σ.symm.injective e),by simpa,by simpa⟩
  · intro p hp q hq e i; exact he _ hp _ hq e _
  · have h0 : σ 0 = a := hσ 0; have h1 : σ 1 = b := hσ 1
    have h2 : σ 2 = c := hσ 2; have h3 : σ 3 = d := hσ 3
    intro j k; fin_cases j <;> fin_cases k
    · exact h0.symm ▸ ha
    · exact h1.symm ▸ hb
    · exact h2.symm ▸ hc'
    · exact h3.symm ▸ hd

/-- The first three shared hexagons have representatives in copy 0, and the
last in copy 1. For auxiliary addresses the parity records the copy. -/
def global (L : Fin 2 → Labels) (n : Nat) : Color → Prop :=
  if n < 24 then if n < 18 then L 0 (ray n) else L 1 (ray (n-6))
  else L (Fin.ofNat 2 (n-24)) (point ((n-24)/2))

theorem global_addr {L : Fin 2 → Labels} (gl : Glued L) (mode : Nat) (h : mode ≠ 0)
    (t : Fin 2) (p : Nat) (c : Color) : global L (addr mode t p) c ↔ L t (point p) c := by
  by_cases hp : p < 18
  · simp only [addr,if_neg h,if_pos hp]
    have H (t : Fin 2) (i : Fin 18) : global L (6*t.val+i.val) c ↔ L t (point i.val) c := by
      have h0 := gl 0 (jOf i.val) c; have h1 := gl 1 (jOf i.val) c
      fin_cases t <;> fin_cases i <;> first | rfl | exact h0 | exact h1
    exact H t ⟨p,hp⟩
  · have h₂ : ¬ 24 + 2*p + t.val < 24 := by omega
    simp only [addr, if_neg h, if_neg hp, global, if_neg h₂]
    have ht : Fin.ofNat 2 (24 + 2*p + t.val - 24) = t := Fin.ext (by change (_ : Nat)%2 = t.val; omega)
    have hn : (24 + 2*p + t.val - 24)/2 = p := by omega
    rw [ht,hn]

theorem double_start {L : Fin 2 → Labels} (m : Fin 7) (hc : ∀ t, Covers (L t))
    (he : ∀ t, Separated (L t)) (gl : Glued L) (hp : Pattern m L) :
    Start (m.val+1) (valuation (global L)) := by
  let v := valuation (global L)
  have key (t : Fin 2) (p : Nat) (c : Color) : At v (m.val+1) t p c ↔ L t (point p) c :=
    (valuation_var ..).trans (global_addr gl _ (by omega) t p c)
  change Start (m.val+1) v
  constructor
  · intro t p hn; obtain ⟨c,h⟩ := hc t _ (point_mem _ hn); exact ⟨c,(key ..).mpr h⟩
  · simp
  · intro t p q h₁ h₂ e c a b
    exact he t _ (point_mem _ h₁) _ (point_mem _ h₂) e c ((key ..).mp a) ((key ..).mp b)
  · simp
  · intro _ t p h
    simp only [key, Nat.add_sub_cancel, Fin.ofNat_val_eq_self, point, if_pos h, ray]
    exact hp t (sOf p) (jOf p)

end SAT.Encoding
