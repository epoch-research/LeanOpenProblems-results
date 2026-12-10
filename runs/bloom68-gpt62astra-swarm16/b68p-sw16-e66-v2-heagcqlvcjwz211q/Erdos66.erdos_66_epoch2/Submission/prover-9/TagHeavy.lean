import Submission.ExportLayer

/-! # Grouping complementary mixed-radix tags for the rare-weight estimate -/
namespace Erdos66.PrimeCell.TagHeavy

open Finset
variable {T M t p : ℕ} [Fact p.Prime] {C : Type*}

/-- The complement of a low residue in its ordinary sum with another residue
uses one of two lifts. The flag identifies the correct one. -/
private lemma total_lift (A N H : ℕ) (hm : A%N=H) (ha : A < 2*N) :
    A = H + (if A<N then 0 else N) := by
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h] at hm; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega

private lemma partnerMod (t : ℕ) (h x : Fin t) : (x.val + (h-x).val) % t = h.val := by
  have : NeZero t := ⟨by have := h.isLt; omega⟩
  have hc : x+(h-x)=h := by abel
  simpa only [Fin.val_add] using congrArg Fin.val hc

/-- Four flags per shift pair suffice to isolate ordinary curvature sums and
the partner's two shift digits. -/
def key (t T M : ℕ) (_hT : 0<T) (ht : t=T*M) (h x : Fin t) : Fin M × Bool × Bool :=
  (⟨x.val/T,Nat.div_lt_of_lt_mul (ht ▸ x.isLt : x.val<T*M)⟩,
    decide ((x.val+(h-x).val)<t), decide ((x.val%T+(h-x).val%T)<T))

lemma key_spec {hT : 0<T} {ht : t=T*M} (h x y : Fin t)
    (he : key t T M hT ht h x=key t T M hT ht h y) :
    x.val/T=y.val/T ∧ (h-x).val/T=(h-y).val/T ∧
      x.val%T+(h-x).val%T=y.val%T+(h-y).val%T := by
  simp only [key,Prod.mk.injEq,Fin.mk.injEq,decide_eq_decide] at he
  have aux (z : Fin t) :
      z.val+(h-z).val = h.val+(if z.val+(h-z).val<t then 0 else t) ∧
      z.val%T+(h-z).val%T = h.val%T+(if z.val%T+(h-z).val%T<T then 0 else T) := by
    have hz := z.isLt
    have hz' := (h-z).isLt
    refine ⟨total_lift _ _ _ (partnerMod t h z) (by omega), total_lift _ _ _ ?_ ?_⟩
    · rw [←Nat.add_mod]
      have hc : z.val+(h-z).val ≡ h.val [MOD t] := (partnerMod t h z).trans (Nat.mod_eq_of_lt h.isLt).symm
      exact hc.of_dvd (ht ▸ dvd_mul_right _ _)
    · have := Nat.mod_lt z.val hT
      have := Nat.mod_lt (h-z).val hT
      omega
  obtain ⟨hx,hx'⟩ := aux x
  obtain ⟨hy,hy'⟩ := aux y
  have hi : x.val/T = y.val/T := he.1
  have hflags : (x.val+(h-x).val<t) ↔ (y.val+(h-y).val<t) := he.2.1
  have hflags' : (x.val%T+(h-x).val%T<T) ↔ (y.val%T+(h-y).val%T<T) := he.2.2
  rw [if_congr hflags rfl rfl, ←hy] at hx
  rw [if_congr hflags' rfl rfl, ←hy'] at hx'
  refine ⟨hi, Nat.eq_of_mul_eq_mul_left hT ?_, hx'⟩
  have h₁ := Nat.mod_add_div x.val T
  have h₂ := Nat.mod_add_div y.val T
  have h₃ := Nat.mod_add_div (h-x).val T
  have h₄ := Nat.mod_add_div (h-y).val T
  rw [hi] at h₁
  omega

/-- Sum bound from a uniform bound on each fixed-`key` slice. -/
lemma total_by_key {hT : 0<T} (ht : t=T*M) (h : Fin t) (w : Fin t→ℕ) (B : ℕ)
    (hw : ∀ k, ∑ x ∈ univ.filter (fun x ↦ key t T M hT ht h x=k), w x ≤ B) :
    ∑ x, w x ≤ 4*M*B := by
  rw [←sum_fiberwise univ (key t T M hT ht h) w]
  refine (sum_le_sum (fun k _ ↦ hw k)).trans ?_
  simp
  exact le_of_eq (by ring)

/-- On each slice, the graph pair formed from a digit and its complementary
tag has fixed sums for curvature and both translations. Uniform collision
bounds per ordinary curvature sum then give a uniform tiny heavy fraction. -/
theorem heavy_seq_le [Fintype C] (hT : 0 < T) (ht : t=T*M) (hp : p%2=1)
    (D : Fin t → Data p Unit) (H : ZMod p → C) (val : ℕ → ZMod p)
    (hv : ∀ i < T, val i ≠ 0) (hov : ∀ i < T, ∀ j < T, val i+val j ≠ 0)
    (hsum : ∀ i j i' j', i+j=i'+j' → val i+val j=val i'+val j')
    (hcurv : ∀ r : Fin t, (D r).a = val (r.val%T))
    (hshift : ∀ i j : Fin t, i.val/T=j.val/T → (D i).dx=(D j).dx ∧ (D i).dy=(D j).dy)
    (B n : ℕ) (c : Fin 2)
    (hc : letI := Classical.propDecidable; ∀ (h : Fin t) (P : Finset (Fin t)) (s u v : ZMod p),
      s ≠ 0 → (∀ i ∈ P, (D i).a+(D (h-i)).a=s) → Set.InjOn (fun i : Fin t ↦ i.val%T) P →
        (P.filter (fun r ↦ RootTag.Collision H (D r).a (D (h-r)).a u v)).card ≤ B)
    (h : Fin t) :
    ∑ i : Fin t, ∑ e, heavy H (D i) (D (h-i)) n c e ≤ 512*M*B := by
  classical
  let f (x : Fin t) (e : Fin 2) := heavy H (D x) (D (h-x)) n c e
  change ∑ i, ∑ e, f i e ≤ _
  rw [sum_comm]
  have hh (e : Fin 2) : ∑ i, f i e ≤ 4*M*(64*B) := by
    apply total_by_key (hT:=hT) ht h
    intro k
    let P := univ.filter (fun x ↦ key t T M hT ht h x=k)
    by_cases hP : P.Nonempty
    · obtain ⟨x,hx⟩ := hP
      let s := (D x).a + (D (h-x)).a
      have heq {z w : Fin t} (hz : z∈P) (hw : w∈P) :=
          key_spec h z w ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
      have equalS (z : Fin t) (hz : z∈P) : (D z).a+(D (h-z)).a=s := by
        dsimp [s]
        simp only [hcurv]
        exact hsum _ _ _ _ (heq hz hx).2.2
      have inj : Set.InjOn (fun z : Fin t ↦ z.val%T) P := by
        intro z hz w hw hmod
        apply Fin.ext
        have eq' := (heq hz hw).1
        have h₁ := Nat.mod_add_div z.val T
        have h₂ := Nat.mod_add_div w.val T
        change z.val%T = w.val%T at hmod
        rw [eq',hmod] at h₁
        omega
      have hs : s ≠ 0 := by
        dsimp [s]; rw [hcurv,hcurv]; exact hov _ (Nat.mod_lt _ hT) _ (Nat.mod_lt _ hT)
      have hD (z : Fin t) (hz : z∈P) : (D z).a ≠ 0 ∧ (D (h-z)).a ≠ 0 ∧ (D z).a+(D (h-z)).a=s := by
        exact ⟨hcurv z ▸ hv _ (Nat.mod_lt _ hT), hcurv (h-z) ▸ hv _ (Nat.mod_lt _ hT), equalS z hz⟩
      have hxy (z : Fin t) (hz : z∈P) : (D z).dx+(D (h-z)).dx=(D x).dx+(D (h-x)).dx ∧
              (D z).dy+(D (h-z)).dy=(D x).dy+(D (h-x)).dy := by
        have h₁ := hshift z x (heq hz hx).1
        have h₂ := hshift (h-z) (h-x) (heq hz hx).2.1
        rw [h₁.1,h₁.2,h₂.1,h₂.2]; exact ⟨rfl,rfl⟩
      exact heavy_sum_le H P D (fun z ↦ D (h-z)) s _ _ hp hs n c e hD hxy B
        (fun q ↦ hc h P s _ _ hs equalS inj)
    · change ∑ z ∈ P, f z e ≤ _
      simp [not_nonempty_iff_eq_empty.mp hP]
  refine (sum_le_sum (fun e _ ↦ hh e)).trans ?_
  simp
  exact le_of_eq (by ring)

end Erdos66.PrimeCell.TagHeavy
