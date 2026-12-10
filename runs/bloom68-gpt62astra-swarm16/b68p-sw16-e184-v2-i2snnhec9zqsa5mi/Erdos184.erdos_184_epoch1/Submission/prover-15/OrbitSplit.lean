import FormalConjecturesUtil

/-! # Splitting a permutation cycle by a transposition -/

open Equiv.Perm
open scoped Classical
namespace Erdos184.Angles

variable {X : Type*} [Fintype X]

noncomputable abbrev orbitCount (s : Equiv.Perm X) := Fintype.card (Quotient (SameCycle.setoid s))

theorem card_quot_sameCycle_mul_swap [DecidableEq X] (s : Equiv.Perm X) {a b : X}
    (hne : a ≠ b) (hab : s.SameCycle a b) : orbitCount s < orbitCount (s * Equiv.swap a b) := by
  classical
  let s' := s * Equiv.swap a b
  have moves (x : X) : s.SameCycle x (s' x) := by
    by_cases h : x = a
    · simpa [s',h] using hab.apply_right
    by_cases h' : x = b
    · simpa [s',h'] using hab.symm.apply_right
    · simpa [s',Equiv.swap_apply_of_ne_of_ne h h'] using (SameCycle.refl s x).apply_right
  have sub {x y : X} (h : s'.SameCycle x y) : s.SameCycle x y := by
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact SameCycle.refl s x
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (moves _)
  let lift : Quotient (SameCycle.setoid s') → Quotient (SameCycle.setoid s) := Quotient.map id (@sub)
  have sur : Function.Surjective lift := Quotient.map_surjective (@sub) Function.surjective_id
  apply Fintype.card_lt_of_surjective_not_injective lift sur
  intro inj
  have same : s'.SameCycle a b := Quotient.exact (inj (show lift ⟦a⟧ = lift ⟦b⟧ from Quotient.sound hab))
  let h0 := hab.symm.exists_nat_pow_eq
  let n := Nat.find h0
  have hn : (s^n) b = a := Nat.find_spec h0
  have hpos : 0 < n := by
    by_contra! hh
    have : n = 0 := by omega
    exact hne (by simpa [this] using hn.symm)
  let Seg (x : X) := ∃ j, 0 < j ∧ j ≤ n ∧ (s^j) b = x
  have ha : Seg a := ⟨n,hpos,le_rfl,hn⟩
  have hb : ¬Seg b := by
    rintro ⟨j,hj,hjn,he⟩
    have eq : (s^(n-j)) b = a := calc
      _ = (s^(n-j)) ((s^j) b) := congrArg _ he.symm
      _ = (s^((n-j)+j)) b := by rw [pow_add,Equiv.Perm.mul_apply]
      _ = a := by rwa [Nat.sub_add_cancel hjn]
    have : n ≤ n-j := Nat.find_min' h0 eq
    omega
  have step (x : X) (hx : Seg x) : Seg (s' x) := by
    by_cases hh : x = a
    · refine ⟨1,by omega,by omega,?_⟩
      simp [s',hh]
    have hb' : x ≠ b := fun e ↦ hb (e ▸ hx)
    obtain ⟨j,hj,hjn,he⟩ := hx
    have jne : j ≠ n := fun he' ↦ hh (he.symm.trans (he' ▸ hn))
    exact ⟨j+1,by omega,by omega,by simp [pow_succ',Equiv.Perm.mul_apply,he,s',Equiv.swap_apply_of_ne_of_ne hh hb']⟩
  obtain ⟨m,hm⟩ := same.exists_nat_pow_eq
  apply hb
  rw [← hm]
  clear hm
  induction m with
  | zero => exact ha
  | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact step _ ih

noncomputable abbrev descentCount {L : Type*} [LinearOrder L] (u v : X → L) (s : Equiv.Perm X) :=
  (Finset.univ.filter fun d ↦ v (s d) ≤ u d).card

/-- Swapping any two successors creates at most one NEW descent. -/
theorem descentCount_mul_swap_le [DecidableEq X] {L : Type*} [LinearOrder L]
    (u v : X → L) (s : Equiv.Perm X) (a b : X) :
    descentCount u v (s * Equiv.swap a b) ≤ descentCount u v s + 1 := by
  classical
  let D := Finset.univ.filter fun d ↦ v (s d) ≤ u d
  let D' := Finset.univ.filter fun d ↦ v ((s * Equiv.swap a b) d) ≤ u d
  have memD (d : X) : d ∈ D ↔ v (s d) ≤ u d := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have memD' (d : X) : d ∈ D' ↔ v (s ((Equiv.swap a b) d)) ≤ u d := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hswap (d : X) (hd : d ≠ a) (hd' : d ≠ b) : (d ∈ D') ↔ d ∈ D := by
    rw [memD,memD',Equiv.swap_apply_of_ne_of_ne hd hd']
  have atMost : ¬ ((a ∈ D' ∧ a ∉ D) ∧ b ∈ D' ∧ b ∉ D) := by
    simp only [memD',memD,Equiv.swap_apply_left,Equiv.swap_apply_right]
    rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact h₂ (h₃.trans ((lt_of_not_ge h₄).le.trans h₁))
  have h : ∃ c : X, D' ⊆ insert c D := by
    by_cases ha : a ∈ D' ∧ a ∉ D
    · refine ⟨a,fun d hd ↦ ?_⟩
      by_cases h₁ : d = a
      · simp [h₁]
      apply Finset.mem_insert_of_mem
      by_cases h₂ : d = b
      · exact by_contra fun hm ↦ atMost ⟨ha,h₂ ▸ hd,h₂ ▸ hm⟩
      · exact (hswap _ h₁ h₂).1 hd
    · refine ⟨b,fun d hd ↦ ?_⟩
      by_cases h₁ : d = b
      · simp [h₁]
      apply Finset.mem_insert_of_mem
      by_cases h₂ : d = a
      · exact by_contra fun hm ↦ ha ⟨h₂ ▸ hd,h₂ ▸ hm⟩
      · exact (hswap _ h₂ h₁).1 hd
  obtain ⟨c,hc⟩ := h
  exact (Finset.card_le_card hc).trans (Finset.card_insert_le _ _)

/-- In a system alternating between two vertex sides, each orbit has (at least) two descents,
one at a maximal tail on each side. -/
theorem twice_orbitCount_le {L : Type*} [LinearOrder L] (u v : X → L) (s : Equiv.Perm X)
    (step : ∀ d, u (s d) = v d) (color : X → Bool) (hcol : ∀d, color (s d) = !(color d)) :
    2 * orbitCount s ≤ descentCount u v s := by
  classical
  let Q := Quotient (SameCycle.setoid s)
  let q : X → Q := Quotient.mk _
  have qs (d : X) : q (s d) = q d := Quotient.sound (SameCycle.refl s d).apply_left
  let D := Finset.univ.filter fun d ↦ v (s d) ≤ u d
  have ex (C : Q) (b : Bool) : ∃ d ∈ D, q d = C ∧ color d = b := by
    rcases Quotient.mk_surjective C with ⟨d,rfl⟩
    let B := Finset.univ.filter fun e ↦ q e = q d ∧ color e = b
    have ne : B.Nonempty := by
      by_cases hb : color d = b
      · exact ⟨d,by simp [B,hb]⟩
      · refine ⟨s d,?_⟩
        have hh : (!(color d)) = b := by cases h : color d <;> cases b <;> simp_all
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,qs _,(hcol d).trans hh⟩
    obtain ⟨x,hx,hmax⟩ := B.exists_max_image u ne
    have hxb : q x = q d ∧ color x = b := by simpa [B] using hx
    have hss : s (s x) ∈ B := by simp [B,qs,hcol,hxb]
    exact ⟨x,by simpa only [D,Finset.mem_filter, Finset.mem_univ,true_and,← step] using hmax _ hss,hxb⟩
  choose d hD hrest using ex
  let f : Q × Bool → D := fun p ↦ ⟨d p.1 p.2,hD _ _⟩
  have h_inj : Function.Injective f := by
    intro a b hab
    have eq : d a.1 a.2 = d b.1 b.2 := congrArg Subtype.val hab
    apply Prod.ext
    · exact (hrest _ _).1.symm.trans ((congrArg q eq).trans (hrest _ _).1)
    · exact (hrest _ _).2.symm.trans ((congrArg color eq).trans (hrest _ _).2)
  change 2 * Fintype.card Q ≤ D.card
  simpa only [Fintype.card_prod, Fintype.card_bool,Fintype.card_coe,Nat.mul_comm] using Fintype.card_le_of_injective f h_inj

/-- Alter successors at repeated vertices until every orbit is vertex-simple. -/
theorem simplify_system {L : Type*} [LinearOrder L] (u v : X → L) (s : Equiv.Perm X)
    (step : ∀ d, u (s d) = v d) (side : L → Bool) (hside : ∀ d, side (v d) = !(side (u d))) :
    ∃ p : Equiv.Perm X, (∀d, u (p d) = v d) ∧
      (∀ d e, p.SameCycle d e → u d = u e → d = e) ∧ orbitCount p ≤ descentCount u v s := by
  classical
  let k := descentCount u v s
  let ok : Finset (Equiv.Perm X) := Finset.univ.filter fun p ↦ (∀ d, u (p d) = v d) ∧
    descentCount u v p ≤ k + orbitCount p
  have hs : s ∈ ok := by simp [ok,k,step]
  obtain ⟨p,hp,hmax⟩ := ok.exists_max_image orbitCount ⟨s,hs⟩
  obtain ⟨continu, hpD⟩ : (∀ d, u (p d) = v d) ∧ descentCount u v p ≤ k + orbitCount p := by simpa [ok] using hp
  have simple (a b : X) (hab : p.SameCycle a b) (hv : v a = v b) : a=b := by
    by_contra hne
    have hlt := card_quot_sameCycle_mul_swap p hne hab
    refine Nat.not_le_of_lt hlt (hmax _ ?_)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · intro d
      by_cases ha : d = a
      · simp [ha,continu,hv]
      by_cases hb : d = b
      · simp [hb,continu,hv]
      · simp [Equiv.swap_apply_of_ne_of_ne ha hb,continu]
    · have hle := descentCount_mul_swap_le u v p a b
      omega
  have hf {d e : X} (h : p.SameCycle d e) (he : u d = u e) : d=e := by
    apply p.symm.injective
    apply simple _ _ h.symm_apply_left.symm_apply_right
    simpa only [← continu,Equiv.apply_symm_apply] using he
  refine ⟨p,continu,fun _ _ h he ↦ hf h he,?_⟩
  have h2 := twice_orbitCount_le u v p continu (fun d ↦ side (u d)) (fun d ↦ by rw [continu,hside])
  change orbitCount p ≤ k
  omega

end Erdos184.Angles
