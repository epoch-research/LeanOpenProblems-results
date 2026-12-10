import Submission.EG.RoundDefs

/-! # Half-cell packet rounding on a subdivided permutation

Subdivide each connector into ticks of doubled travel. A phase increasing by
one modulo `p` labels the ticks in every half-cell, even around a cyclic origin.
The rank is phase plus `p` up to and including the representative, and just
phase afterwards. It increases across every tick of an unmarked connector. -/
namespace EG184.Local
open Finset
universe u
variable {T U V : Type u} [Fintype T] [Fintype U] [Fintype V]

open Classical in
omit [Fintype U] in
private theorem round_ticks (p : ℕ) (hp : 0 < p) (τ : Equiv.Perm T) (q : T → ℕ)
    (hq : ∀ t, q t < p) (hs : ∀ t, q (τ t) = (q t + 1)%p)
    (label : T → U) (hit : U → Finset V) (hd : ∀ b, (hit b).card ≤ 2)
    (rnd : ∀ (I A : Type u) [Fintype I] [Fintype A], RoundProp I A V) :
    ∃ (M : Finset U) (r : T → ℕ), (∀ t, r t < 2*p) ∧
      (∀ t, label t ∉ M → r t + 1 ≤ r (τ t)) ∧
      ∀ v, ((M.filter fun b => v ∈ hit b).card : ℝ) ≤
        (∑ t : T, if v ∈ hit (label t) then 1/(p:ℝ) else 0) + 5 := by
  classical
  let I := {t : T // q t = 0}
  let K := ULift.{u} (Fin p)
  let atTick (i : I) (k : K) := (τ ^ k.down.val) i.val
  have pow_q (n : ℕ) (t : T) : q ((τ^n) t) ≡ q t + n [MOD p] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hs, ← Nat.add_assoc]
      exact (Nat.mod_modEq ..).trans (ih.add_right 1)
  have phase_at (i : I) (k : K) : q (atTick i k) = k.down.val := by
    have h := pow_q k.down.val i.val
    simpa only [Nat.ModEq, i.property, zero_add, Nat.mod_eq_of_lt (hq _), Nat.mod_eq_of_lt k.down.isLt] using h
  have bij : Function.Bijective (fun ik : I × K => atTick ik.1 ik.2) := by
    constructor
    · rintro ⟨i,k⟩ ⟨j,m⟩ he
      change atTick i k = atTick j m at he
      have h := congrArg q he
      simp only [phase_at] at h
      obtain rfl : k = m := ULift.ext _ _ (Fin.ext h)
      exact Prod.ext (Subtype.ext ((τ^k.down.val).injective he)) rfl
    · intro t
      let k : K := ⟨⟨q t,hq t⟩⟩
      let i := (τ ^ q t).symm t
      have hi : q i = 0 := by
        have h := pow_q (q t) i
        rw [show (τ ^ q t) i = t from Equiv.apply_symm_apply ..] at h
        have hh : q i ≡ 0 [MOD p] := Nat.ModEq.add_right_cancel' (q t) (by simpa only [zero_add] using h.symm)
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hq _), Nat.zero_mod] using hh
      exact ⟨(⟨i,hi⟩,k),(τ ^ q t).apply_symm_apply _⟩
  let E := Equiv.ofBijective _ bij
  let H (i : I) (k : K) := hit (label (atTick i k))
  have hK : Fintype.card K = p := by simp [K]
  obtain ⟨f,_,hload⟩ := rnd I K (fun _ _ => 1/(p:ℝ)) H (fun _ _ => by positivity)
    (fun _ => by simp [hK, hp.ne']) (fun i k => hd _)
  let pick (i : I) := label (atTick i (f i))
  let M := univ.image pick
  let sel (t : T) := (f (E.symm t).1).down.val
  let r (t : T) := q t + if q t ≤ sel t then p else 0
  have key (i : I) (k : K) : sel (atTick i k) = (f i).down.val := by
    change (f (E.symm (E (i,k))).1).down.val = _; rw [E.symm_apply_apply]
  refine ⟨M,r,fun t => by dsimp [r]; split <;> have := hq t <;> omega, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨i,k⟩,he⟩ := E.surjective t
    change atTick i k = t at he; subst t
    have hne : k.down.val ≠ (f i).down.val := by
      intro he
      have he' : k = f i := ULift.ext _ _ (Fin.ext he)
      exact ht (he' ▸ mem_image_of_mem pick (mem_univ i))
    by_cases h : k.down.val+1 < p
    · let k' : K := ⟨⟨k.down.val+1,h⟩⟩
      have hτ : τ (atTick i k) = atTick i k' := by simp [atTick,k',pow_succ']
      simp only [r, hτ, key, phase_at, k']
      split <;> split <;> omega
    · have h1 := k.down.isLt
      have h2 := (f i).down.isLt
      have he : k.down.val+1 = p := by omega
      simp only [r, hs, phase_at, key, he, Nat.mod_self, Nat.zero_le, if_true, zero_add,
        if_neg (show ¬ k.down.val ≤ (f i).down.val by omega), add_zero, le_refl]
  · intro v
    have h := hload v
    have he : (∑ i : I, ∑ k : K, if v ∈ H i k then (1/(p:ℝ)) else 0) =
        ∑ t : T, if v ∈ hit (label t) then 1/(p:ℝ) else 0 := by
      rw [← Fintype.sum_prod_type (f := fun ik : I × K => if v ∈ H ik.1 ik.2 then (1/(p:ℝ)) else 0)]
      exact E.sum_comp (fun t => if v ∈ hit (label t) then 1/(p:ℝ) else 0)
    rw [he] at h
    apply le_trans _ h
    apply Nat.cast_le.mpr
    rw [show M = univ.image pick from rfl, filter_image]
    exact card_image_le

open Classical in
/-- Round cells on a unit permutation with integral positive travel `n`.
Dummy links may carry an empty hit set. -/
theorem round_links (p : ℕ) (hp : 0 < p) (σ : Equiv.Perm U) (n base : U → ℕ)
    (hn : ∀ b, 0 < n b) (phase : ∀ b, base b + n b ≡ base (σ b) [MOD p])
    (hit : U → Finset V) (hd : ∀ b, (hit b).card ≤ 2)
    (rnd : ∀ (I A : Type u) [Fintype I] [Fintype A], RoundProp I A V) :
    ∃ (M : Finset U) (r : U → ℕ), (∀ b, r b < 2*p) ∧
      (∀ b ∉ M, r b + n b ≤ r (σ b)) ∧
      ∀ v, ((M.filter fun b => v ∈ hit b).card : ℝ) ≤
        (∑ b : U, if v ∈ hit b then (n b:ℝ)/(p:ℝ) else 0) + 5 := by
  classical
  let T := Σ b : U, Fin (n b)
  let z (b : U) (k : ℕ) (h : k < n b) : T := ⟨b,⟨k,h⟩⟩
  let N (t : T) : T := if h : t.2.val + 1 < n t.1 then z t.1 (t.2.val+1) h else z (σ t.1) 0 (hn _)
  have surj : Function.Surjective N := by
    rintro ⟨b,⟨k,hk⟩⟩
    cases k with
    | zero =>
      have h := hn (σ.symm b)
      refine ⟨z (σ.symm b) (n (σ.symm b)-1) (by omega), ?_⟩
      simp [N,z, Nat.sub_add_cancel (by omega : 1 ≤ n (σ.symm b))]
      exact congrArg (fun c => z c 0 (hn c)) (σ.apply_symm_apply b)
    | succ k => exact ⟨z b k (by omega), by simp [N,z,hk]⟩
  let τ := Equiv.ofBijective N ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
  let q (t : T) := (base t.1 + t.2.val)%p
  have hs (t : T) : q (τ t) = (q t + 1)%p := by
    obtain ⟨b,⟨k,hk⟩⟩ := t
    change q (N _) = _
    by_cases h : k+1 < n b
    · simp [N,q,z,h,Nat.mod_add_mod,Nat.add_assoc]
    · have he : k+1 = n b := by omega
      simpa only [N,q,z,dif_neg h, Nat.mod_add_mod,Nat.add_assoc, add_zero,he] using! (phase b).symm
  obtain ⟨M,r,hr,hinc,hload⟩ := round_ticks p hp τ q (fun _ => Nat.mod_lt _ hp) hs Sigma.fst hit hd rnd
  refine ⟨M,fun b => r (z b 0 (hn b)),fun b => hr _, ?_, ?_⟩
  · intro b hb
    have go (k : ℕ) (hk : k < n b) : r (z b 0 (hn b)) + k ≤ r (z b k hk) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := hinc (z b k (by omega)) hb
        change r _ + 1 ≤ r (N _) at h
        simp only [N,z,dif_pos hk] at h
        exact (Nat.succ_le_succ (ih (by omega))).trans h
    have hn' := hn b
    let k := n b - 1
    have hk : k < n b := by dsimp [k]; omega
    have he : k+1 = n b := by dsimp [k]; omega
    have h := hinc (z b k hk) hb
    change r _ + 1 ≤ r (N _) at h
    simp only [N,z,he,lt_self_iff_false] at h
    exact (show r (z b 0 _) + n b ≤ r (z b k hk) + 1 by have := go k hk; omega).trans h
  · intro v
    have h := hload v
    rw [Fintype.sum_sigma] at h
    convert h using 2
    apply sum_congr rfl
    intro b _
    by_cases hv : v ∈ hit b <;> simp [hv,div_eq_mul_inv]

end EG184.Local
