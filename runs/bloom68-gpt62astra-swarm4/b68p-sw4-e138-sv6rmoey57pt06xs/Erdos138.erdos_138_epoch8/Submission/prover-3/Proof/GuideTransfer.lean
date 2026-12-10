import Submission.Proof.RobustRoot
import Submission.Proof.OffsetCount

/-! # Stable transfer with a translated arithmetic-pattern guide

A proper ordinary word need not be sparse. A guide close in ordinary site Hamming distance
can be used instead, provided its two-parameter language stays small with arbitrary,
possibly different additive baselines in different slots. -/

namespace Erdos138.Guide

open Finset OrdinaryGain FiberTransfer

noncomputable def Skew (h : ℕ → Fin 2) {k : ℕ} (w : Fin k → ℕ) : Finset (Fin k → Fin 2) := by
  classical exact univ.filter fun m ↦ ∃ A D : ℕ, ∀ j : Fin k, m j = h (w j + A + j.val*D)

def err (L : ℕ) (g h : ℕ → Fin 2) : Finset ℕ := (Icc 1 L).filter (fun n ↦ g n ≠ h n)

def low (k r : ℕ) : Finset (Fin k → Fin 2) := univ.filter fun e ↦ (ones e).card ≤ r

def idx {p S : ℕ} (s : ZMod p → Fin S) (n : ℕ) := 1 + (s (n:ZMod p)).val + n/p

private theorem idx_mem {p S N L n : ℕ} (s : ZMod p → Fin S) (hNL : S + N/p ≤ L) (hn : n ≤ N) :
    idx s n ∈ Icc 1 L := by
  have ho := (s (n:ZMod p)).isLt
  have := Nat.div_le_div_right (c:=p) hn
  exact mem_Icc.mpr ⟨(Nat.le_add_right 1 _).trans (Nat.le_add_right _ _),by dsimp [idx]; omega⟩

private theorem row_injective {p k a d : ℕ} (hp : p.Prime) (hkp : k ≤ p) (hd : ¬p∣d) :
    Function.Injective (fun j : Fin k ↦ ((a+j.val*d:ℕ):ZMod p)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn := (ZMod.natCast_eq_zero_iff d p).not.mpr hd
  intro j i h
  have he := mul_right_cancel₀ hn (add_left_cancel (by simpa only [Nat.cast_add,Nat.cast_mul] using h :
    (a:ZMod p)+(j.val:ZMod p)*(d:ZMod p) = a+(i.val:ZMod p)*(d:ZMod p)))
  exact Fin.ext (by simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (j.isLt.trans_le hkp),
    Nat.mod_eq_of_lt (i.isLt.trans_le hkp)] using congrArg ZMod.val he)

/-- Independent offsets can be chosen so that no projected nonvertical ordinary row
contains `r` disagreements. No independence assumptions on the input words. -/
theorem offsets_track {p k N L S r : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkp : k ≤ p) (hr : r ≤ k)
    (g h : ℕ → Fin 2) (hS : 0 < S) (hNL : S + N/p ≤ L)
    (room : N^2 * 2^k * (err L g h).card^r < S^r) :
    ∃ s : ZMod p → Fin S, ∀ a d, Fits N k a d → ¬p∣d →
      (univ.filter (fun j : Fin k ↦ g (idx s (a+j.val*d)) ≠ h (idx s (a+j.val*d)))).card < r := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let Ω := ZMod p → Fin S
  let I := ((Icc 1 N) ×ˢ (Icc 1 N)) ×ˢ ((univ : Finset (Fin k)).powerset)
  let B (i : (ℕ × ℕ) × Finset (Fin k)) : Finset Ω := univ.filter fun s ↦ Fits N k i.1.1 i.1.2 ∧
    ¬p∣i.1.2 ∧ i.2.card=r ∧ ∀ j ∈ i.2, g (idx s (i.1.1+j.val*i.1.2)) ≠ h (idx s (i.1.1+j.val*i.1.2))
  by_contra! hn
  have hcov : univ ⊆ I.biUnion B := by
    intro s _
    obtain ⟨a,d,hf,hd,ht⟩ := hn s
    obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq ht
    have h0 := hf.2 ⟨0,by omega⟩; have h1 := hf.2 ⟨1,by omega⟩
    have ha : a ∈ Icc 1 N := by simpa using h0
    have hle : a + d ≤ N := by simpa only [one_mul] using (mem_Icc.mp h1).2
    refine mem_biUnion.mpr ⟨((a,d),T),mem_product.mpr ⟨mem_product.mpr ⟨ha,
      mem_Icc.mpr ⟨hf.1,show d ≤ N by omega⟩⟩,mem_powerset.mpr (subset_univ _)⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,hf,hd,hTc,fun j hj ↦ (mem_filter.mp (hT hj)).2⟩
  have hB (i : (ℕ × ℕ) × Finset (Fin k)) (_hi : i∈I) :
      (B i).card ≤ (err L g h).card^r * S^(p-r) := by
    rcases i with ⟨⟨a,d⟩,T⟩
    rcases (B ((a,d),T)).eq_empty_or_nonempty with h0 | ⟨s,hs⟩
    · rw [h0]; simp
    obtain ⟨_,hf,hd,hT,-⟩ := mem_filter.mp hs
    let n (j : Fin k) := a+j.val*d
    let e (j : Fin k) := (n j : ZMod p)
    let A := T.image e
    have hc : A.card = r := (card_image_of_injective T (row_injective hp hkp hd)).trans hT
    let R (x : ZMod p) := univ.filter (fun o : Fin S ↦ ∀ j ∈ T, e j=x →
      g (1+o.val+n j/p) ≠ h (1+o.val+n j/p))
    have hreq (s : Ω) (hs : s∈B ((a,d),T)) (x) (_hx : x∈A) : s x ∈ R x := by
      refine mem_filter.mpr ⟨mem_univ _,fun j hj hx ↦ ?_⟩
      rw [←hx]; exact (mem_filter.mp hs).2.2.2.2 j hj
    have hsize (x) (hx : x∈A) : (R x).card ≤ (err L g h).card := by
      obtain ⟨j,hj,hx⟩ := mem_image.mp hx
      refine card_le_card_of_injOn (fun o : Fin S ↦ 1+o.val+n j/p) (fun o ho ↦ ?_) (fun o _ q _ he ↦ ?_)
      · apply mem_filter.mpr; exact ⟨idx_mem (fun _ ↦ o) hNL (mem_Icc.mp (hf.2 j)).2,(mem_filter.mp ho).2 j hj hx⟩
      · apply Fin.ext; change 1+o.val+n j/p=1+q.val+n j/p at he; omega
    simpa only [hc,ZMod.card,Fintype.card_fin] using count_restricted (B ((a,d),T)) A R hreq hsize
  have H := (card_le_card hcov).trans (card_biUnion_le_card_mul I B _ hB)
  have HH : S^p ≤ (N^2 * 2^k * (err L g h).card^r)*S^(p-r) := by
    simpa [I,Ω,sq,Nat.mul_assoc] using H
  have hpow : S^r*S^(p-r)=S^p := by rw [←pow_add,Nat.add_sub_of_le (hr.trans hkp)]
  exact (Nat.mul_lt_mul_of_pos_right room (pow_pos hS _)).not_ge (hpow ▸ HH)

theorem low_bound {k : ℕ} {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) :
    ((low k ⌊η*(k:ℝ)⌋₊).card:ℝ) ≤ Real.exp (Real.binEntropy η)^k := by
  let r := ⌊η*(k:ℝ)⌋₊
  apply mask_count hη hη'
  have hdim : ((low k r).image ones).vcDim ≤ r := by
    apply Finset.sup_le; intro u hu
    obtain ⟨z,hz,hsub⟩ := (mem_shatterer.mp hu).exists_superset
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    exact (card_le_card hsub).trans (mem_filter.mp hm).2
  exact (Nat.cast_le.mpr hdim).trans (Nat.floor_le (by positivity))

end Erdos138.Guide
