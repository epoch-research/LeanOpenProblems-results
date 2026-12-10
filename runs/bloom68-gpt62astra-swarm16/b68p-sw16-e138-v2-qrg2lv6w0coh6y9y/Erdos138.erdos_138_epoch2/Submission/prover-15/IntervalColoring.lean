import Submission.TagReady
import Submission.IntervalFamilies
import Submission.TagFineAssembly
import Submission.TagJointTable
import Submission.ShortCoarse

/-! # Binary colourings of intervals

At length `k = t^15` we use `t^5` base-`2^(D*t^10)` digits. A lattice-box
tag of a point provides a coarse colour; the two sparse refinements query its
quadratic digit norm, first modulo a tag-specific prime and then over the integers.
The same colour function must work on all ordinary progressions in the interval.
-/
namespace Erdos138.IntervalColoring
open Erdos138 Erdos138.Tag.Scale Erdos138.TagFine Erdos138.IntervalFamilies
open Finset Filter

private theorem coarse_on_prefix {k s r : ℕ} (hk : 0 < k) {T : Type} (cat : Finset (Fin k → T))
    (hcut : s*r ≤ k/8) (hcost : (cat.card:ℝ)*s*2*Real.exp (-(r:ℝ)/16) < 1) :
    ∃ b : T → Bool, ∀ a : ℕ → T, (fun i : Fin k => a i) ∈ cat →
      k ≤ 4*((range k).filter (fun i => (fiber k a (a i)).card<s)).card →
        ∀ z : Bool, k ≤ 128*bitcount k (fun i => b (a i)) z := by
  classical
  let word (v : Fin k → T) (i : ℕ) := v ⟨i%k,Nat.mod_lt _ hk⟩
  obtain ⟨b,hb⟩ := ShortCoarse.exists_bits_balanced jointTable k s r cat word (by omega) hcost
  refine ⟨b,?_⟩
  intro a hcat hshort z
  let v : Fin k → T := fun i => a i
  have hpre (i : ℕ) (hi : i < k) : word v i = a i := by simp only [word,v,Nat.mod_eq_of_lt hi]
  have hf (x : T) : fiber k (word v) x = fiber k a x := by
    ext i
    by_cases hi : i < k <;> simp [fiber,hi,hpre]
  have hsub : ((range k).filter (fun i => (fiber k a (a i)).card<s)) ⊆ ShortCoarse.shortSlots k s (word v) := by
    intro i hi
    obtain ⟨hik,hlt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hik,by simpa only [hf,hpre i (mem_range.mp hik)] using hlt.le⟩
  have heq : bitcount k (fun i => b (word v i)) z = bitcount k (fun i => b (a i)) z := by
    apply congrArg Finset.card
    ext i
    by_cases hi : i < k <;> simp [hi,hpre]
  simpa only [heq] using hb v hcat (hshort.trans (Nat.mul_le_mul_left _ (card_le_card hsub))) z

/-- On the power schedule the two sparsity rates can be fixed depending only on `D`.
One colouring then realizes both signs on each progression of the given family. -/
theorem color_family (D : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ ee : Finset (ℕ×ℕ), ee.card ≤ (size D t)^2 →
      (∀ e∈ee, 0 < e.2 ∧ ∀ i < kLen t, e.1+i*e.2 < size D t) →
      ∃ c : ℕ → Bool, ∀ e∈ee, ∀ z : Bool, ∃ i < kLen t, c (e.1+i*e.2)=z := by
  classical
  obtain ⟨R,R0,hR,hR0,ready⟩ := choose_budgets D 16 512 (by norm_num)
    (fun R => (256:ℝ)*R) (by
      intro R hR
      exact mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
  filter_upwards [ready,eventually_channels,eventually_exception_mass D (c := 1/512) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with t hr channels exc ht
  intro ee hee hfit
  let k := kLen t
  let m := nDim t
  let M := grid t
  let B := radix D t
  let s := shortLen t
  let L := hugeLen t
  let X := cap D t
  have htpos : 0 < t := by omega
  have hk2 : 2 ≤ k := ht.trans (Nat.le_self_pow (by decide : 15 ≠ 0) t)
  have hk : 0 < k := by omega
  have hg : 2*k < M := calc
    2*k < k^3*k := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 2 < 2^3) (Nat.pow_le_pow_left hk2 3)) hk
    _ = k^4 := (pow_succ _ _).symm
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hg
  have hm : 0 < m := pow_pos htpos _
  have hB : 0 < B := pow_pos (by decide : 0 < (2:ℕ)) _
  have hs : 1 ≤ s := pow_pos htpos _
  have hL : 0 < L := pow_pos htpos _
  let T := Palette m M
  let wE := w m B M hM
  let qE := q m B
  have hT : Fintype.card T ≤ tagBound t := (card_palette m M).le
  obtain ⟨p,hp,hlo⟩ := channels T hT
  let cat := catalogue m k M hM
  have hcat := hr.coarse cat.card (by simpa only [Nat.pow_mul] using card_catalogue_le m k M hM)
  obtain ⟨b,hb⟩ := coarse_on_prefix (k := k) (s := s) (r := cutoff t) hk cat (cutoff_mass t) hcat
  let F (e : ℕ×ℕ) (he : e ∈ ee) : QuadPath k (wE e) (qE e) X :=
    quadPathAll hM e hm hB hg (hfit e he).1 (by simpa only [B,m,radix_pow_dim] using (hfit e he).2)
  obtain ⟨C,hC⟩ := refine_paths jointTable ee k s L X R R0 (maxPrime t) hR hR0 hs
    (Nat.pow_le_pow_right htpos (by decide : 8 ≤ 15)) hL (Nat.pow_le_pow_right htpos (by decide : 11 ≤ 15))
    (Nat.mul_pos hm (pow_pos hB 2)) p hp b wE qE F
    (fun e _ => hb (wE e) (mem_catalogue hM hk e))
    (fun A ha hA => by simpa only [div_eq_mul_inv,one_mul,mul_comm] using exc A ha hA T p (fun z => (hp z).1) hlo)
    (hr.modular _ _ hT hee) (hr.integer _ _ hT hee)
  exact ⟨fun n => C (tagAt m B M hM n,normAt m B n),hC⟩

/-- Enumerate all positive-step progressions of length `k` in `[0,N)`. The endpoints
suffice for containment and there are at most `N^2` candidate pairs. -/
private def edges (N k : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter (fun e => 0 < e.2 ∧ e.1 + (k-1)*e.2 < N)

private lemma mem_edges {N k a d : ℕ} (hk : 2 ≤ k) :
    (a,d) ∈ edges N k ↔ 0 < d ∧ a + (k-1)*d < N := by
  simp only [edges, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  rintro ⟨_,h⟩
  have hle : d ≤ (k-1)*d := by simpa using (Nat.mul_le_mul_right d (by omega : 1 ≤ k-1))
  omega

private lemma card_edges_le (N k : ℕ) : (edges N k).card ≤ N^2 := by
  simpa [edges, pow_two] using
    (card_filter_le ((range N) ×ˢ (range N)) (fun e : ℕ × ℕ => 0 < e.2 ∧ e.1 + (k-1)*e.2 < N))

private lemma mem_edges_fit {N k : ℕ} {e : ℕ × ℕ} (h : e ∈ edges N k) :
    0 < e.2 ∧ ∀ i < k, e.1 + i*e.2 < N := by
  obtain ⟨_,hd,hfit⟩ := mem_filter.mp h
  exact ⟨hd, fun i hi => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hfit⟩

/-- For every exponent `D`, eventually the interval `[0,2^(D*t^15))` can be
coloured with no monochromatic progression of length `t^15`. -/
theorem powerInput (D : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ c : ℕ → Bool,
    ∀ a d : ℕ, 0 < d → a+(t^15-1)*d < 2^(D*t^15) →
      ¬ ∀ j < t^15, c (a+j*d) = c a := by
  filter_upwards [color_family D, eventually_ge_atTop (2 : ℕ)] with t hcol ht
  let ee := edges (size D t) (kLen t)
  have hk : 2 ≤ kLen t := ht.trans (Nat.le_self_pow (by decide : 15 ≠ 0) t)
  obtain ⟨c,hc⟩ := hcol ee (card_edges_le ..) (fun _ he => mem_edges_fit he)
  refine ⟨c, ?_⟩
  intro a d hd hfit hmono
  have he : (a,d) ∈ ee := (mem_edges hk).2 ⟨hd,hfit⟩
  obtain ⟨j,hj,hz⟩ := hc (a,d) he (!(c a))
  change c (a+j*d) = !(c a) at hz
  rw [hmono j hj] at hz
  cases h : c a <;> simp [h] at hz

end Erdos138.IntervalColoring
