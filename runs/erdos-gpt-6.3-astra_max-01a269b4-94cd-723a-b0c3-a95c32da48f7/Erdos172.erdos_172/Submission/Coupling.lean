import Submission.Affine
import Submission.Mask
import Submission.Tests

/-!
# Adjoining a level to an affine family

The grid only gives one winning path for each translation. We use masking
and arithmetic progressions to pass from that pointwise statement to one
path working for every word in a cube. Its dimension and the arithmetic
quality of the new family can be prescribed in advance.
-/

namespace Erdos172.Cube
open Grid Avg Finset Function

section Family
variable {B E : Type} {l : B → ℕ} {r : E → ℕ} {n L : ℕ} {η : ℝ}

private lemma Family.restrict {m : Word E → ℕ → ℕ} {L₀ : ℕ} {ε : ℝ}
    (hm : Family n L ε r m) (hd : L₀ ∣ L) (he : ε ≤ η) (g : Word B → Word E)
    (hag : ∀ i < n, ∀ a b, Agree r i (g a) (g b) ↔ Agree l i a b)
    (hflat : ∀ {v}, Flat v → Flat (fun a ↦ v (g a))) :
    Family n L₀ η l (fun a ↦ m (g a)) := by
  refine ⟨?_, fun i hi ↦ hflat (hm.flat i hi), ?_, ?_⟩
  · intro a i hi
    obtain ⟨hp, hmod, hmass⟩ := hm.clean (g a) i hi
    exact ⟨hp, hmod.of_dvd hd, hmass.trans he⟩
  · exact fun a b i hi h ↦ hm.fixed _ _ _ hi ((hag i hi a b).mpr h)
  · intro a b i j hi hj h
    exact hm.cop _ _ _ _ hi hj (h.imp_right (mt (hag i hi a b).mp))

/-- Append an affine last factor when every bit has become visible. -/
private lemma Family.extend {m : Word B → ℕ → ℕ} (hm : Family n L η l m)
    (hl : ∀ i, l i < n+1) (q : Word B → ℕ) (hq : Flat q)
    (hc : ∀ a, Clean L η (q a))
    (hp : ∀ a b, a ≠ b → Nat.Coprime (q a) (q b))
    (hx : ∀ a b, ∀ x ∈ row n (m b), Nat.Coprime (q a) x) :
    Family (n+1) L η l (fun a ↦ update (m a) n (q a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a i hi
    by_cases h : i = n
    · subst i; rw [update_self]; exact hc _
    · rw [update_of_ne h]; exact hm.clean a i (by omega)
  · intro i hi
    by_cases h : i = n
    · subst i; simpa only [update_self] using hq
    · simp only [update_of_ne h]; exact hm.flat i (by omega)
  · intro a b i hi hab
    by_cases h : i = n
    · subst i
      have he : a = b := funext fun x ↦ hab x (Nat.lt_succ_iff.mp (hl x))
      rw [he]
    · rw [update_of_ne h, update_of_ne h]; exact hm.fixed a b i (by omega) hab
  · intro a b i j hi hj h
    by_cases hin : i = n
    · subst i
      rw [update_self]
      by_cases hjn : j = n
      · subst j
        rw [update_self]
        exact hp a b (by rintro rfl; exact (h.resolve_left (not_not.mpr rfl)) fun _ _ ↦ rfl)
      · rw [update_of_ne hjn]
        exact hx a b _ (mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩)
    · rw [update_of_ne hin]
      by_cases hjn : j = n
      · subst j
        rw [update_self]
        exact (hx b a _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩)).symm
      · rw [update_of_ne hjn]
        exact hm.cop _ _ _ _ (by omega) (by omega) h

end Family

/-- Given a translated window test, one may append a factor to an old
family (on a sufficiently large auxiliary bit cube). All output words
pass the test on one and the same path. The auxiliary cube and all its
arithmetic requirements are chosen *before* the old family or the test. -/
theorem couple (n : ℕ) (box : Finset Lab) (hb : box.Nonempty)
    (B : Type) [Fintype B] (l : B → ℕ) (hl : ∀ i, l i < n+1)
    (L₀ : ℕ) (hL₀ : 0 < L₀) (η : ℝ) (hη : 0 < η) :
    ∃ (E : Type) (_ : Fintype E) (r : E → ℕ) (_ : ∀ i, r i < n)
      (L : ℕ) (_ : 0 < L) (ε : ℝ), 0 < ε ∧
      ∀ m : Word E → ℕ → ℕ, Family n L ε r m →
      ∀ f : Lab → (ℕ → ℕ) → ℕ → Prop, Window n L box f →
        ∃ p ∈ box, ∃ (g : Word B → Word E) (q : Word B → ℕ),
          Family (n+1) L₀ η l (fun a ↦ update (m (g a)) n (q a)) ∧
          ∀ a, f p (m (g a)) (q a) := by
  classical
  let δ := (box.card : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hb))
  -- Enlarge every bit to a block so that a dense set contains a whole
  -- product of two-point sets, and then enlarge again to hold the masks.
  obtain ⟨d, hdense⟩ := dense B (δ/4) (by positivity)
  let k (x : B × Fin d) := l x.1
  obtain ⟨E, iE, r, hr, M, iM, hM, ⟨s⟩⟩ := mask n box (B × Fin d) k
  obtain ⟨L, hL, hdiv, ε, hε, hle, ha⟩ := affine (B × Fin d) (box.card * n) L₀ hL₀ δ η hδ hη
  refine ⟨E, iE, r, hr, L, hL, ε, hε, ?_⟩
  intro m hm f hf
  -- Fix the common path and mask, then choose all new factors simultaneously.
  obtain ⟨p, hp, R, P, z, hsub, hc, hcl, hcop, hsep, hz, hprob⟩ := tests hb hL s hm hf
  let old := s.keep p R
  let win (a : Word (B × Fin d)) := f p (m (old a))
  obtain ⟨q, hq, hclean, hpair, hx, hcount⟩ :=
    ha P (fun a ↦ row n (m (old a))) hsub hc hcl hcop hsep z win hz hprob
  -- Extend on the enlarged cube, then pull the family back along the
  -- blockwise embedding into the set of winning words.
  have hold : Family n L₀ η k (fun a ↦ m (old a)) :=
    hm.restrict hdiv hle old (s.embed p R) (s.flat p R)
  have hnew := hold.extend (fun x ↦ hl x.1) q hq
    (fun a ↦ ⟨(hclean a).1, (hclean a).2.1.of_dvd hdiv, (hclean a).2.2⟩) hpair hx
  obtain ⟨b, hs, he, hflat⟩ := hdense (univ.filter fun a ↦ win a (q a)) (by
    convert hcount using 1 <;> congr 5 <;> apply Subsingleton.elim)
  refine ⟨p, hp, fun a ↦ old (b a), fun a ↦ q (b a), ?_, fun a ↦ (mem_filter.mp (hs a)).2⟩
  refine hnew.restrict (dvd_refl L₀) le_rfl b ?_ hflat
  intro i _ a a'
  constructor
  · exact fun h x hx ↦ (he a a' x).mp (fun j ↦ h (x,j) hx)
  · exact fun h x hx ↦ (he a a' x.1).mpr (h x.1 hx) x.2

end Erdos172.Cube
