import Submission.ShellSlow
import Submission.ShellAffine
import Submission.ShellRestrict
import Submission.ShellRates

/-!
# Combining the shell and norm tables

The first table robustly colors injective joint schedules, and those with
no short return and a repeated raw address.  In the remaining case the
seam detector or the affine digit lemma applies.  A sparse table indexed
by the raw address and the squared norm repairs just the latter case
without destroying the robust schedules.
-/
namespace SC138
noncomputable section
open Finset Filter

private abbrev midWord (m k : ℕ) (S : Finset ℝ) (q L R a d : ℕ) : Fin k → Key m :=
  fun t => middleKey S q L R (point a d t)
private abbrev rawWord (m k q R a d : ℕ) : Fin k → Fin m → ℤ :=
  fun t => rawKey q R (point a d t)

private theorem rawWord_eq (m k q R a d : ℕ) :
    rawWord m k q R a d = rawTraceVec k q (phases R a) (phases R d) := by
  funext t i
  simp only [rawWord, rawKey, rawTraceVec, rawTrace, phases_point]

private theorem midWord_eq (m k : ℕ) (S : Finset ℝ) (q L R a d : ℕ) :
    midWord m k S q L R a d =
      fun t => (rawTraceVec k q (phases R a) (phases R d) t,
        fun i => cutTag S (Int.fract ((L:ℝ)*phases R a i + (t:ℝ)*((L:ℝ)*phases R d i)))) := by
  funext t
  change (rawWord m k q R a d t, _) = _
  rw [rawWord_eq]
  apply Prod.ext
  · rfl
  funext i
  simp only [shellKey, scaled_phases_point]

private theorem mid_catalog (m k q L R C : ℕ) (S : Finset ℝ) (hC : S.card ≤ C) :
    ∃ lib : Finset (Fin k → Key m), lib.card ≤ glob m k q C ∧
      ∀ a d, midWord m k S q L R a d ∈ lib := by
  obtain ⟨lib,hlib,hmem⟩ := rawShell_catalog m k q (fun _ => S)
  refine ⟨lib, hlib.trans ?_, fun a d => ?_⟩
  · simp only [prod_const, card_univ, Fintype.card_fin]
    unfold glob
    gcongr
  · rw [midWord_eq]
    exact hmem _ _ _ _

private theorem mid_through (m k q L R C : ℕ) (S : Finset ℝ) (hC : S.card ≤ C)
    (i : Key m) :
    ∃ lib : Finset (Fin k → Key m), lib.card ≤ loc m k C ∧ ∀ a d,
      i ∈ Set.range (midWord m k S q L R a d) →
      ¬ Function.Injective (rawWord m k q R a d) → midWord m k S q L R a d ∈ lib := by
  obtain ⟨lib,hl,hm⟩ := rawShellRepeatThrough_catalog m k q i.1 (fun _ => S)
  refine ⟨lib, hl.trans ?_, ?_⟩
  · simp only [prod_const, card_univ, Fintype.card_fin]
    unfold loc
    gcongr
  · rintro a d ⟨t, ht⟩ hn
    rw [midWord_eq]
    apply hm
    · rw [← rawWord_eq]; exact ⟨t, congrArg Prod.fst ht⟩
    · rwa [← rawWord_eq]

private theorem choose_middle {m k q L R U C : ℕ} (S : Finset ℝ) (hC : S.card ≤ C)
    (hu : U ≤ k)
    (hbudget : (k:ℝ) * ((glob m k q C : ℝ)*Real.exp (-(k:ℝ)/1000) +
      (loc m k C:ℝ)*Real.exp (-(U:ℝ)/1000)) < 1/16) :
    ∃ G : Key m → Bool, ∀ a d, (Function.Injective (midWord m k S q L R a d) ∨
      ¬ @ShortReturn m k q R a d U) → robust k G (midWord m k S q L R a d) := by
  classical
  obtain ⟨lib, hlib, hin⟩ := mid_catalog m k q L R C S hC
  let A := lib.filter (fun w => Function.Injective w)
  let B := lib.filter fun w => ∃ a d, midWord m k S q L R a d = w ∧
    ¬ Function.Injective (rawWord m k q R a d) ∧ ¬ @ShortReturn m k q R a d U
  have hB : ∀ w ∈ B, ∀ i, wordMultiplicity w i * U ≤ 2*k := by
    intro w hw
    obtain ⟨a,d,rfl,_,hg⟩ := (mem_filter.mp hw).2
    apply gap_multiplicity _ hu
    intro s t hst he
    by_contra! hle
    exact hg ⟨s,t,hst,hle,congrArg Prod.fst he⟩
  have hh (i : Key m) : (B.filter fun w => i ∈ univ.image w).card ≤ loc m k C := by
    obtain ⟨T,hT,ht⟩ := mid_through m k q L R C S hC i
    apply (card_le_card (t := T) ?_).trans hT
    intro w hw
    obtain ⟨hw,hwi⟩ := mem_filter.mp hw
    obtain ⟨a,d,rfl,hn,_⟩ := (mem_filter.mp hw).2
    exact ht a d (by simpa using hwi) hn
  obtain ⟨G,hG⟩ := fair_coarse_table' A B (fun _ h => (mem_filter.mp h).2)
    hB ((card_filter_le _ _).trans hlib) hh hbudget
  refine ⟨G, fun a d h => hG _ ?_⟩
  by_cases hi : Function.Injective (midWord m k S q L R a d)
  · exact mem_union_left _ (mem_filter.mpr ⟨hin a d,hi⟩)
  · apply mem_union_right
    refine mem_filter.mpr ⟨hin a d, a,d,rfl, ?_,h.resolve_left hi⟩
    intro hraw
    exact hi (fun _ _ he => hraw (congrArg Prod.fst he))

private abbrev fineWord (m k : ℕ) (S : Finset ℝ) (G : Key m → Bool) (q L R a d : ℕ) :
    FineSchedule k (FKey m) :=
  (fun t => G (middleKey S q L R (point a d t)), fun t => fineKey q L R (point a d t))

/-- The finite form of the construction. The two quantitative hypotheses are respectively
local-lemma and first-moment budgets. All schedules describe ordinary integer windows. -/
theorem shell_window_colorings {m k q L R U C N D e : ℕ}
    (hk : 2 ≤ k) (hu : U ≤ k) (hR : 2 ≤ R) (hL : 0 < L) (hN : L*N < R^m)
    (hRe : R=2^e) (hq : q=L*8*(k+1)^3) (hdiv : ∀ v : ℕ, 0 < v → v ≤ U → v ∣ L)
    (hC : (4*k+1)*(e*m+1)+1 ≤ C) (hD : 2 ≤ D)
    (hmid : (k : ℝ) * ((glob m k q C : ℝ) * Real.exp (-(k : ℝ)/1000) +
      (loc m k C : ℝ) * Real.exp (-(U : ℝ)/1000)) < 1/16)
    (hfine : (((N+1)^2 : ℕ) : ℝ) * 2^k * (1 / (D : ℝ))^(k/16) +
      2 * ((glob m k q C * quadBound m R : ℕ) : ℝ) * (1 - 1 / (D : ℝ))^(k/2) < 1) :
    ∃ F : ℕ → Bool, ∀ a d, Window k N a d → ∃ i j : Fin k,
      F (point a d i) ≠ F (point a d j) := by
  classical
  obtain ⟨S, hS', hsplit⟩ := shortReturn_dichotomy (m:=m) (N:=N) hk hR hL hRe hq hdiv
  have hS := hS'.trans hC
  obtain ⟨G, hG⟩ := choose_middle (m:=m) (L:=L) (R:=R) S hS hu hmid
  obtain ⟨lib, hlib, hmem⟩ := mid_catalog m k q L R C S hS
  obtain ⟨pl, hpl, hpmem⟩ := normKey_affine_catalog (m:=m) (L:=L) hk hR
  let assemble (v : (Fin k → Key m) × (Fin k → ℤ)) : FineSchedule k (FKey m) :=
    (fun t => G (v.1 t), fun t => ((v.1 t).1, v.2 t))
  let slow := (lib ×ˢ pl).image assemble
  have hslow : slow.card ≤ glob m k q C * quadBound m R := calc
    slow.card ≤ (lib ×ˢ pl).card := card_image_le
    _ = lib.card * pl.card := card_product ..
    _ ≤ _ := Nat.mul_le_mul hlib hpl
  let idx := ((range (N+1)) ×ˢ (range (N+1))).filter (fun p => Window k N p.1 p.2)
  let fw := fineWord m k S G q L R
  let W := idx.image (fun p => fw p.1 p.2)
  have hW : W.card ≤ (N+1)^2 := card_image_le.trans ((card_filter_le _ _).trans
    (by simp [pow_two] : ((range (N+1)) ×ˢ (range (N+1))).card ≤ (N+1)^2))
  have hqL : L ∣ q := ⟨8*(k+1)^3, by rw [hq, mul_assoc]⟩
  have hwide : 4*(k+1) ≤ q := by
    rw [hq]
    have h1 := Nat.le_self_pow (a:=k+1) (by decide : 3 ≠ 0)
    calc 4*(k+1) ≤ 8*(k+1)^3 := Nat.mul_le_mul (by decide) h1
         _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hm : ∀ w ∈ W, fineReadTwo w.2 := by
    rintro _ h
    obtain ⟨⟨a,d⟩,hi,rfl⟩ := mem_image.mp h
    exact readTwo_window hR hL hqL hwide hN (mem_filter.mp hi).2
  have hg : ∀ w ∈ W, w ∉ slow → fineBalanced w.1 := by
    rintro _ hw
    obtain ⟨⟨a,d⟩,hi,rfl⟩ := mem_image.mp hw
    intro hn
    apply hG a d
    by_cases hr : @ShortReturn m k q R a d U
    · rcases hsplit a d (mem_filter.mp hi).2 hr with hs | ha
      · exact Or.inl (fun _ _ he => hs (congrArg Prod.snd he))
      · exfalso
        apply hn
        exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hmem a d, hpmem a d ha⟩,rfl⟩
    · exact Or.inr hr
  obtain ⟨T,hT⟩ := fine_flip_selection' W slow hm hg hW hslow hD hfine
  refine ⟨fun n => Bool.xor (G (middleKey S q L R n)) (T (fineKey q L R n)), ?_⟩
  intro a d hw
  apply hT (fw a d)
  have h1 := hw.2 (⟨1,by omega⟩ : Fin k)
  change a+1*d ≤ N at h1
  simp only [one_mul] at h1
  exact mem_image.mpr ⟨(a,d),mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hw⟩,rfl⟩

/-- At a subsequence of lengths with controlled gaps, every fixed exponential span is
admissible. Constants may depend on the prescribed base, but not on the index `n`. -/
theorem cubic_window_colorings (B : ℕ) (hB : 2 ≤ B) :
    ∃ s : ℕ, 0 < s ∧ ∀ᶠ n : ℕ in atTop, ∃ F : ℕ → Bool,
      ∀ a d : ℕ, Window (s*n^3) (B^(8*(s*n^3))) a d → ∃ p q : Fin (s*n^3),
        F (point a d p) ≠ F (point a d q) := by
  obtain ⟨D,s,m,hD,hs,hm,hrates⟩ := shell_rates B hB
  refine ⟨s,hs,?_⟩
  filter_upwards [hrates,eventually_ge_atTop (2:ℕ)] with n hr hn
  let k := s*n^3
  have hnle : n ≤ k := (Nat.le_pow (by decide : 0 < 3)).trans <| by
    simpa only [one_mul] using Nat.mul_le_mul_right (n^3) (show 1 ≤ s from hs)
  obtain ⟨hN,hR,hmid,hfine⟩ := hr
  apply shell_window_colorings (m:=m) (e:=n^3) (U:=n) (L:=n.factorial) (hD:=hD)
    (hk:=hn.trans hnle) hnle hR n.factorial_pos hN rfl rfl
    (fun v hv hvn => Nat.dvd_factorial hv hvn) ?_ <;> first | exact hmid | exact hfine | skip
  dsimp only [k]
  ring_nf
  omega

end
end SC138
